import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25333 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13770111881256) (lf 3589) (lf 3589)) (node (lf 59064977) (lf 26862446620) (lf 59064977) (lf 59064977)) (node (lf 14649952781) (lf 29967278092) (lf 14649952781) (lf 14649952781)) (node (lf 125557) (lf 12254094320676) (lf 125557) (lf 125557))) (node (node (lf 27022135943) (lf 17484863044704) (lf 27022135943) (lf 27022135943)) (node (lf 61693611) (lf 7049402587835422) (lf 61693611) (lf 61693611)) (node (lf 45591) (lf 11700577260552) (lf 45591) (lf 45591)) (lf 216331)) (node (node (lf 7259957204161670) (lf 13763242659856) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 10770135703634962) (lf 8741140020903976) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 59095765) (lf 13075507339276) (lf 59095765) (lf 59095765)) (lf 211273)) (node (node (lf 41758343) (lf 14176633776152) (lf 41758343) (lf 41758343)) (node (lf 50163359) (lf 24447577140) (lf 50163359) (lf 50163359)) (node (lf 62770855) (lf 8597238751192084) (lf 62770855) (lf 62770855)) (lf 26210220048))) (node (node (node (lf 83595) (lf 34142485548) (lf 83595) (lf 83595)) (node (lf 5263726381305709572) (lf 14595394670620) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 32132931215) (lf 29973569572) (lf 32132931215) (lf 32132931215)) (node (lf 66973427) (lf 15965226033190) (lf 66973427) (lf 66973427))) (node (node (lf 11278859) (lf 12526286288912) (lf 11278859) (lf 11278859)) (node (lf 14645748269) (lf 8740314044999710) (lf 14645748269) (lf 14645748269)) (node (lf 126615) (lf 8177086256685064) (lf 126615) (lf 126615)) (lf 212253)) (node (node (lf 9575649051678728) (lf 10878086297624) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 10844766129644564) (lf 30089963564) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 15491736383648) (lf 7331424906542092) (lf 15491736383648) (lf 15491736383648)) (lf 214357)) (node (node (lf 40184457) (lf 15413589088280) (lf 40184457) (lf 40184457)) (node (lf 5840189336398889988) (lf 14596199980084) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31332864681) (lf 22322110502) (lf 31332864681) (lf 31332864681)) (lf 21917358104))) (node (node (node (lf 39131781) (lf 27700010036) (lf 39131781) (lf 39131781)) (node (lf 31052357287) (lf 17072526508060) (lf 31052357287) (lf 31052357287)) (node (lf 13040392721) (lf 5779876012365832) (lf 13040392721) (lf 13040392721)) (node (lf 64346845) (lf 16378081343530) (lf 64346845) (lf 64346845))) (node (node (lf 10346576397) (lf 7470651104317456) (lf 10346576397) (lf 10346576397)) (node (lf 8468059687) (lf 11979757476904) (lf 8468059687) (lf 8468059687)) (node (lf 56994457) (lf 8595176093132812) (lf 56994457) (lf 56994457)) (lf 202023)) (node (node (lf 14315164081292) (lf 7047752515075096) (lf 14315164081292) (lf 14315164081292)) (node (lf 48059033) (lf 28476217388) (lf 48059033) (lf 48059033)) (node (lf 124651) (lf 11289068849166) (lf 124651) (lf 124651)) (lf 221537)) (node (node (lf 8194894349) (lf 12528165338140) (lf 8194894349) (lf 8194894349)) (node (lf 102985) (lf 8951423500331062) (lf 102985) (lf 102985)) (node (lf 122479) (lf 31717382192) (lf 122479) (lf 122479)) (lf 42752028))) (node (node (node (lf 43848327) (lf 15420057501768) (lf 43848327) (lf 43848327)) (node (lf 14103628297) (lf 13765120645150) (lf 14103628297) (lf 14103628297)) (node (lf 108179) (lf 21510512648) (lf 108179) (lf 108179)) (node (lf 17556546632894) (lf 16791473518642) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 21378702987) (lf 7893275889392656) (lf 21378702987) (lf 21378702987)) (node (lf 32128196263) (lf 13766463885352) (lf 32128196263) (lf 32128196263)) (node (lf 6237280849675981850) (lf 8174063136557068) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 220469)) (node (node (lf 28628560531) (lf 12527360038936) (lf 28628560531) (lf 28628560531)) (node (lf 8470158879) (lf 23373834286) (lf 8470158879) (lf 8470158879)) (node (lf 62245573) (lf 21513664532) (lf 62245573) (lf 62245573)) (lf 214393)) (node (node (lf 25677346447) (lf 17477328719900) (lf 25677346447) (lf 25677346447)) (node (lf 31325523593) (lf 8741145926484052) (lf 31325523593) (lf 31325523593)) (node (lf 8953285932850350) (lf 11704338502692) (lf 8953285932850350) (lf 8953285932850350)) (lf 13422887981086)))) (node (node (node (node (lf 9735) (lf 26218093612) (lf 9735) (lf 9735)) (node (lf 22051) (lf 30089963548) (lf 22051) (lf 22051)) (node (lf 5984586550283113484) (lf 13075781286926) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65399525) (lf 14315683870756) (lf 65399525) (lf 65399525))) (node (node (lf 27017941637) (lf 5921439209238544) (lf 27017941637) (lf 27017941637)) (node (lf 6588487181) (lf 8949358694788126) (lf 6588487181) (lf 6588487181)) (node (lf 60951) (lf 18269364232) (lf 60951) (lf 60951)) (lf 215313)) (node (node (lf 74257) (lf 14587878479888) (lf 74257) (lf 74257)) (node (lf 63792787) (lf 13767268129836) (lf 63792787) (lf 63792787)) (node (lf 48719) (lf 16236615327756) (lf 48719) (lf 48719)) (lf 211277)) (node (node (lf 78361) (lf 17475181242392) (lf 78361) (lf 78361)) (node (lf 66944671) (lf 17066889342004) (lf 66944671) (lf 66944671)) (node (lf 119401) (lf 16787446986772) (lf 119401) (lf 119401)) (lf 26210228240))) (node (node (node (lf 6836920372497540) (lf 26218108974) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15690632610948) (lf 27669338140) (lf 15690632610948) (lf 15690632610948)) (node (lf 8389164252632206) (lf 29974093862) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8953906156129462) (lf 13079533871146) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 40704651) (lf 17061789054992) (lf 40704651) (lf 40704651)) (node (lf 14641547789) (lf 11979749611560) (lf 14641547789) (lf 14641547789)) (node (lf 23374409) (lf 11014211902476) (lf 23374409) (lf 23374409)) (lf 210207)) (node (node (lf 19499129481) (lf 20414740504) (lf 19499129481) (lf 19499129481)) (node (lf 10915271640894486) (lf 14180660309036) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 54885) (lf 8601223407130636) (lf 54885) (lf 54885)) (lf 214359)) (node (node (lf 56967833) (lf 7895475986406424) (lf 56967833) (lf 56967833)) (node (lf 15696547384002) (lf 15421642156084) (lf 15696547384002) (lf 15696547384002)) (node (lf 8741766846058664) (lf 16377557605414) (lf 8741766846058664) (lf 8741766846058664)) (lf 26212329496))) (node (node (node (lf 51718789) (lf 30115938356) (lf 51718789) (lf 51718789)) (node (lf 8104385361822854) (lf 6133646834028574) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 28105872017) (lf 9638996088840) (lf 28105872017) (lf 28105872017)) (node (lf 121052) (lf 27938289712) (lf 121052) (lf 121052))) (node (node (lf 19364385924) (lf 11976528386064) (lf 19364385924) (lf 19364385924)) (node (lf 14910510607) (lf 8948810281147432) (lf 14910510607) (lf 14910510607)) (node (lf 65385161) (lf 21511561228) (lf 65385161) (lf 65385161)) (lf 203051)) (node (node (lf 40708755) (lf 8736602387921944) (lf 40708755) (lf 40708755)) (node (lf 127641) (lf 14596199980076) (lf 127641) (lf 127641)) (node (lf 100003) (lf 6696732083115022) (lf 100003) (lf 100003)) (lf 209257)) (node (node (lf 9998691925767180) (lf 15414394371100) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 14114132551) (lf 8739907365280840) (lf 14114132551) (lf 14114132551)) (node (lf 12885122300288046) (lf 15968461967422) (lf 12885122300288046) (lf 12885122300288046)) (lf 24470383644))) (node (node (node (lf 43855495) (lf 28505319500) (lf 43855495) (lf 43855495)) (node (lf 61166247) (lf 15414394378270) (lf 61166247) (lf 61166247)) (node (lf 6128138514200037396) (lf 5851894024521736) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 100724832) (lf 15970863194172) (lf 100724832) (lf 100724832))) (node (node (lf 23526186631) (lf 13763241601040) (lf 23526186631) (lf 23526186631)) (node (lf 16380782793894) (lf 8739490753450024) (lf 16380782793894) (lf 16380782793894)) (node (lf 113307) (lf 11426236222476) (lf 113307) (lf 113307)) (lf 220471)) (node (node (lf 28494080658) (lf 14588952205336) (lf 28494080658) (lf 28494080658)) (node (lf 21869721578542) (lf 17065815599150) (lf 21869721578542) (lf 21869721578542)) (node (lf 60132005) (lf 5992633124538388) (lf 60132005) (lf 60132005)) (lf 199555)) (node (node (lf 7824008820896910) (lf 26862442524) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 31329718921) (lf 9639002118152) (lf 31329718921) (lf 31329718921)) (node (lf 62247633) (lf 8174478674646052) (lf 62247633) (lf 62247633)) (lf 26213902366)))) (node (node (node (node (lf 71301) (lf 51157036) (lf 71301) (lf 71301)) (node (lf 87715) (lf 24447577116) (lf 87715) (lf 87715)) (node (lf 14919441935) (lf 41991728) (lf 14919441935) (lf 14919441935)) (node (lf 126583) (lf 16789594470436) (lf 126583) (lf 126583))) (node (node (lf 27022144137) (lf 7469551592681488) (lf 27022144137) (lf 27022144137)) (node (lf 14641550885) (lf 14589757528094) (lf 14641550885) (lf 14641550885)) (node (lf 111303) (lf 7330599735944200) (lf 111303) (lf 111303)) (lf 205077)) (node (node (lf 6581132809) (lf 7473262444452880) (lf 6581132809) (lf 6581132809)) (node (lf 15719492147) (lf 15416541862956) (lf 15719492147) (lf 15719492147)) (node (lf 114383) (lf 13075507345420) (lf 114383) (lf 114383)) (lf 221517)) (node (node (lf 9857674860046344) (lf 7471614250740760) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 35395) (lf 14595394670644) (lf 35395) (lf 35395)) (node (lf 12673603213496360) (lf 11704364717092) (lf 12673603213496360) (lf 12673603213496360)) (lf 13770105589776))) (node (node (node (lf 18092549) (lf 17480965225518) (lf 18092549) (lf 18092549)) (node (lf 7394315783) (lf 34124371996) (lf 7394315783) (lf 7394315783)) (node (lf 10892384841) (lf 55343152) (lf 10892384841) (lf 10892384841)) (node (lf 13237654830239832) (lf 16240641859626) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 44906123) (lf 10877018323984) (lf 44906123) (lf 44906123)) (node (lf 8468586027) (lf 22568523816) (lf 8468586027) (lf 8468586027)) (node (lf 31769177) (lf 7328126371634188) (lf 31769177) (lf 31769177)) (lf 218399)) (node (node (lf 28089589385) (lf 14176633763864) (lf 28089589385) (lf 28089589385)) (node (lf 64843443) (lf 17479207775276) (lf 64843443) (lf 64843443)) (node (lf 118501) (lf 13078212672526) (lf 118501) (lf 118501)) (lf 215387)) (node (node (lf 8141339) (lf 8740313239693336) (lf 8141339) (lf 8141339)) (node (lf 101959) (lf 17484844941364) (lf 101959) (lf 101959)) (node (lf 62773995) (lf 14316510158890) (lf 62773995) (lf 62773995)) (lf 14182424550424))) (node (node (node (lf 3936775) (lf 33337176116) (lf 3936775) (lf 3936775)) (node (lf 6587436581) (lf 11566098436126) (lf 6587436581) (lf 6587436581)) (node (lf 30253879953) (lf 8383519566338056) (lf 30253879953) (lf 30253879953)) (node (lf 33353327) (lf 32779565104) (lf 33353327) (lf 33353327))) (node (node (lf 73231) (lf 19347298320) (lf 73231) (lf 73231)) (node (lf 14914706959) (lf 14591099693096) (lf 14914706959) (lf 14914706959)) (node (lf 47691) (lf 16239308101644) (lf 47691) (lf 47691)) (lf 198961)) (node (node (lf 76309) (lf 7048439709847576) (lf 76309) (lf 76309)) (node (lf 49898666) (lf 15421642156076) (lf 49898666) (lf 49898666)) (node (lf 28625445) (lf 13075775780878) (lf 28625445) (lf 28625445)) (lf 201071)) (node (node (lf 10069194215795726) (lf 11979749609500) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 10890807817) (lf 17070110579788) (lf 10890807817) (lf 10890807817)) (node (lf 62772911) (lf 16245755795536) (lf 62772911) (lf 62772911)) (lf 27669317148))) (node (node (node (lf 3359904261) (lf 14596229081166) (lf 3359904261) (lf 3359904261)) (node (lf 31317117577) (lf 12528165349406) (lf 31317117577) (lf 31317117577)) (node (lf 32939281045) (lf 7329637663262728) (lf 32939281045) (lf 32939281045)) (lf 203659)) (node (node (lf 27829019279) (lf 15412515334160) (lf 27829019279) (lf 27829019279)) (node (lf 6589012521) (lf 17065010305064) (lf 6589012521) (lf 6589012521)) (node (lf 15285306889370) (lf 11701114131468) (lf 15285306889370) (lf 15285306889370)) (lf 203071)) (node (node (lf 77335) (lf 11977603701784) (lf 77335) (lf 77335)) (node (lf 130751) (lf 15416541878318) (lf 130751) (lf 130751)) (node (lf 27577895) (lf 8596276678510612) (lf 27577895) (lf 27577895)) (lf 211867)) (node (node (lf 42286745) (lf 30089959452) (lf 42286745) (lf 42286745)) (node (lf 8177644761352328) (lf 15346759126024) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62509264) (lf 22027460644) (lf 62509264) (lf 62509264)) (lf 26213914654)))) (node (node (node (node (lf 71303) (lf 30115938348) (lf 71303) (lf 71303)) (node (lf 5262036981152760836) (lf 17066889341980) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 6020685853485732878) (lf 26348666436) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65400563) (lf 11704606938150) (lf 65400563) (lf 65400563))) (node (node (lf 7048439726935172) (lf 11564209944592) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8200149541) (lf 7473264323501086) (lf 8200149541) (lf 8200149541)) (node (lf 114375) (lf 16373517940744) (lf 114375) (lf 114375)) (lf 217369)) (node (node (lf 10876099081) (lf 8951418400057360) (lf 10876099081) (lf 10876099081)) (node (lf 8201194005) (lf 26862446636) (lf 8201194005) (lf 8201194005)) (node (lf 12391577405141072) (lf 16236615333900) (lf 12391577405141072) (lf 12391577405141072)) (lf 218447)) (node (node (lf 42283671) (lf 7472851201331224) (lf 42283671) (lf 42283671)) (node (lf 104131) (lf 28476217396) (lf 104131) (lf 104131)) (node (lf 61198025) (lf 13078754262052) (lf 61198025) (lf 61198025)) (lf 17480957361168))) (node (node (node (lf 37032581) (lf 26894700596) (lf 37032581) (lf 37032581)) (node (lf 5299825134215644166) (lf 17482429013020) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 10892382737) (lf 31197024304) (lf 10892382737) (lf 10892382737)) (node (lf 65399513) (lf 13491852310570) (lf 65399513) (lf 65399513))) (node (node (lf 6047408653) (lf 11564210999312) (lf 6047408653) (lf 6047408653)) (node (lf 6589009423) (lf 17065010288680) (lf 6589009423) (lf 6589009423)) (node (lf 31765017) (lf 10189285632012) (lf 31765017) (lf 31765017)) (lf 202021)) (node (node (lf 28093784717) (lf 17475181230104) (lf 28093784717) (lf 28093784717)) (node (lf 8668436843023510) (lf 15420031537196) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 120551) (lf 16239308625934) (lf 120551) (lf 120551)) (lf 213345)) (node (node (lf 41760395) (lf 8953893374980120) (lf 41760395) (lf 41760395)) (node (lf 60658375) (lf 17066889353270) (lf 60658375) (lf 60658375)) (node (lf 121453) (lf 25543343152) (lf 121453) (lf 121453)) (lf 17064347627544))) (node (node (node (lf 18619911) (lf 15419383005238) (lf 18619911) (lf 18619911)) (node (lf 14105727527) (lf 8948396622106654) (lf 14105727527) (lf 14105727527)) (node (lf 43603) (lf 7328125834763272) (lf 43603) (lf 43603)) (node (lf 34290392767) (lf 16244131530800) (lf 34290392767) (lf 34290392767))) (node (node (lf 6316367371) (lf 17061789063184) (lf 6316367371) (lf 6316367371)) (node (lf 25681548943) (lf 7049403930012712) (lf 25681548943) (lf 25681548943)) (node (lf 42523) (lf 11288797267980) (lf 42523) (lf 42523)) (lf 199987)) (node (node (lf 11416121877) (lf 7892864646271000) (lf 11416121877) (lf 11416121877)) (node (lf 25548117146) (lf 17484844941356) (lf 25548117146) (lf 25548117146)) (node (lf 64344805) (lf 11291507836948) (lf 64344805) (lf 64344805)) (lf 218023)) (node (node (lf 5155429569463331854) (lf 14178781253660) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5911824443228325896) (lf 17484844941388) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 66969295) (lf 11429460593700) (lf 66969295) (lf 66969295)) (lf 30107549724))) (node (node (node (lf 9808654857) (lf 15421668114516) (lf 9808654857) (lf 9808654857)) (node (lf 10492233332577826) (lf 14589757515806) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 8599858840176788) (lf 11425702497288) (lf 8599858840176788) (lf 8599858840176788)) (lf 220075)) (node (node (lf 27824823943) (lf 12526292069392) (lf 27824823943) (lf 27824823943)) (node (lf 10699422554935312) (lf 8951009304419368) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 25475613) (lf 8315212942824460) (lf 25475613) (lf 25475613)) (lf 198981)) (node (node (lf 40185491) (lf 8948808133663768) (lf 40185491) (lf 40185491)) (node (lf 50159263) (lf 8740316192483374) (lf 50159263) (lf 50159263)) (node (lf 64869095) (lf 19879976980) (lf 64869095) (lf 64869095)) (lf 199041)) (node (node (lf 59064991) (lf 14591904996380) (lf 59064991) (lf 59064991)) (node (lf 54367883) (lf 15352396292104) (lf 54367883) (lf 54367883)) (node (lf 64875251) (lf 15964957597732) (lf 64875251) (lf 64875251)) (lf 17068644167710))))) (node (node (node (node (node (lf 5637) (lf 15419379335208) (lf 5637) (lf 5637)) (node (lf 15414813339792) (lf 19949596) (lf 15414813339792) (lf 15414813339792)) (node (lf 5984586550283113540) (lf 28356671500) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16271059509) (lf 8597240898675748) (lf 16271059509) (lf 16271059509))) (node (node (lf 20573393541) (lf 17488084270200) (lf 20573393541) (lf 20573393541)) (node (lf 16103756350602) (lf 7471615056047134) (lf 16103756350602) (lf 16103756350602)) (node (lf 42567) (lf 11700580406280) (lf 42567) (lf 42567)) (lf 198925)) (node (node (lf 7259959083474570) (lf 7472850127589392) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 10774258872239122) (lf 8952246255009832) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 115421) (lf 13487825772556) (lf 115421) (lf 115421)) (lf 213321)) (node (node (lf 48053911) (lf 14588952209432) (lf 48053911) (lf 48053911)) (node (lf 66944695) (lf 14180660309044) (lf 66944695) (lf 66944695)) (node (lf 64868007) (lf 13076581087252) (lf 64868007) (lf 64868007)) (lf 13421542128656))) (node (node (node (lf 99979) (lf 23396640814) (lf 99979) (lf 99979)) (node (lf 22591915140) (lf 15420031537180) (lf 22591915140) (lf 22591915140)) (node (lf 32132404879) (lf 28362962980) (lf 32132404879) (lf 32132404879)) (node (lf 64874167) (lf 15965226039334) (lf 64874167) (lf 64874167))) (node (node (lf 11279883) (lf 14175560022032) (lf 11279883) (lf 11279883)) (node (lf 14642600461) (lf 8951420279105566) (lf 14642600461) (lf 14642600461)) (node (lf 8670640303869078) (lf 8317823746088968) (lf 8670640303869078) (lf 8670640303869078)) (lf 215325)) (node (node (lf 9575653213215756) (lf 11565283686424) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 93751) (lf 33317480492) (lf 93751) (lf 93751)) (node (lf 15491736379552) (lf 7331837223405580) (lf 15491736379552) (lf 15491736379552)) (lf 217429)) (node (node (lf 56963733) (lf 17062862821400) (lf 56963733) (lf 56963733)) (node (lf 5840189336935760900) (lf 15420836846644) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65393353) (lf 22322116646) (lf 65393353) (lf 65393353)) (lf 26212325400))) (node (node (node (lf 43326085) (lf 30089963555) (lf 43326085) (lf 43326085)) (node (lf 31050256007) (lf 17484844941340) (lf 31050256007) (lf 31050256007)) (node (lf 13040390673) (lf 5850244757067784) (lf 13040390673) (lf 13040390673)) (node (lf 64084188) (lf 16790399776810) (lf 64084188) (lf 64084188))) (node (node (lf 4830535840238408708) (lf 7892863572529168) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 6319525391) (lf 7259960408300584) (lf 6319525391) (lf 6319525391)) (node (lf 59093705) (lf 11291505739788) (lf 59093705) (lf 59093705)) (lf 208167)) (node (node (lf 14315164081288) (lf 10878098357272) (lf 14315164081288) (lf 14315164081288)) (node (lf 65367721) (lf 30089975852) (lf 65367721) (lf 65367721)) (node (lf 120515) (lf 11426507803662) (lf 120515) (lf 120515)) (lf 199017)) (node (node (lf 9996488740972556) (lf 13765120637980) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 10890808901) (lf 8741141899952182) (lf 10890808901) (lf 10890808901)) (node (lf 17074804303) (lf 31985818672) (lf 17074804303) (lf 17074804303)) (lf 51140636))) (node (node (node (lf 39657095) (lf 17069324955720) (lf 39657095) (lf 39657095)) (node (lf 14105727497) (lf 21226346526) (lf 14105727497) (lf 14105727497)) (node (lf 109141) (lf 13078211099656) (lf 109141) (lf 109141)) (node (lf 33354337) (lf 14319173532732) (lf 33354337) (lf 33354337))) (node (node (lf 23526186635) (lf 8737700825816080) (lf 23526186635) (lf 23526186635)) (node (lf 32123997839) (lf 7261747114709032) (lf 32123997839) (lf 32123997839)) (node (lf 114397) (lf 8314800625960972) (lf 114397) (lf 114397)) (lf 210231)) (node (node (lf 28628560517) (lf 13764315338776) (lf 28628560517) (lf 28628560517)) (node (lf 17062194735) (lf 14179586566190) (lf 17062194735) (lf 17062194735)) (node (lf 62245541) (lf 13490531108884) (lf 62245541) (lf 62245541)) (lf 215971)) (node (node (lf 25677344399) (lf 23365965852) (lf 25677344399) (lf 25677344399)) (node (lf 28104297097) (lf 8952252160589908) (lf 28104297097) (lf 28104297097)) (node (lf 62773993) (lf 6696735035905060) (lf 62773993) (lf 62773993)) (lf 21918930974)))) (node (node (node (node (lf 9739) (lf 19945507) (lf 9739) (lf 9739)) (node (lf 26147) (lf 33317480476) (lf 26147) (lf 26147)) (node (lf 5984586550283110412) (lf 21513676308) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65399509) (lf 15964957603876) (lf 65399509) (lf 65399509))) (node (node (lf 27022135941) (lf 10464699363344) (lf 27022135941) (lf 27022135941)) (node (lf 14642600491) (lf 7472852006637598) (lf 14642600491) (lf 14642600491)) (node (lf 6165082517612825622) (lf 13074970468360) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 216337)) (node (node (lf 2285640201) (lf 15412515346448) (lf 2285640201) (lf 2285640201)) (node (lf 16654588003474) (lf 23373831212) (lf 16654588003474) (lf 16654588003474)) (node (lf 65119) (lf 16374054805516) (lf 65119) (lf 65119)) (lf 212301)) (node (node (lf 19244814706696) (lf 7049401782529048) (lf 19244814706696) (lf 19244814706696)) (node (lf 34275679903) (lf 17479207775284) (lf 34275679903) (lf 34275679903)) (node (lf 16267907625) (lf 7331425980283924) (lf 16267907625) (lf 16267907625)) (lf 13423689620496))) (node (node (node (lf 68101) (lf 14594747181102) (lf 68101) (lf 68101)) (node (lf 30644978820) (lf 28476217372) (lf 30644978820) (lf 30644978820)) (node (lf 8389164252630158) (lf 15972892725286) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 127609) (lf 13491852304426) (lf 127609) (lf 127609))) (node (node (lf 44898955) (lf 17474107488272) (lf 44898955) (lf 44898955)) (node (lf 14645746189) (lf 22562232360) (lf 14645746189) (lf 14645746189)) (node (lf 31765077) (lf 9776968768524) (lf 31765077) (lf 31765077)) (lf 213279)) (node (node (lf 21647138445) (lf 12527360030744) (lf 21647138445) (lf 21647138445)) (node (lf 10915272581729302) (lf 14592978742316) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 58981) (lf 6695220254615566) (lf 58981) (lf 58981)) (lf 218455)) (node (node (lf 56963721) (lf 8739900922829848) (lf 56963721) (lf 56963721)) (node (lf 15694935983236) (lf 17070915889204) (lf 15694935983236) (lf 15694935983236)) (node (lf 29153899) (lf 22858981418) (lf 29153899) (lf 29153899)) (lf 13424765463576))) (node (node (node (lf 51726981) (lf 33317480483) (lf 51726981) (lf 51726981)) (node (lf 8104935117636742) (lf 11566092144670) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 59089615) (lf 6694669693491208) (lf 59089615) (lf 59089615)) (node (lf 130687) (lf 31165806640) (lf 130687) (lf 130687))) (node (node (lf 37821066) (lf 19341006864) (lf 37821066) (lf 37821066)) (node (lf 8468057615) (lf 13766462826536) (lf 8468057615) (lf 8468057615)) (node (lf 56988313) (lf 21511567372) (lf 56988313) (lf 56988313)) (lf 204075)) (node (node (lf 47000211) (lf 8947708622027800) (lf 47000211) (lf 47000211)) (node (lf 33333792920) (lf 15420836846636) (lf 33333792920) (lf 33333792920)) (node (lf 8530729332999330) (lf 19074670606) (lf 8530729332999330) (lf 8530729332999330)) (lf 200045)) (node (node (lf 5119330265992800268) (lf 17063668104220) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 10890808841) (lf 7895894745720904) (lf 10890808841) (lf 10890808841)) (node (lf 12886153764576302) (lf 16380778830910) (lf 12886153764576302) (lf 12886153764576302)) (lf 26220194844))) (node (node (node (lf 52252295) (lf 30115938380) (lf 52252295) (lf 52252295)) (node (lf 31317118601) (lf 17063668111390) (lf 31317118601) (lf 31317118601)) (node (lf 6128983214411523092) (lf 5992631513925640) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 197891) (lf 16795500060732) (lf 197891) (lf 197891))) (node (node (lf 27821153927) (lf 19347302416) (lf 27821153927) (lf 27821153927)) (node (lf 16378768215182) (lf 8950596987555880) (lf 16378768215182) (lf 16378768215182)) (node (lf 114331) (lf 11426239368204) (lf 114331) (lf 114331)) (lf 198973)) (node (node (lf 14588969297028) (lf 15413589071896) (lf 14588969297028) (lf 14588969297028)) (node (lf 97975) (lf 17478134032430) (lf 97975) (lf 97975)) (node (lf 118375) (lf 11289871009812) (lf 118375) (lf 118375)) (lf 201607)) (node (node (lf 7824008820894862) (lf 19945500) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8177645701663940) (lf 21510530568) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62511336) (lf 8315216164049956) (lf 62511336) (lf 62511336)) (lf 12528863702046)))) (node (node (node (node (lf 75397) (lf 28496930860) (lf 75397) (lf 75397)) (node (lf 91811) (lf 14180660309020) (lf 91811) (lf 91811)) (node (lf 14918913551) (lf 25543353918) (lf 14918913551) (lf 14918913551)) (node (lf 33354359) (lf 8177090014781476) (lf 33354359) (lf 33354359))) (node (node (lf 5921439234722948) (lf 8736188997316624) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8199099917) (lf 15414394394654) (lf 8199099917) (lf 8199099917)) (node (lf 126681) (lf 13487288907784) (lf 126681) (lf 126681)) (lf 211225)) (node (node (lf 10876100105) (lf 8739899849088016) (lf 10876100105) (lf 10876100105)) (node (lf 7126927893) (lf 17065815596076) (lf 7126927893) (lf 7126927893)) (node (lf 130783) (lf 13487825778700) (lf 130783) (lf 130783)) (lf 210255)) (node (node (lf 19253271211016) (lf 7893826718952472) (lf 19253271211016) (lf 19253271211016)) (node (lf 36419) (lf 15420031537204) (lf 36419) (lf 36419)) (node (lf 12674634408824872) (lf 22053675044) (lf 12674634408824872) (lf 12674634408824872)) (lf 26210244624))) (node (node (node (lf 9705989) (lf 24470383668) (lf 9705989) (lf 9705989)) (node (lf 13838868007) (lf 14596199980060) (lf 13838868007) (lf 13838868007)) (node (lf 13040393805) (lf 58488880) (lf 13040393805) (lf 13040393805)) (node (lf 65400565) (lf 16378081337386) (lf 65400565) (lf 65400565))) (node (node (lf 53302923) (lf 6414432739015696) (lf 53302923) (lf 53302923)) (node (lf 6589011471) (lf 14178781255720) (lf 6589011471) (lf 6589011471)) (node (lf 25473561) (lf 11015017211916) (lf 25473561) (lf 25473561)) (lf 220447)) (node (node (lf 28093784719) (lf 14588952197144) (lf 28093784719) (lf 28093784719)) (node (lf 50163367) (lf 26863505452) (lf 50163367) (lf 50163367)) (node (lf 120549) (lf 13490529536014) (lf 120549) (lf 120549)) (lf 221531)) (node (node (lf 8140307) (lf 8951419473799192) (lf 8140307) (lf 8140307)) (node (lf 20746823) (lf 17488066179124) (lf 20746823) (lf 20746823)) (node (lf 62248619) (lf 16240655521834) (lf 62248619) (lf 62248619)) (lf 14590446446616))) (node (node (node (lf 10228231) (lf 34134096948) (lf 10228231) (lf 10228231)) (node (lf 5513169417) (lf 7470652983365662) (lf 5513169417) (lf 5513169417)) (node (lf 54891153) (lf 11014210853896) (lf 54891153) (lf 54891153)) (node (lf 33353279) (lf 13494536666160) (lf 33353279) (lf 33353279))) (node (node (lf 6316368399) (lf 14175560030224) (lf 6316368399) (lf 6316368399)) (node (lf 25681548967) (lf 15415736559656) (lf 25681548967) (lf 25681548967)) (node (lf 47643) (lf 16789063919628) (lf 47643) (lf 47643)) (lf 201009)) (node (node (lf 3898878483) (lf 11565293129752) (lf 3898878483) (lf 3898878483)) (node (lf 49898650) (lf 17070915889196) (lf 49898650) (lf 49898650)) (node (lf 30722597) (lf 16374323247118) (lf 30722597) (lf 30722597)) (lf 204143)) (node (node (lf 10069198377858070) (lf 22562230300) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 14112033289) (lf 15421642156108) (lf 14112033289) (lf 14112033289)) (node (lf 66969319) (lf 16386415975528) (lf 66969319) (lf 66969319)) (lf 27700010012))) (node (node (node (lf 5509489161) (lf 15420862808142) (lf 5509489161) (lf 5509489161)) (node (lf 61166217) (lf 13765120649246) (lf 61166217) (lf 61166217)) (node (lf 8600134121530564) (lf 8174062599686152) (lf 8600134121530564) (lf 8600134121530564)) (lf 204035)) (node (node (lf 23529856651) (lf 17061789067280) (lf 23529856651) (lf 23529856651)) (node (lf 6589012497) (lf 17477328738344) (lf 6589012497) (lf 6589012497)) (node (lf 113245) (lf 11701117277196) (lf 113245) (lf 113245)) (lf 208191)) (node (node (lf 8139287) (lf 6415533324393496) (lf 8139287) (lf 8139287)) (node (lf 50163375) (lf 17065815611438) (lf 50163375) (lf 50163375)) (node (lf 29150791) (lf 11427313110036) (lf 29150791) (lf 29150791)) (lf 217471)) (node (node (lf 30241275545) (lf 33317476380) (lf 30241275545) (lf 30241275545)) (node (lf 8177645701663880) (lf 29966229512) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61984976) (lf 13078728564772) (lf 61984976) (lf 61984976)) (lf 14182426123294)))) (node (node (node (node (lf 75399) (lf 33328787500) (lf 75399) (lf 75399)) (node (lf 5263726381306497570) (lf 17479207775260) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 6020685853485730830) (lf 15346766466084) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66974455) (lf 22295896102) (lf 66974455) (lf 66974455))) (node (node (lf 7048439728771718) (lf 19338901520) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6588484109) (lf 7895476791712798) (lf 6588484109) (lf 6588484109)) (node (lf 126687) (lf 7331424369671176) (lf 126687) (lf 126687)) (lf 218393)) (node (node (lf 10884489741) (lf 8741136799678480) (lf 10884489741) (lf 10884489741)) (node (lf 15719492133) (lf 19949612) (lf 15719492133) (lf 15719492133)) (node (lf 30257033889) (lf 16374054811660) (lf 30257033889) (lf 30257033889)) (lf 221519)) (node (node (lf 40185481) (lf 7895063669542936) (lf 40185481) (lf 40185481)) (node (lf 100933) (lf 30089975860) (lf 100933) (lf 100933)) (node (lf 61197993) (lf 13491071125540) (lf 61197993) (lf 61197993)) (lf 26212317208))) (node (node (node (lf 39129733) (lf 42768436) (lf 39129733) (lf 39129733)) (node (lf 5299825684776764422) (lf 15421642156060) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 13040393745) (lf 25523158076) (lf 13040393745) (lf 13040393745)) (node (lf 65393369) (lf 14316489177130) (lf 65393369) (lf 65393369))) (node (node (lf 10342375949) (lf 11564213096464) (lf 10342375949) (lf 10342375949)) (node (lf 14911036967) (lf 17477328721960) (lf 14911036967) (lf 14911036967)) (node (lf 59093717) (lf 10189288777740) (lf 59093717) (lf 59093717)) (lf 208165)) (node (node (lf 28093784713) (lf 10878089968664) (lf 28093784713) (lf 28093784713)) (node (lf 93865) (lf 17069305270316) (lf 93865) (lf 93865)) (node (lf 124647) (lf 16376747580430) (lf 124647) (lf 124647)) (lf 215393)) (node (node (lf 81563) (lf 11566088993820) (lf 81563) (lf 81563)) (node (lf 60661447) (lf 7473267544726582) (lf 60661447) (lf 60661447)) (node (lf 25028547102764) (lf 26348652592) (lf 25028547102764) (lf 25028547102764)) (lf 17068642594840))) (node (node (node (lf 18632199) (lf 17068650459190) (lf 18632199) (lf 18632199)) (node (lf 14103629321) (lf 11978407434270) (lf 14103629321) (lf 14103629321)) (node (lf 109267) (lf 11015016163336) (lf 109267) (lf 109267)) (node (lf 34290130142) (lf 15970863194160) (lf 34290130142) (lf 34290130142))) (node (node (lf 6316367367) (lf 17474107496464) (lf 6316367367) (lf 6316367367)) (node (lf 32128196267) (lf 7471616398224424) (lf 32128196267) (lf 32128196267)) (node (lf 63051) (lf 11288800413708) (lf 63051) (lf 63051)) (lf 202035)) (node (node (lf 11422413333) (lf 8948395816800280) (lf 11422413333) (lf 11422413333)) (node (lf 8201198109) (lf 17488066179116) (lf 8201198109) (lf 8201198109)) (node (lf 61196997) (lf 11428946791444) (lf 61196997) (lf 61196997)) (lf 203659)) (node (node (lf 21650814607) (lf 14591099686940) (lf 21650814607) (lf 21650814607)) (node (lf 5912387943877872648) (lf 17488066179148) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66969263) (lf 7329778860313636) (lf 66969263) (lf 66969263)) (lf 30115938332))) (node (node (node (lf 4758337232222555140) (lf 17070935568468) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372023466279846922) (lf 15414394382366) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8600133718083732) (lf 6696456399899656) (lf 8600133718083732) (lf 8600133718083732)) (lf 222127)) (node (node (lf 27829026447) (lf 7260506942893072) (lf 27829026447) (lf 27829026447)) (node (lf 20897309677584) (lf 7895890450753576) (lf 20897309677584) (lf 20897309677584)) (node (lf 24422989) (lf 8596687921632268) (lf 24422989) (lf 24422989)) (lf 209221)) (node (node (lf 41759383) (lf 12527360043032) (lf 41759383) (lf 41759383)) (node (lf 66944687) (lf 8951422426589230) (lf 66944687) (lf 66944687)) (node (lf 61198023) (lf 13076581081108) (lf 61198023) (lf 61198023)) (lf 203137)) (node (node (lf 42283665) (lf 15416541862940) (lf 42283665) (lf 42283665)) (node (lf 16108059722890) (lf 15972884860936) (lf 16108059722890) (lf 16108059722890)) (node (lf 64349875) (lf 16239836553252) (lf 64349875) (lf 64349875)) (lf 17480961031198))))) (node (node (node (node (node (lf 9733) (lf 17068646789160) (lf 9733) (lf 9733)) (node (lf 18979) (lf 27669325852) (lf 18979) (lf 18979)) (node (lf 5984022775292528652) (lf 29967284236) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65399539) (lf 13078728570916) (lf 65399539) (lf 65399539))) (node (node (lf 22720877189) (lf 10464695169040) (lf 22720877189) (lf 22720877189)) (node (lf 6588487205) (lf 7893827524258846) (lf 6588487205) (lf 6588487205)) (node (lf 60999) (lf 6696731277808648) (lf 60999) (lf 60999)) (lf 206095)) (node (node (lf 7259959083474566) (lf 8739487532224528) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 48064147) (lf 23367539756) (lf 48064147) (lf 48064147)) (node (lf 113365) (lf 14312462639116) (lf 113365) (lf 113365)) (lf 214345)) (node (node (lf 48049799) (lf 15413589075992) (lf 48049799) (lf 48049799)) (node (lf 50159263) (lf 14592978742324) (lf 50159263) (lf 50159263)) (node (lf 60657319) (lf 16237689075732) (lf 60657319) (lf 60657319)) (lf 13422884311056))) (node (node (node (lf 83603) (lf 26218096686) (lf 83603) (lf 83603)) (node (lf 30645766818) (lf 17069305270300) (lf 30645766818) (lf 30645766818)) (node (lf 8389164252632262) (lf 29973575716) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66973415) (lf 8177090283216934) (lf 66973415) (lf 66973415))) (node (node (lf 4794436536768141323) (lf 14587878455312) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 8199096845) (lf 8741138678726686) (lf 8199096845) (lf 8199096845)) (node (lf 111193) (lf 8388192490790920) (lf 111193) (lf 111193)) (lf 217373)) (node (node (lf 9575653213215752) (lf 20412643352) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8470160935) (lf 34124359724) (lf 8470160935) (lf 8470160935)) (node (lf 15491735330976) (lf 8316999649232908) (lf 15491735330976) (lf 15491735330976)) (lf 221525)) (node (node (lf 42283657) (lf 17475181254680) (lf 42283657) (lf 42283657)) (node (lf 30791799493) (lf 17070110579764) (lf 30791799493) (lf 30791799493)) (node (lf 65393321) (lf 13079022697510) (lf 65393321) (lf 65393321)) (lf 13423691717656))) (node (node (node (lf 51714693) (lf 30107549748) (lf 51714693) (lf 51714693)) (node (lf 6415535501558918) (lf 17488066179100) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 30253883081) (lf 5990982246471688) (lf 30253883081) (lf 30253883081)) (node (lf 125164) (lf 25517652016) (lf 125164) (lf 125164))) (node (node (lf 19364385924) (lf 8737288508952592) (lf 19364385924) (lf 19364385924)) (node (lf 14910510631) (lf 7893279110618152) (lf 14910510631) (lf 14910510631)) (node (lf 65389273) (lf 11428944694284) (lf 65389273) (lf 65389273)) (lf 197931)) (node (node (lf 14315164080264) (lf 7469964983286808) (lf 14315164080264) (lf 14315164080264)) (node (lf 86681) (lf 33317492780) (lf 86681) (lf 86681)) (node (lf 124611) (lf 11701382566926) (lf 124611) (lf 124611)) (lf 202089)) (node (node (lf 9998687764228108) (lf 21226339356) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 14112034373) (lf 14595394672712) (lf 14112034373) (lf 14112034373)) (node (lf 17074789935) (lf 23932729394) (lf 17074789935) (lf 17074789935)) (lf 26218093596))) (node (node (node (lf 43851399) (lf 17481641819208) (lf 43851399) (lf 43851399)) (node (lf 44388005) (lf 14177439078430) (lf 44388005) (lf 44388005)) (node (lf 15725791765) (lf 13490527963144) (lf 15725791765) (lf 15725791765)) (node (lf 100727928) (lf 14319978842172) (lf 100727928) (lf 100727928))) (node (node (lf 27821153931) (lf 8948807059921936) (lf 27821153931) (lf 27821153931)) (node (lf 32128196239) (lf 7472853348814888) (lf 32128196239) (lf 32128196239)) (node (lf 113363) (lf 8385169370662924) (lf 113363) (lf 113363)) (lf 214327)) (node (node (lf 20440228996) (lf 20421040152) (lf 20440228996) (lf 20440228996)) (node (lf 17062194719) (lf 14591904999470) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 15964432289812) (lf 64342725) (lf 64342725)) (lf 219513)) (node (node (lf 7821947101064334) (lf 13654044) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 31329718981) (lf 8953901428043860) (lf 31329718981) (lf 31329718981)) (node (lf 62773969) (lf 6907841270010916) (lf 62773969) (lf 62773969)) (lf 26213898270)))) (node (node (node (node (lf 4650039322884967428) (lf 42768428) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84643) (lf 34124359708) (lf 84643) (lf 84643)) (node (lf 106063) (lf 21513682452) (lf 106063) (lf 106063)) (node (lf 64342741) (lf 16239836559396) (lf 64342741) (lf 64342741))) (node (node (lf 27017945737) (lf 10464701460496) (lf 27017945737) (lf 27017945737)) (node (lf 8199099941) (lf 7895064474849310) (lf 8199099941) (lf 8199099941)) (node (lf 111315) (lf 14311925768200) (lf 111315) (lf 111315)) (lf 220433)) (node (node (lf 6581132813) (lf 17061789079568) (lf 6581132813) (lf 6581132813)) (node (lf 8201201189) (lf 14179586563116) (lf 8201201189) (lf 8201201189)) (node (lf 48671) (lf 16786373238796) (lf 48671) (lf 48671)) (lf 215373)) (node (node (lf 9857674860046344) (lf 12527365811224) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 97953) (lf 26863505460) (lf 97953) (lf 97953)) (node (lf 12674634408839240) (lf 7331838297147412) (lf 12674634408839240) (lf 12674634408839240)) (lf 21915265040))) (node (node (node (lf 5509637) (lf 15419380908078) (lf 5509637) (lf 5509637)) (node (lf 85543) (lf 30089975836) (lf 85543) (lf 85543)) (node (lf 8389164117101710) (lf 29975142442) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31780457) (lf 14316489170986) (lf 31780457) (lf 31780457))) (node (node (lf 53287563) (lf 5921851526102032) (lf 53287563) (lf 53287563)) (node (lf 89647) (lf 12529507522600) (lf 89647) (lf 89647)) (node (lf 23374361) (lf 9776971914252) (lf 23374361) (lf 23374361)) (lf 215327)) (node (node (lf 28089589389) (lf 13764315330584) (lf 28089589389) (lf 28089589389)) (node (lf 48064167) (lf 15417615608876) (lf 48064167) (lf 48064167)) (node (lf 54887) (lf 11291506264078) (lf 54887) (lf 54887)) (lf 221527)) (node (node (lf 7610840062175368) (lf 8951007156935704) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8036632260609156) (lf 17483234322484) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28628523) (lf 22858987562) (lf 28628523) (lf 28628523)) (lf 13770107686936))) (node (node (node (lf 6907426824589445) (lf 33328787508) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8104935922943110) (lf 6415121812836382) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 54894225) (lf 7327988395808776) (lf 54894225) (lf 54894225)) (node (lf 33355375) (lf 31703726128) (lf 33355375) (lf 33355375))) (node (node (lf 37033092) (lf 12526286297104) (lf 37033092) (lf 37033092)) (node (lf 14914706983) (lf 22568527912) (lf 14914706983) (lf 14914706983)) (node (lf 8741146621743256) (lf 13078212148236) (lf 8741146621743256) (lf 8741146621743256)) (lf 207147)) (node (node (lf 47001235) (lf 11565284741144) (lf 47001235) (lf 47001235)) (node (lf 50161323) (lf 17070110579756) (lf 50161323) (lf 50161323)) (node (lf 27576901) (lf 13075775774734) (lf 27576901) (lf 27576901)) (lf 209261)) (node (node (lf 9998691925764108) (lf 17475986537500) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 14112034313) (lf 8740319682144328) (lf 14112034313) (lf 14112034313)) (node (lf 12886153763527726) (lf 14319999819844) (lf 12886153763527726) (lf 12886153763527726)) (lf 26894700572))) (node (node (node (lf 70153) (lf 33337176140) (lf 70153) (lf 70153)) (node (lf 44386953) (lf 17475986544670) (lf 44386953) (lf 44386953)) (node (lf 6128982939130169364) (lf 11288260397064) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 199555) (lf 16799258171452) (lf 199555) (lf 199555))) (node (node (lf 23529857679) (lf 14175560034320) (lf 23529857679) (lf 23529857679)) (node (lf 16380782793870) (lf 14591099705384) (lf 16380782793870) (lf 16380782793870)) (node (lf 108187) (lf 6696456936770572) (lf 108187) (lf 108187)) (lf 199997)) (node (node (lf 28493292676) (lf 17062862805016) (lf 28493292676) (lf 28493292676)) (node (lf 97967) (lf 7471617203530798) (lf 97967) (lf 97967)) (node (lf 29151847) (lf 6274108103346196) (lf 29151847) (lf 29151847)) (lf 213919)) (node (node (lf 7824008685366414) (lf 27669321756) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 7614145052117128) (lf 21510536712) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32005804240) (lf 8385584908751908) (lf 32005804240) (lf 32005804240)) (lf 13424767036446)))) (node (node (node (node (lf 83589) (lf 28505319468) (lf 83589) (lf 83589)) (node (lf 7125357093) (lf 14592978742300) (lf 7125357093) (lf 7125357093)) (node (lf 6020685853485732934) (lf 25543360062) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31780407) (lf 8599302482993188) (lf 31780407) (lf 31780407))) (node (node (lf 7047339141565572) (lf 8947295231422480) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645746219) (lf 17063668127774) (lf 14645746219) (lf 14645746219)) (node (lf 111255) (lf 14311925774344) (lf 111255) (lf 111255)) (lf 213273)) (node (node (lf 10884489743) (lf 7895887229528080) (lf 10884489743) (lf 10884489743)) (node (lf 15717393957) (lf 17478134029356) (lf 15717393957) (lf 15717393957)) (node (lf 114335) (lf 14312462645260) (lf 114335) (lf 114335)) (lf 215375)) (node (node (lf 19253271209992) (lf 8738251655375896) (lf 19253271209992) (lf 19253271209992)) (node (lf 101059) (lf 17069305270324) (lf 101059) (lf 101059)) (node (lf 12674634408300584) (lf 12254120535076) (lf 12674634408300584) (lf 12674634408300584)) (lf 15419373043728))) (node (node (node (lf 9710085) (lf 26220194868) (lf 9710085) (lf 9710085)) (node (lf 5298136284355380230) (lf 15420836846620) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 10892384785) (lf 25523158064) (lf 10892384785) (lf 10892384785)) (node (lf 65400553) (lf 16790399770666) (lf 65400553) (lf 65400553))) (node (node (lf 72205) (lf 7469963909544976) (lf 72205) (lf 72205)) (node (lf 14911036971) (lf 14591099689000) (lf 14911036971) (lf 14911036971)) (node (lf 31765065) (lf 5780426305054732) (lf 31765065) (lf 31765065)) (lf 198949)) (node (node (lf 21647137417) (lf 15413589063704) (lf 21647137417) (lf 21647137417)) (node (lf 48058007) (lf 14183076237356) (lf 48058007) (lf 48058007)) (node (lf 124645) (lf 14315163262990) (lf 124645) (lf 124645)) (lf 207763)) (node (node (lf 8140299) (lf 8741137873420312) (lf 8140299) (lf 8140299)) (node (lf 5876288089845695494) (lf 8739492632498230) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62772907) (lf 16378094476330) (lf 62772907) (lf 62772907)) (lf 14594741413912))) (node (node (node (lf 18616839) (lf 34142485556) (lf 18616839) (lf 18616839)) (node (lf 14103629349) (lf 7892865451577374) (lf 14103629349) (lf 14103629349)) (node (lf 59089553) (lf 9776431897608) (lf 59089553) (lf 59089553)) (node (lf 33349183) (lf 14319173532720) (lf 33349183) (lf 33349183))) (node (node (lf 10611335695) (lf 14587878463504) (lf 10611335695) (lf 10611335695)) (node (lf 23533014671) (lf 17065010292776) (lf 23533014671) (lf 23533014671)) (node (lf 42571) (lf 5851894561392652) (lf 42571) (lf 42571)) (lf 203057)) (node (node (lf 3898878469) (lf 7259545943953432) (lf 3898878469) (lf 3898878469)) (node (lf 49894554) (lf 17483234322476) (lf 49894554) (lf 49894554)) (node (lf 26511909) (lf 7331425174977550) (lf 26511909) (lf 26511909)) (lf 205711)) (node (node (lf 10069198377858062) (lf 12529507520540) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 14114132489) (lf 17483234322508) (lf 14114132489) (lf 14114132489)) (node (lf 62770895) (lf 5992772710976548) (lf 62770895) (lf 62770895)) (lf 28496930844))) (node (node (node (lf 9804456457) (lf 17070130262094) (lf 9804456457) (lf 9804456457)) (node (lf 15965644998792) (lf 21226350622) (lf 15965644998792) (lf 15965644998792)) (node (lf 7755433910044820) (lf 5992768952880136) (lf 7755433910044820) (lf 7755433910044820)) (lf 206083)) (node (node (lf 27824823947) (lf 17474107500560) (lf 27824823947) (lf 27824823947)) (node (lf 6588486161) (lf 7473265665678376) (lf 6588486161) (lf 6588486161)) (node (lf 25475669) (lf 6696731814679564) (lf 25475669) (lf 25475669)) (lf 209815)) (node (node (lf 14430743) (lf 7471064494922776) (lf 14430743) (lf 14430743)) (node (lf 50163359) (lf 17478134044718) (lf 50163359) (lf 50163359)) (node (lf 29150759) (lf 11702187873300) (lf 29150759) (lf 29150759)) (lf 219519)) (node (node (lf 42286737) (lf 34124355612) (lf 42286737) (lf 42286737)) (node (lf 8177645701662856) (lf 13074975980552) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 124531) (lf 13491046998052) (lf 124531) (lf 124531)) (lf 14594742986782)))) (node (node (node (node (lf 99975) (lf 33337176108) (lf 99975) (lf 99975)) (node (lf 5263725831013024772) (lf 26863505436) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 6020685853350202382) (lf 15347303339044) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65400551) (lf 13078997000230) (lf 65400551) (lf 65400551))) (node (node (lf 7048439728771716) (lf 11976528377872) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14642600485) (lf 8739901728136222) (lf 14642600485) (lf 14642600485)) (node (lf 126663) (lf 8386955540200456) (lf 126663) (lf 126663)) (lf 220441)) (node (node (lf 10884489737) (lf 8952243033784336) (lf 10884489737) (lf 10884489737)) (node (lf 15719492117) (lf 27669325868) (lf 15719492117) (lf 15719492117)) (node (lf 30255981217) (lf 16786373244940) (lf 30255981217) (lf 30255981217)) (lf 211285)) (node (node (lf 21649238665) (lf 8950594840072216) (lf 21649238665) (lf 21649238665)) (node (lf 11428729413) (lf 33317492788) (lf 11428729413) (lf 11428729413)) (node (lf 31333388969) (lf 14315704852516) (lf 31333388969) (lf 31333388969)) (lf 13421544225816))) (node (node (node (lf 43324037) (lf 51157044) (lf 43324037) (lf 43324037)) (node (lf 31050257063) (lf 17070915889180) (lf 31050257063) (lf 31050257063)) (node (lf 13040392777) (lf 5005819820644360) (lf 13040392777) (lf 13040392777)) (node (lf 17144231350488) (lf 15965762910250) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10346570253) (lf 7048438636105744) (lf 10346570253) (lf 10346570253)) (node (lf 14914708015) (lf 6415535471877160) (lf 14914708015) (lf 14914708015)) (node (lf 56994505) (lf 6906326220285964) (lf 56994505) (lf 56994505)) (lf 197927)) (node (node (lf 11014615144584) (lf 10878092065816) (lf 11014615144584) (lf 11014615144584)) (node (lf 93849) (lf 17481623703596) (lf 93849) (lf 93849)) (node (lf 118467) (lf 5992632319232014) (lf 118467) (lf 118467)) (lf 217441)) (node (node (lf 79507) (lf 21217950748) (lf 79507) (lf 79507)) (node (lf 54365831) (lf 7895892329801782) (lf 54365831) (lf 54365831)) (node (lf 121579) (lf 27959271472) (lf 121579) (lf 121579)) (lf 17480959458328))) (node (node (node (lf 37556871) (lf 26894702664) (lf 37556871) (lf 37556871)) (node (lf 6587435529) (lf 21220055070) (lf 6587435529) (lf 6587435529)) (node (lf 108227) (lf 6695219449309192) (lf 108227) (lf 108227)) (node (lf 34290121918) (lf 16795500060720) (lf 34290121918) (lf 34290121918))) (node (node (lf 10615537167) (lf 11976529959952) (lf 10615537167) (lf 10615537167)) (node (lf 32123999887) (lf 7893828866436136) (lf 32123999887) (lf 32123999887)) (node (lf 38427) (lf 6696319497816076) (lf 38427) (lf 38427)) (lf 205107)) (node (node (lf 11422415381) (lf 11977602127896) (lf 11422415381) (lf 11422415381)) (node (lf 42428819500) (lf 12530312833070) (lf 42428819500) (lf 42428819500)) (node (lf 61196965) (lf 21513658388) (lf 61196965) (lf 61196965)) (lf 211321)) (node (node (lf 21650812559) (lf 15415736553500) (lf 21650812559) (lf 21650812559)) (node (lf 31325523653) (lf 7895895551027278) (lf 31325523653) (lf 31325523653)) (node (lf 62758575) (lf 8174203796737060) (lf 62758575) (lf 62758575)) (lf 33337176092))) (node (node (node (lf 20573393543) (lf 17483252431956) (lf 20573393543) (lf 20573393543)) (node (lf 10492233332311050) (lf 17063668115486) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 48729) (lf 7329775102217224) (lf 48729) (lf 48729)) (lf 198921)) (node (node (lf 6132957785691270) (lf 7471613176998928) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 20897309675536) (lf 8740315387177000) (lf 20897309675536) (lf 20897309675536)) (node (lf 24422941) (lf 12250870472716) (lf 24422941) (lf 24422941)) (lf 197959)) (node (node (lf 41758355) (lf 13764315342872) (lf 41758355) (lf 41758355)) (node (lf 66944671) (lf 8741140826210350) (lf 66944671) (lf 66944671)) (node (lf 61197991) (lf 16237689069588) (lf 61197991) (lf 61197991)) (lf 209281)) (node (node (lf 30241272465) (lf 17065815596060) (lf 30241272465) (lf 30241272465)) (node (lf 10891856397) (lf 14521858017292) (lf 10891856397) (lf 10891856397)) (node (lf 64874163) (lf 16377276031012) (lf 64874163) (lf 64874163)) (lf 22591330344))))) (node (node (node (node (node (lf 5639) (lf 23396637740) (lf 5639) (lf 5639)) (node (lf 20003) (lf 28476205084) (lf 20003) (lf 20003)) (node (lf 5984585725245949964) (lf 13075512851468) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 64349909) (lf 13491047004196) (lf 64349909) (lf 64349909))) (node (node (lf 27015844485) (lf 5569595485728784) (lf 27015844485) (lf 27015844485)) (node (lf 8200149547) (lf 8738252460682270) (lf 8200149547) (lf 8200149547)) (node (lf 36375) (lf 7330049980126216) (lf 36375) (lf 36375)) (lf 211217)) (node (node (lf 7259959083209862) (lf 8950593766330384) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 63794867) (lf 12530312829996) (lf 63794867) (lf 63794867)) (node (lf 49759) (lf 15961736372236) (lf 49759) (lf 49759)) (lf 216393)) (node (node (lf 6414433838244998) (lf 17062862809112) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 66944687) (lf 15417615608884) (lf 66944687) (lf 66944687)) (node (lf 8671741968485542) (lf 16375128553492) (lf 8671741968485542) (lf 8671741968485542)) (lf 21915260944))) (node (node (node (lf 99987) (lf 13770113454126) (lf 99987) (lf 99987)) (node (lf 15690632610948) (lf 17481623703580) (lf 15690632610948) (lf 15690632610948)) (node (lf 7825252091006094) (lf 15972892200996) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66973367) (lf 22832767018) (lf 66973367) (lf 66973367))) (node (node (lf 37558923) (lf 15412515321872) (lf 37558923) (lf 37558923)) (node (lf 14645746213) (lf 8953894180286494) (lf 14645746213) (lf 14645746213)) (node (lf 25473621) (lf 8599298724896776) (lf 25473621) (lf 25473621)) (lf 220445)) (node (node (lf 9575653213214728) (lf 11977602119704) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 10915272581735446) (lf 24447577132) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 52837) (lf 8599299261767692) (lf 52837) (lf 52837)) (lf 210263)) (node (node (lf 29167530633) (lf 7473263518194712) (lf 29167530633) (lf 29167530633)) (node (lf 28641168005) (lf 17482429013044) (lf 28641168005) (lf 28641168005)) (node (lf 61182633) (lf 14315973287974) (lf 61182633) (lf 61182633)) (lf 21917362200))) (node (node (node (lf 43330181) (lf 30089971252) (lf 43330181) (lf 43330181)) (node (lf 8104935923207842) (lf 11566090047518) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 54894281) (lf 9638992943112) (lf 54894281) (lf 54894281)) (node (lf 125148) (lf 26324531248) (lf 125148) (lf 125148))) (node (node (lf 19364385924) (lf 8948394743058448) (lf 19364385924) (lf 19364385924)) (node (lf 8468059663) (lf 8737704047041576) (lf 8468059663) (lf 8468059663)) (node (lf 59093657) (lf 11703822603276) (lf 59093657) (lf 59093657)) (lf 199979)) (node (node (lf 13380115) (lf 7892177451498520) (lf 13380115) (lf 13380115)) (node (lf 127657) (lf 34124372012) (lf 127657) (lf 127657)) (node (lf 124579) (lf 11701385712654) (lf 124579) (lf 124579)) (lf 207209)) (node (node (lf 9998691925767188) (lf 14589757504540) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 9816541705) (lf 17069305272392) (lf 9816541705) (lf 9816541705)) (node (lf 12886153764588590) (lf 14319194513470) (lf 12886153764588590) (lf 12886153764588590)) (lf 42756124))) (node (node (node (lf 52240007) (lf 27700010060) (lf 52240007) (lf 52240007)) (node (lf 44387977) (lf 14589757511710) (lf 44387977) (lf 44387977)) (node (lf 6128983214411523140) (lf 14315161690120) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 100727904) (lf 16244131530812) (lf 100727904) (lf 100727904))) (node (node (lf 21378702983) (lf 12526286301200) (lf 21378702983) (lf 21378702983)) (node (lf 13080233331854) (lf 7895065817026600) (lf 13080233331854) (lf 13080233331854)) (node (lf 113355) (lf 8596275604768780) (lf 113355) (lf 113355)) (lf 219447)) (node (node (lf 14588969297028) (lf 14176633772056) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062190623) (lf 15416541866030) (lf 17062190623) (lf 17062190623)) (node (lf 64342693) (lf 16239310198804) (lf 64342693) (lf 64342693)) (lf 221561)) (node (node (lf 7824008820896918) (lf 24441804828) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 31325522569) (lf 8953903038656608) (lf 31325522569) (lf 31325522569)) (node (lf 62771921) (lf 7330053738222628) (lf 62771921) (lf 62771921)) (lf 21918935070)))) (node (node (node (node (lf 69253) (lf 19957292) (lf 69253) (lf 69253)) (node (lf 85667) (lf 13768341875740) (lf 85667) (lf 85667)) (node (lf 10892381711) (lf 41985584) (lf 10892381711) (lf 10892381711)) (node (lf 17075377129684) (lf 16377276037156) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 27022140041) (lf 10464707751952) (lf 27022140041) (lf 27022140041)) (node (lf 6051088909) (lf 8739489411272734) (lf 6051088909) (lf 6051088909)) (node (lf 114393) (lf 15961199501320) (lf 114393) (lf 114393)) (lf 198933)) (node (node (lf 10876100109) (lf 17474107512848) (lf 10876100109) (lf 10876100109)) (node (lf 8201201173) (lf 14591904996396) (lf 8201201173) (lf 8201201173)) (node (lf 115423) (lf 12250873095180) (lf 115423) (lf 115423)) (lf 216397)) (node (node (lf 19253271211028) (lf 7260508016634904) (lf 19253271211028) (lf 19253271211028)) (node (lf 97440) (lf 14183076237364) (lf 97440) (lf 97440)) (node (lf 12674634408839208) (lf 11429486808100) (lf 12674634408839208) (lf 12674634408839208)) (lf 13424763366416))) (node (node (node (lf 9703941) (lf 17068648362030) (lf 9703941) (lf 9703941)) (node (lf 7394316839) (lf 33317492764) (lf 7394316839) (lf 7394316839)) (node (lf 107089) (lf 29975148586) (lf 107089) (lf 107089)) (node (lf 31779433) (lf 15965762904106) (lf 31779433) (lf 31779433))) (node (node (lf 44899979) (lf 10877016226832) (lf 44899979) (lf 44899979)) (node (lf 6589011495) (lf 13766462822440) (lf 6589011495) (lf 6589011495)) (node (lf 25473609) (lf 6694807669316620) (lf 25473609) (lf 25473609)) (lf 217375)) (node (node (lf 21647138441) (lf 20421031960) (lf 21647138441) (lf 21647138441)) (node (lf 48064151) (lf 17066889341996) (lf 48064151) (lf 48064151)) (node (lf 58987) (lf 21512085518) (lf 58987) (lf 58987)) (lf 212315)) (node (node (lf 79387) (lf 7895888303269912) (lf 79387) (lf 79387)) (node (lf 15696546595972) (lf 17072526508084) (lf 15696546595972) (lf 15696546595972)) (node (lf 29152811) (lf 13079559568426) (lf 29152811) (lf 29152811)) (lf 26212341784))) (node (node (node (lf 69127) (lf 33317488180) (lf 69127) (lf 69127)) (node (lf 86569) (lf 7048440515153950) (lf 86569) (lf 86569)) (node (lf 59089609) (lf 8172413332232200) (lf 59089609) (lf 59089609)) (node (lf 33355327) (lf 31972685872) (lf 33355327) (lf 33355327))) (node (node (lf 37821060) (lf 13763241596944) (lf 37821060) (lf 37821060)) (node (lf 14910508559) (lf 14178781259816) (lf 14910508559) (lf 14910508559)) (node (lf 48733) (lf 13490529011724) (lf 48733) (lf 48733)) (lf 208171)) (node (node (lf 7400970914441363) (lf 11565286838296) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 47011483) (lf 17482429013036) (lf 47011483) (lf 47011483)) (node (lf 27576869) (lf 14312731074574) (lf 27576869) (lf 27576869)) (lf 197999)) (node (node (lf 81439) (lf 22560133148) (lf 81439) (lf 81439)) (node (lf 14114132549) (lf 14596199980108) (lf 14114132549) (lf 14114132549)) (node (lf 66969323) (lf 16244145182788) (lf 66969323) (lf 66969323)) (lf 51157020))) (node (node (node (lf 3359904263) (lf 34142485580) (lf 3359904263) (lf 3359904263)) (node (lf 61166245) (lf 11978409008158) (lf 61166245) (lf 61166245)) (node (lf 32940337813) (lf 11288263542792) (lf 32940337813) (lf 32940337813)) (node (lf 201607) (lf 7331843934292030) (lf 201607) (lf 201607))) (node (node (lf 27824824975) (lf 14587878467600) (lf 27824824975) (lf 27824824975)) (node (lf 16380782791822) (lf 15415736571944) (lf 16380782791822) (lf 16380782791822)) (node (lf 104091) (lf 8174200575511564) (lf 104091) (lf 104091)) (lf 203069)) (node (node (lf 28494080644) (lf 17475181238296) (lf 28494080644) (lf 28494080644)) (node (lf 97951) (lf 14591905011758) (lf 97951) (lf 97951)) (node (lf 27577927) (lf 11289874155540) (lf 27577927) (lf 27577927)) (lf 210303)) (node (node (lf 21650813585) (lf 28476200988) (lf 21650813585) (lf 21650813585)) (node (lf 8177095005538440) (lf 15346490689544) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62511312) (lf 8596691142857764) (lf 62511312) (lf 62511312)) (lf 13770109259806)))) (node (node (node (node (lf 99973) (lf 30107549740) (lf 99973) (lf 99973)) (node (lf 13569905189) (lf 15417615608860) (lf 13569905189) (lf 13569905189)) (node (lf 6020121941324106766) (lf 26348660292) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33353271) (lf 11704603792422) (lf 33353271) (lf 33353271))) (node (node (lf 7048438653193348) (lf 10877012555792) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14641550861) (lf 17475986561054) (lf 14641550861) (lf 14641550861)) (node (lf 108231) (lf 15961199507464) (lf 108231) (lf 108231)) (lf 214297)) (node (node (lf 6581131785) (lf 8740312165951504) (lf 6581131785) (lf 6581131785)) (node (lf 15717393941) (lf 24441808940) (lf 15717393941) (lf 15717393941)) (node (lf 115297) (lf 15961736378380) (lf 115297) (lf 115297)) (lf 216399)) (node (node (lf 21649239689) (lf 8949357889481752) (lf 21649239689) (lf 21649239689)) (node (lf 102083) (lf 17481623703604) (lf 102083) (lf 102083)) (node (lf 65393383) (lf 22053681188) (lf 65393383) (lf 65393383)) (lf 17068640497680))) (node (node (node (lf 18106885) (lf 26886311988) (lf 18106885) (lf 18106885)) (node (lf 5299825684777029154) (lf 17070110579740) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 13040393801) (lf 25526303792) (lf 13040393801) (lf 13040393801)) (node (lf 65399529) (lf 13079533877290) (lf 65399529) (lf 65399529))) (node (node (lf 3896777227) (lf 8736601314180112) (lf 3896777227) (lf 3896777227)) (node (lf 8468586023) (lf 15415736555560) (lf 8468586023) (lf 8468586023)) (node (lf 23368217) (lf 5991532539160588) (lf 23368217) (lf 23368217)) (lf 199973)) (node (node (lf 28089588361) (lf 17062862796824) (lf 28089588361) (lf 28089588361)) (node (lf 64843431) (lf 14595394670636) (lf 64843431) (lf 64843431)) (node (lf 117443) (lf 15964430716942) (lf 117443) (lf 117443)) (lf 211297)) (node (node (lf 41760403) (lf 8952244107526168) (lf 41760403) (lf 41760403)) (node (lf 54366919) (lf 14592978753590) (lf 54366919) (lf 54366919)) (node (lf 61707947) (lf 41973808) (lf 61707947) (lf 61707947)) (lf 15419375140888))) (node (node (node (lf 10231303) (lf 14182432414774) (lf 10231303) (lf 10231303)) (node (lf 6587436553) (lf 8737290388000798) (lf 6587436553) (lf 6587436553)) (node (lf 15421268398224) (lf 9776435043336) (lf 15421268398224) (lf 15421268398224)) (node (lf 6885977045520137278) (lf 14319978842160) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10615529999) (lf 15412515330064) (lf 10615529999) (lf 10615529999)) (node (lf 32123999911) (lf 17477328726056) (lf 32123999911) (lf 32123999911)) (node (lf 63059) (lf 5992632050796556) (lf 63059) (lf 63059)) (lf 197939)) (node (node (lf 7121154581) (lf 7470652178059288) (lf 7121154581) (lf 7121154581)) (node (lf 46748826) (lf 17072526508076) (lf 46748826) (lf 46748826)) (node (lf 62247653) (lf 8386956345506830) (lf 62247653) (lf 62247653)) (lf 209263)) (node (node (lf 10069198377856014) (lf 13766462820380) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5912387943877872708) (lf 17072526508108) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770863) (lf 11429457447972) (lf 62770863) (lf 62770863)) (lf 28505319452))) (node (node (node (lf 9808650761) (lf 17482447125582) (lf 9808650761) (lf 9808650761)) (node (lf 10488109895271434) (lf 14177439082526) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 8600134121530516) (lf 11425699351560) (lf 8600134121530516) (lf 8600134121530516)) (lf 208131)) (node (node (lf 23529856647) (lf 7049400708787216) (lf 23529856647) (lf 23529856647)) (node (lf 20897309677608) (lf 8739903070313512) (lf 20897309677608) (lf 20897309677608)) (node (lf 25475661) (lf 6907838048785420) (lf 25475661) (lf 25475661)) (lf 222127)) (node (node (lf 14433815) (lf 8737701899557912) (lf 14433815) (lf 14433815)) (node (lf 66944695) (lf 7895891256059950) (lf 66944695) (lf 66944695)) (node (lf 62771943) (lf 11702191019028) (lf 62771943) (lf 62771943)) (lf 221567)) (node (node (lf 30241275537) (lf 23367539740) (lf 30241275537) (lf 30241275537)) (node (lf 20748875) (lf 14527762571272) (lf 20748875) (lf 20748875)) (node (lf 30729779) (lf 14315683864612) (lf 30729779) (lf 30729779)) (lf 15419376713758)))) (node (node (node (node (lf 75403) (lf 34134096940) (lf 75403) (lf 75403)) (node (lf 5263726380768838660) (lf 14183076237340) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 28105873039) (lf 28362956836) (lf 28105873039) (lf 28105873039)) (node (lf 65400503) (lf 14315952300070) (lf 65400503) (lf 65400503))) (node (node (lf 71179) (lf 19340998672) (lf 71179) (lf 71179)) (node (lf 8200149517) (lf 7895889108576286) (lf 8200149517) (lf 8200149517)) (node (lf 102039) (lf 7331836686534664) (lf 102039) (lf 102039)) (lf 211229)) (node (node (lf 9573450028423176) (lf 8953892301238288) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 15717386773) (lf 28476205100) (lf 15717386773) (lf 15717386773)) (node (lf 15491736383696) (lf 6909212438330380) (lf 15491736383696) (lf 15491736383696)) (lf 212309)) (node (node (lf 42283669) (lf 14588952221720) (lf 42283669) (lf 42283669)) (node (lf 13576213061) (lf 34124372020) (lf 13576213061) (lf 13576213061)) (node (lf 61197001) (lf 16789606033444) (lf 61197001) (lf 61197001)) (lf 13422886408216))) (node (node (node (lf 51712645) (lf 27691621428) (lf 51712645) (lf 51712645)) (node (lf 24607805063) (lf 17483234322460) (lf 24607805063) (lf 24607805063)) (node (lf 10891858449) (lf 5216926054750216) (lf 10891858449) (lf 10891858449)) (node (lf 33355379) (lf 16240641865770) (lf 33355379) (lf 33355379))) (node (node (lf 10346568197) (lf 11564219387920) (lf 10346568197) (lf 10346568197)) (node (lf 14911036943) (lf 7048854174194728) (lf 14911036943) (lf 14911036943)) (node (lf 65385173) (lf 8313701114325004) (lf 65385173) (lf 65385173)) (lf 200999)) (node (node (lf 14313150027912) (lf 6414433812757528) (lf 14313150027912) (lf 14313150027912)) (node (lf 127671) (lf 27669338156) (lf 127671) (lf 127671)) (node (lf 118435) (lf 11289065703438) (lf 118435) (lf 118435)) (lf 220075)) (node (node (lf 79499) (lf 21220047900) (lf 79499) (lf 79499)) (node (lf 8106588688450694) (lf 8740317266225206) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 121573) (lf 31180509232) (lf 121573) (lf 121573)) (lf 26213891100))) (node (node (node (lf 39654023) (lf 14183106911304) (lf 39654023) (lf 39654023)) (node (lf 14105727525) (lf 12528165345310) (lf 14105727525) (lf 14105727525)) (node (lf 124627) (lf 7328538151626760) (lf 124627) (lf 124627)) (node (lf 34288024766) (lf 16799258171440) (lf 34288024766) (lf 34288024766))) (node (node (lf 4866635141830415366) (lf 7471063421180944) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25681546895) (lf 8949360036965416) (lf 25681546895) (lf 25681546895)) (node (lf 63003) (lf 7329638200133644) (lf 63003) (lf 63003)) (lf 207155)) (node (node (lf 4974933053048890372) (lf 20414748696) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 97855) (lf 13767268132910) (lf 97855) (lf 97855)) (node (lf 64346853) (lf 12253580518420) (lf 64346853) (lf 64346853)) (lf 213369)) (node (node (lf 25677872783) (lf 17065010286620) (lf 25677872783) (lf 25677872783)) (node (lf 28104298121) (lf 8953900622737486) (lf 28104298121) (lf 28104298121)) (node (lf 34288279215) (lf 11704335356964) (lf 34288279215) (lf 34288279215)) (lf 34142485532))) (node (node (node (lf 27017941639) (lf 17072546181216) (lf 27017941639) (lf 27017941639)) (node (lf 45962891) (lf 17475986548766) (lf 45962891) (lf 45962891)) (node (lf 45639) (lf 8174200038640648) (lf 45639) (lf 45639)) (lf 206089)) (node (node (lf 7258857692533894) (lf 8738250581634064) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 91699) (lf 8951421621282856) (lf 91699) (lf 91699)) (node (lf 24418845) (lf 18806235148) (lf 24418845) (lf 24418845)) (lf 209223)) (node (node (lf 48049811) (lf 20421044248) (lf 48049811) (lf 48049811)) (node (lf 50163375) (lf 13768341875764) (lf 50163375) (lf 50163375)) (node (lf 62770887) (lf 12251946837012) (lf 62770887) (lf 62770887)) (lf 13420736819216)) (node (node (lf 59064985) (lf 24441808924) (lf 59064985) (lf 59064985)) (node (lf 14651005453) (lf 15346491738124) (lf 14651005453) (lf 14651005453)) (node (lf 16937804211378) (lf 16789594464292) (lf 16937804211378) (lf 16937804211378)) (lf 26216519720))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc8a95000d91a00398e200084a263e849e196842612f99422be849603480d600d97ee5fc861629a8bfa2518c761a589962d4400364680020a5855a003875a6384297196842600398e20d184ee122849a1348b02650994a2a7843a643869a64a993614c857a0a5443b109800e638840a142856a2d784f23648eb635c843a01a9ce262f44ef196842600d86150d1c65a10997ee5fc8a762a086122fe8bf6126994e007803203580d2032894662c8346141990d0d1c00e6388aa61028566142814613b8d923ad8d7210d863e62f83460b2475b64a85320a5ce8a0a547470038db2638400364698fa0009d2615b869a64d400364680023b48d6a64a829700398e210285322dd994e1d699462a8843610e98f6015806e0a5874664f475b1098bf6337800e638840a5fb97f22af875e10c843a63d8aaa2a79ce264f9942198872a02488e21ee87591d7cabe00398e2015806e01a993e62f872a238875d2ddc40a2a9863610d400363e991a0008ea12d5d9466528b562dd400335e800e638840a1918da211a8a4e0009d463a28439751c00e63398e13a8d91a109800e6388ea21858bf665398ce00398e22a9840a64a863637784353a8d91a0a5800e6388ea2633c53264a4ea300398e262f806a10298f610c8e8b35b8ed636985ed377cd723ad8dde1ae4db3102850a13b4da300398e2102864619698fa128846d337c65e0a68615336c97a251474723882d917cc0d612544570249d150efc41e00398e264a98f61868636648994e1968bf6738400f1d184ca003414336a809f3ad8e89005c37e0de8051003c1420039d521d184de650868e19d96467528c5e653400f63e874613799422b898ce749990e104849e648800e3638cde35f846e74e864a62c99360058b5e65285ca75a401764898ce7499d52050960a63e874612798ce643841274984de6508ae20038d8e3378d7e11b864a64d9d3a62c84720278ea23628cda3688456754991a172994a17c8b92084881a0ef81fd003d8fa1d184de6508ae26339d266439d52127814210484f213b8a5e003801611c8db21814b5b1048d7a362847200384f5115cb5a751992200f80226339d2663e990e1048746127841a13799421158ae229a846e19186152d6c13e00898ce749990e1049d521068b59751c13e00898ce749990e1049d521069d462d6cd7e3378d8e13d8b5a7539945751c13e75c9d6e6339d2663e990e1049d521d1849e646846e74e864a62c9936172994a2d79d4613d5d7363e87462b884de6505d6f6339d2675a4cd7335801975add520509609759c5aa032850629c8499633c7461378be21d184de65084ca63e8ae21039d52127814264698ce62c80ae15c847235e8cda37586ba64a58cf2da841a05785ba14143bf0ef98cd758c40e156846e11c864a02b993616c98b1757c086756c41a1155d5775685f91d1c41a11287466468ac66518546111989934eced236b4cf733d8d39114c41a2b184513a5c72a1d74bdb0358945200cb7617b8bda3a54747050874664f86822b19946111989a2009635111c41a021844574fc0ca1244bdb3b58da51a0c41a11245c73b48d79050d91a1068682050844a1118ac602199461519899050c68210681422b18449050c682360994e651991a1068746112844664f8a622ae801e021808e650989a62f880274f862e0508bda648865a1714d831068ace11246831a09922360808e62f861e64a4d831a0992210684562b3994e1889929338cce23605d53646841a75484562b1994615099291a0c41a75598be023845629a9ce20a58681756cd7a3b48da11a0c6820b25d5764a863a65386767525d53021989a646853e64a5d4f2b18455752c41a2b38bf611580261855d473628cda36885ed750c01e008849229c8505407c72a0258ad21d550173b48d8936ccd7e3b58db137cc0321414d0710684451d1c41a0258ad211341872a8806a11041437508b1258d855a405901e0158086025808e6269d3e64f98be2a6814264385ba2f8414305081863368d8a13b41873418df206182ba1d15d4363e901a5859d2615c857662c994a0578b6a1415d3f62698b209f821a4685d3b10480ae161847174dcd0e74ccee23545d2f2b08c85082c3ae2458d5a3b18e51081c20600c8209642cbf630758f7638992a18c98bd63ad1e64c380ea5ca45830298ae211c456315898ea640856e642456316098f615898ed160c582157991574acbaa2a54e0f3ac8e0d749d8fa646855e6435d2312c84a26395d1f287898a29047cb2889cf91eec7ca1ee8945746dcea0f687eb0dc80511f7c7ea24887dd745c72a2388aca1d75d1339c8b2b3b68e3d2c9cb2a2938b25743c9fa234838a742ce42741cec63515d0327c838a28c9cff3508eda39c4e331fb880933cccf238c5cfb1db885573dc6921a294ad73cc32673bcd523b88d2573ac2fa0db83d9171c5c61265ce70dd83cd048c1221f8499f428909a2a548fb22c88fa26788d5056c2ee0e94153054815a2785ce30a58615) (ReplayFast.packedGroup 6 0xc94a570d88a1a115957225889f233195762898a5628c8dd239b4df30bb8362286845655c84020fd956e4a6896233195762898db60c78d26374c6e23b88cbe3548bb605686c25544db70ab9555304c45655c8a2a0fa83f245c956e283896227c8cc655d86fa32f8b822ed8bb2554956621d81ae28c8e6e3b88e26304883117bd39e5568db652382ee37485ee55b898e25d929a55a8ddf0ac89fa1928ddb3008b0517bc926247845655c8cc617b9575375c2b20c74dd3374956e0efca1e0ef4dd311595723319576372c6e21c74db74e7845655c955a36d8dca55b898e25d929a55a82ea27e82b21928c065554dcb249845655c8cc62d6957536ec8aa2914db736d957624dc6fa28a893632e4db728a8db60ef956d36dc45633195711c4ca2a1c49ce5140c6fe1a986aa183850136cc89a2154daf2de8c85112caba1124da328a8da1369c95e2218a3124dc9362508da31b79ce523bca0a23b44ef22d84ed359cdee3594457115939d367cd5a1938d973b18dc935cc31e358ce76350cec634b44571158d422c1956d350c6924a68d4219f955a0ba85f255d8a161158ffa3ff89f2259831e34b8ec639d81863228b7a2df95623588d7231e8d9330e8d8f30c8a95362c9163498ee23934d7b1888ee2371864d35cc87a2d1955d294ca523544d6b02082ca00f81992ffc8be2ff4d63252898a264956e5578a0e21e8a31350c69255582ae4a64d371649c9d337c8b623b4c3722d88e5304c7ee5584bef10b8d290a5c3620b982960e9413b73b831d04dc13600781392c1ca063234457115957630d8a263fe8ffe3028c122c14ba75548bbe55944f322c84f12e3cc362ddca2632e4b5b2898b571be8cb92c1ccb6297cb9e2e98a95294cee239b475f0dc81c20f2464b25688b219246bb37b8dd1115c4564e745f72d98505115c6ba1d78c1655a85f611547ff3b88edd115ca525238c1655a894e1ae836227e88b22858c022358e3e3908eda3b18e723518a320e28a5e55887fe1fe9ace1159b9d1aeca525238c1655a89fa22c8a1630086ba55b894e29795560ae95622358e3e3b68e7228c885e21e955e2a9cb462f946bb0d889fa22c84021ae83fe45c929a25682e62358e3e3908eda3b18d5634a8d460e883262a8c2160e24a5f55582ba3048c0a27e88b22858c023fe8ffe25388d638f8eda39c8a322178b7a11095622cb88665599d2a2f84a53305956a22c8a163008a520fc83e20fa956e4a691724e789ea25382b22358e3e3b68e7228c8a572209561294cffa30286de0dd8a2a73986a60be830618545031408a95293c7020c19ce51d7d56e13dca1e13d475b38f87473b68e051aec2b21a49299192c8d60c7860338f8eda34a45f70ae955517ccc3628985ef1b88cb915ece3e3b68d5513dc98a0ef44f32358e423b18d460e344433028c122a5443339f8d6110bceda35043bf2818a410a5c38e067cd523b88d3d061c96628c406b03d8d7a3b48cf9019cb0a2c18945004c3462fd804e2a5400b1078b0a17c4003646800e63898ce00040070208199000c432646800e638800265084be0678d6e3b58da615685ed000c43213d992a000992200398e201a98be001800a1ae8dd63b48d8a004400b1028a522978009001d91a10b843213d8212156800e638840a36e8eaa3658012294844201580060198746626843a643401310c801263e842e084991a156800e638840a13c990e16a98b2086989a020843901ac43213d83be64d855a000992200398e2102806a0a3818611099462938a52295860636e8eaa3a98bc60a5994913dc432377992911ace7e34d443b0558189004d91a00398e2128800264883be64d864a156840a0678d6a3b48d7a36b846a004860110bc43264a842e3698ed637686b910dca4e2948b8d10cc002648800e10c98e110bd91a15685f50efc00e638842e6438b5a0ef442f10d800e63885a664684a263e43bf10d800e638840a0ef8eb6364991a12898fa17085be1d643bf10b8db635c843600398e2102991a12898fa17085be65298b213d8d9e37a8e9a2d58002648800e638840a0ef994e18a8bee002c44200286050efc00e638840a1d783be110442f36d8436000992200398e21028a5610b843a62f828e181443b00398e22a9994e2aa845664f4437000992200398e2102843a63e85a617085be646990e65298b214284f63648eb635c843510ed92a2a8990e000992200398e2186851a2a8990e00398e2067843a35a98b23b485ca15e99492d6c50a6464aa3000992200398e216d991a6528aea7588d7a3b48d6a6338002648800e638843706784331869929067c00e638840a10c8436015806e01a8aa664f98be745994d065c196008819d238cb022da8df212647bb2fe894515ecb5e15e475b65298b213dcb5e164814613d443b02b858610287ba11c8a4e296843610e87591eec40a35e8d7e3b48ed635a8d8e10d8a521d6c14616184f515ec58a2ba8b5913bca0223b443b4058d690d1c4262fd86150a5ccaa2e340d7)) (q (ReplayFast.packedGroup 6 0x2f85db3295882976bce1e3915dab11684e9769c1a210f5da325d83bd6b1c73a6b15d9f2b287556c6c73a6c65d9b2818a45292c98a2925d9726e882d764c75a1ec5d8f2dc8c89558c9fe0ac9561762c98628f5d872ad875575dcb4e1f746031808319759ca0225d8a3d750ccd63475d2b0258ad27565d237588cb5746c7ee20a5d0f27c9d7d740c0921d55b9f70e9d7d558c73a3bec8d23928cf636d4edb0ba8db53b5c9fa75f8e763b4cd4236d4ec72e08b722f54ec33a78be13accb461db87d53abc07601f88e90bfc2fe0144eab2849d753a7cb6274a4e932649b9d13cc9fa13c4297286829539fca2a7464e6b22c9d0d399ca0e7404def30b9561004c4260044db32888db1369ca0e3694caf1089d65238c422238474312b9d21160c4b616046071089d410eaca1a0ea44fb105860511cc40e11c4477103847511bc40e11b441310484f91c8c7221d048db22c88d920bca1220b48d722c88d5233c8b223343b328683b10e8ca1a0e843af28683ad20eca1632b4837284883920cca1220d482b284882910fca1220c440b102843d370cdee3704d0339f8d0135bced635b414b3ac8149387ceb23874d173ac8d1537ecec637e4e173b18ec137fceda37f4deb3b68e1533bcdea33b4e6337a8ef9397cdea3ab4e5b37a8e9137dcdea37d4d0b39a8d0933fce6a33f4d233aa8d211daced21da4cd73b48cd5395ced23a749c339989c1394ce622704dff39789c1245ce5a2454dfb3948915340ce56245476b37e876933bcdfe1da414b3408149006ccee0064ce73398019760c2ee0e9ca1a0e95d7f2598a332838a3174fcbf60a6865e185474b2828749648c88e6484ea71008ea5739c41e74f47531ca87510a7c8c20a7444f106844d125c41e125449b1078499291ca1e2914a432878a4128fca1e28f44931078491123c41e123448b107848923dc8b623d48eb22d88e923cc8b623c47f71cc87f51d5c72a1d5484f288884d292ca1e292477f1cb877d141c42214148532888851212ca2221248572888855216ca222164cb72898cb532fca2632f46171098615738c42673843d728a83d50f2ca2a0f24cc328a9ce50f3ca2a0f343d328a83d11c0ca2633043071c0830573aca2a73a42f30bc83590f6ca2a0f65d7b27a864975dc3a226e882d0b5c0360b55d730ba81872598a0e0c98d620615d6f2648b4631e5d6b09d81351d2c8b63068749758cc1a3038a5d63dc2b663d5d532de8ba5753caf22d45d47288876e2515d2762499d612d9a2d1d7ca2a1d75d170ba864938fce3e3b68d2a0c547471d98e321ec87463855d0738f89123b68d2a0c84ea33a88c61070c1c207380511c4c2f61c443e70f98a4d73eca1a0b983a5112c41a11247bf1ef8135382cec63825c3b35883156e7cb462298be62f88b7e2de8bae6b3ca961108c3231e59472df9945653c87a5a34d4f37b8d4d0fbca060fb594b03c919d651cb7a2a559232ee9921650ca062d54dbb21896851c5c7164e743ef28783ee36e593f2c48c6164dce26380592328a81f673e48d322c88d1646c1760e4590f05d87ee20458fb0b982ae27e98f73018649638c9fa633c2b219258bf03b824d62ccb622e9555327f9551375cdd60c796a20a888ef25f88ed13cc2ba13c57f318b86220e34dbf3568d961954ceb36f801a39a8ce95fbc2e60c7470f1c3939d55dc8a62f855730398325056ca1a1b2815955bca1a1b0815955ac996046828a0a1814e066808a02087da559c93e0d64ee330194b9346cdee3464e273b88e2517dc0e603b92c50cac42217d43170ca89020c555631b18cb94e7ca264e748ef22d88ed557c87627c8a0e1fb95563438d163b88eb23898e7a20b88fe28c555b22c89560ae8c0627e88d5555c17621a8245523cb1625a80ee1d988721ed4c3b30e8b2e31e48e72518c7a2d1877d1d2c74a239539f2ed8cbd23bcc1623b529b2da8b662f751736459c3a1299be536dc95a3754cbb117865517bc88e1f2445732e85ee4e783f252383620ff929a0b9845655c897210091722818b5636d955e03a956234bc31a27f817634b9d060e2430728a83060dd83d9554c1760e250173068c0e2a54fff0ae89fa30184f13fec9fa0ac8ee70b9864917bc5ee3b7c6d61c74cbb32e956d3adc9d21a94a4f28a8a4d390ca1e3904ea72878db93a8cb2a3af4e9b04180fa0144cbb17b845655c8cc655d86ef2898c4e1bb8cb93a2c8b21ce88cd393c0720644dc73b88dc5390c98e2904e2f0c0814e0144e071d98c133b88e4e2454ba73108c4a2a54b57287889e2618a3d295cee628dceb238b45ef556939e17b8ba6247892630491722d5948e0bb8a5655b8a3626389764a6956a37cc9fa0ac864a354cc023234b5711595720fc956e3318b5655d4c130fa8df25234ba7304948e37c9172295956e0ff929a115957225c8a5655b8a1e0bb83622868a0628f8e0655d8db60c78d263b88d5205683a21af86c206a8ba632f4e07115957225c82ee28686ca0568d522278ee25578d26374c0ea) (ReplayFast.packedGroup 6 0x79792d63c392c21bb92de3319edd3c3cf0e4b78f123008fc679392760fa91164af89fa0ae88d62ca8e7228c88824b24fc730089fa3558b2a23582ba4af4f133c392de27e8c8a2dc8b7e2de92ca3c48e6e39c9d3210b8dea79392760fa9116065888205d8816204873a26e87ee4b1838a4b388ca2239a4d3c4cf463d08a32331887a4b692c6363c99275b8c3a3634f0f7a192da4b28e922ec92ce21992be7a89d125564e931b88cbd294ca527a84dd7797881e3c38dd63a4867e5ab82b23c483ea46b867611580e60c58d2a2ca955a5904f133a4867e5ab94d20b982b227e8f113a4de5e3a442df03983150b4c2de00982d13a4ce920fa867e32582b219d845646880e670e9ec93a4ce920b9867e3f14e9319f8e920fa90193a4c67e3a44fc733194d53a4c2b227e8db63318d2a35094d610b8b2a39d83622348a327ba8389375c2b227e8e9259682ea3758f125ab4dd737594d20fa91ae30b82ea0ac89fa1c6868e36d864a59084563498d2a3008dc610b8c8a2df9686065868232381765588eb60e6967217f86362d1865266c84b26704dd70ba8dd53a4ce923f183ea46751a333191b1467d01a0ba8cc6597501b3258db63318d4246c8e767b24fc73a484060849e6236d8cc6349965e5358eb374c9e4d3a4c2b227e868e1158e920fa8eb20ba9e6203983163508e7628c88825934eb30ac89fa36d8d2a3508b2a39d88d228c87362178fc63698876220966659f89923ac4fc727e8db63508e7628c8d26371919a4688dee5588866464919e64891a53a4c68e11582b227e88b210182127988db63498d2a350842e2ca8e762348a323a494be59383621fe83893a4cdc674c8a1630b9e4e37b8c123f18fca52d87863a494c13c3c81e7979ee23c386ee5ad901a0fa91b60ac8676115964a0399de1406d6b253682e67b94f0f0ac89fa3c3965a5ab82ea3c4c64a30196413c3deee0fa82b227e871a3c38f1224382ea598871632f960e2e08bb2593965222081ae7a89e2220c4f130ac89fa36d864a3508c0239d8c8a28c88824064f0f1c68f0e3c49e6246d864a2dd8c027bcdd523225eef10182127989ee57bac7fa5a25ee70ac89fa1c68db61928d2a3508c0210b8b2a39d8c8a2348a3240687fa0e283625368fc63f29ee5406d68e40690227b9dd522dd5ee37b9867e7b85ee77a196b17b8c81e79782b227e871a2e396620ba8db634a8d4210b8b2a39d968e2348a3222087fa46d838a0fa8362536502b2648b461f5502740996aa73c9e4d409ca06409902a62cc6e262c8c8d7b7c67e4b64aa335486030b9836225682b227e86022358e3a3929d323538aa20e85edb3009d8d15ec3a615e88d532bc15e32b5e972ab8c89375c3627a58d5a3508dd57a5c15a17c96b1799c1f62165deb2da85ae141481f20784020fc91364de924a4f782e62568a0665093d203a8c8e30093ca4f582b627d86013e0c8962ee8be1358c9ce28f481f4f8881e1bb93ea3588cc64f94d6319f881f4f3924a79793de4f8881e0ba89ea7ae8f863e086e22dd9d523228c0277a93c9207d3ce2079e660ba93ca4f582b6220831e3589ea1207c2ea28388b217c93ea30b9e961b289ce4f282b60c78d263509d323048e760eb87627a881a2207885e21393d97b4ded24b75ed72d38be5642cabe6425ed333192d97b3ccc65a95ecb7a888827b1d68e33196897b0d62633196297afc1561415ebb4f98cc64fa5eb73718d257acc7322785eaf06e83a17aac8ce7a9c78a3185e8b1b39e897a8c9ea28c5e9f2ec88497a6cd523185e972568c8e4f28c022d05e931ce9cc97a3c6c27a2c1a60eb5e871c68b8d2d0c2e60ad831e1928d262699d320564b3b2ce8b422a55e8333b801962ccc922af8b7662c8cbd79fcabe3075e7b331964979dcabe2d88a9579cc0e60615e1306a9e1210f5e6f06a824179ac1aa0e85e6744d83ea4de5e630ba82e646683ea52f5e5f79792d225996a1797c95a25392d5796c0e675c4df737d8d75795cc2a3185e531ce82ba39a5e4f0d88159792c3620e95e471df8945772c1aa7725daf2339dae2055e4327d8e3276b88cd34fcd3e74c8e26785de160e85e3f2d3889e1f95e3b2df875578dc76e2125e330d8838d754cb7e7545d1b24989420d64eab1d99d19079c3da07981ee0144b871d98ea9200cb8a2e1880178bca5228c5e2b1838bfd789c73a691c1766914ad32b48e95788ca3639e5e1b78688d5787c8d2786cb2a39c8a31785c90e20b5e1326e83a1783ca0677d5e0b10b8389781c0ea0c55de705d9de535ccd7228c5e03022875577fcd427745dfb25083cd180c6022355df72618a41352c8123878d493aac1aa3aa5df304a80360b25def28d8d5d77ac2b61925de727f842e37a838a26e8809778ce3e556474f045874e1f65ddf0dd83d9776c03e0b2475b1d688cd775cb6a1415dd33568e2a3aa5dcf0ba8325772c76620b430b0478b4e0a282861f7808a05381990bfc30a0bf5dc72628a3d770c92228f5dbf39b9dbb74c83a176dcbaa))) (q (q (ReplayFast.packedGroup 6 0x797945d386d47a50582b63864cd319d868a1a3878e2918dda3348f72783895a0ac89fa2358e4a33d9d165da9e0647f4f7322a9d99334c6761a2868e7be878e2918cd27c3922d334d7560ab8a2e1278a0677d979a03a9f1a62d84ce1369ab66ac8ae22a78cd22c7809e3bd4eb307683d1380c2b2256836204e4a474ca8dda49b930e4d882ba27e8f723dd8a060ef98b224a894a4dc8da223592923ac8e391e3c78e1a28a463808ebe4a24e031a2878e38091420ae8a467be8a060ef8c9277d8c8e24a8abe36892824a187526b14a47450878e3809efa1a286762918dca4514a47783839e2818a463a9901a1c78c921b68bca2df82061d491a2448934e4ba81aa2e29a75468c2ba5568e3a74c91a26b19e4e4c551a37939319451d1a27838a1a4cb93664ce82ee22c89565568e3a30487663b19359450c78e380868a19d926649588b22558c0630a9e0e496925e27d873a2338e3a3af924228682ee30487664988ec728190193afcda224a83bd387c2ea0b99381386ddf62798649381cc2a3099435290c6f207683d520ac9d21be9dfa2d6478f38086761e38a425568e4a33d8eda5568e4a33d8e463878e0e38e8e26301897227e9e0e28183be2918ea6406892a2178e0647b91f247d873a1d987ee1eb880620a8b123b14e070ab86020c580ea3689501290ce021e382ae7be8676381976e2818ea629091f9381cc2a380878e0ab9e0e25c9efa2818a463a9901a2178e06386922228487660ba82ae37c98163624e1b0ba8c2a25c9f0603a981a6058d2634a9f1a304878a1d99de65e74e070ab92065e28a4305d9e411e3c6761e3942a2819e0e510945625c8a462908ea6406885e24a914a51980ea1d987ee381882e38a8d427734e0706881ae06a93f24e386f20f5478f7838e0219d8c060ad878e507993e50e478f38082b6301897219d8a062918ea6406885e3818e1a03a832234a8b2a797878e30a9421386c972450914630a8a123af4e0724382ea50891421ce9e5e03a9d91380c68a19d9f0a22c89567838e0650193fe49494021ce8c2a0ba8a0678394022918ea6406885e44f940a03a8a121d98c1238087b1381df0a7be867627e8e1a0ac9aba2818ea63819aca08b9e4306599656b2c9560c598b634a84e62ca9f166b24e077838ea6474895622c8ea638191d638e964d381de0e3a9901a47391d24768c2a0ba8a123814e1b7c2868a2819e0e4be92fe1ce89fa2558a463a9901a217911a4c081761d98e0b38c9e423868e0a31787ad7c6daca13998b57c5cc5e2354ea32558ea223558cf27e82ea6335f0b7c28e2a35686765c2868a4c182ea7839722281871e2918ea640686de21791de5d08b8653c5f130d89cf97c3ca063a95f0b1a2930619d970a3508a067c25f0725c9f057c2c9723a99df647797227c1c0ea7735f031fd89e17bfc4323735daf27d873a76b5ac36b0861a6ac5efb1a282d104ec2ee04e9d817bbcb4e22987dd7badeea7bd9eee713854a6785ef7142853614c99e57bbc51a14799fd7badede6f899b21499bbd7b7dede66b853e6f05ee7142853a14c9c7d7b8c51a1489c997b7c51214399b571adca2686852671a42d700782d57b3c08e7b2cace7564ee727a8ee57a9d77a301970d798c9627984ebf22c878e38e8e4a2ca8c1233d8ebe0c8879a3185e974a58cc64a348fb5428cc654448db0b9813a73e478f22c88fa236878e0c88d2633d8c123b39ea51e3c78e1e98c123ae8c617a1c2ee0ba9291798c95625c935d797c9f62355de32bd8af22515dc327a88d54cdc94e25689524cd5d7b4d889665f05c3b37a88112accab27a55a4f2b19d5964fc9f674556db0ba9d795a4c2ea0c7566f5d686ca5c2564f1ce88d1543c6ca1b396d9469cc2630a9781468cc2630a932d467c02214150270b9950d406c8962914f131c686a53b8d30e3b69711375c76e22387e5207c81e37592d23b884020fc91aa53383620b98a06650966e25b80ea3c496561bb96aa58f82ae0c68d2674c9cfa0e886ce06881aa58796922258bba77088553c4c40246a994259b80ea25b83f253382e64094ee34b49e5e5a88ee25338f120fa91aa59582ea27c963e37c8d4239d8a3222096813b8d6a279792d23b896563c4c6ee5aa867e7b34ee33b896a63c48fc733196a93c4c2e60d8963e37c8d2674c870e55b961d3b8c2e67a196aa7938d5a350963e37cc2ae0c74dd720789fa37584020fc8df244592760d88ee24b78f124b0867e4b692be0ae955a3928d4e0e281764b24f1365092c62548a0628688b20bb9e4e30b8d563568b2a37e87664b3889677192da55692bd3b8c3f249d840244586ee7a192c24b68ee230192bd3b8cc2a25582ee28688b23b88d563568b2a3858dfa23387621cd8f124b18986227993e1f54f131ce92c93b8c2ee0e99e8e1af939e4ae4df337583f2100881e27e82b225699423c4867e37c94d645794c203a8ee238f88d537cca0637c4f136508a0625683f237c94be53082ea55894c537cc2e637c4dd72078dd6) (ReplayFast.packedGroup 6 0x1934dc3190839e1a2868e7a18d7227c878e0d889660c78d2a10b91460e34d731a2868e190832219d97864da97c238086be1b286c25f3939e5be464335c868a1a386421e3832219d8dc2552954240989f22598db634a8d422ca8e762349d0e1cd885e54a9562393951e45b8e8f0479d75370cd721a2868e190878e0c89efa3a382ea3f183ea44389f22598df234a8d4210b8b2a39d9d0e4499af20e68dc248b88d21fe9219449c68a4518fc5443c2ea5f0923627e8db634a842e5eb81760e686b65ab4fc71b7871d3a3c6761a38322190868a1e386de5e1977e1c783ea47f8e4e5dc4d731a2868e19092921b7868a1a383224da93621e38d724499346393c94e27e888205d8a323998e7226e8dea2ca88127b688d538ed39e4bb4d730fa871d190c6421b886421b7832235c9546331953d35cc6761a283221908e3a1c6955a3928cf635c8eda5424d735568e4a33d8eda35c4e3b1b886de7a54d7b2c880f633fccfe3a34d730ae8c064508cc60b88da254448fb2208d71190c6761a29efa0c8864223e8d7a1c74ddf0558e4d370c9f2370831608e822e28c9cfe0e64dc327c8d2a350842e39d839a08d9d0d35ec81e1ad8d7a0ab9af237783ea3704ddf0ab86b6798953e54189f20ba831e5488d2a060842e0e64dc30ab881e1ad8406370922a17987165bb4dc33708196484818265d4dc327c81720e68d4610b8d4239c8dc20c54d7b20786b64a283ea44881724e792ea06585e667f48fb35e955a2ca8e723928cf60ae89fa30186421a283227989efa1a386763b6831645080da2448ea22c488f9370c23a74348fb1c78cd22dd88fa249893a3108cbe3208c1e2ec8be62b2885e1f88a3222b83ea5424d7b5568b2a39c8e3a38982ba27e8c06190868a0c89e627be868e1c78cd22dd89d22508c2232f8ea22e08bb22c488fa3208be62178a324a393424d483da1fb9da523ed1466c4464319d868a0c88d7a377871e5568e4a37082ba301864223e4ddf5de8cc65e04d7b1a2832235e871d376cfc65a84d7b7988d7a0ab82ea37c8d2a350842e2ca8e765568dda55197c60fa9d0e48c88825ea4ddb331953e0fa922a5e989fe05d91460e64d7b35e935e331936535ede965568e4a3708c060ae86430dd86a617f914619043237be868e1a286760c8871a0fc840235e8dde37691a6281916647b928a44382ba65092823238c922af9286065875205d873a65e51ef25c82ea37c8d2a10b8b2a556916a3238c922af8c1e2fd86a6548881e0d789fe1ad9919459d27e54191660ab955a3928cf60c5994203a9501469d1a20d88d7a10091ee47c89720b982ae0c78d2634a8cf674c8b2a3b39cfa0e8955a5e091fa4698a0654381aa5dd8c8e3008c622c48f8147cd3222558c0645184f147bcd7a47b836210091f21b29e4e3558b2a55691224cf819620781761ad9a2147cd36644a89fa55682ba3928d4e0e281764d251ef0bb8362100897237c82ae04e8d2a1b2842e2ca955a48c881e1ad81720e14ddb37786761a2868e7be83221c68d7a10083f247b8dda490938e3878c060ad864a27d9389376cdda50a925630182b6387864a27d9421376ca1a30a82ee37691f2442926649c8a0622c89561b28c8e3248abe3078bf61a9835e0568d5a3858dfa3188b564968752497924a065878a05e9a3d47cc9720bb8a0632391f20ad8b4219289f651851f32818972452947e3248abe3078bf61a9835e0568d5a3509dce03a8b565104ddf19d868a1a39efa0c8871a35e84020fc8dde4ff92524df8e1e44f940e22c91f24c5c97230a931650686ca4ce9e8e0eb93ee06a8bba502533b25c8d5a350832603a994250053172868bb22ed940a4fb9e8e3568d4237e83261d8876603694022619e3d47ccee232f94193b8c97230a86ca650940203a9dce3499d323719cfa193835e17f86a5377c6761a2868e7be83221c68d7a10083f237793064bd927a44688b22558c2a47c8ee147dc2ee7a383a24b881aa32f8bbe4c051f30bb91f27a3939e4b851f32868d5a3578dfa345876247c930206a87664be898678f92fe036817621a824147ccbb232f4ee30bb8a1a30a89fa25588b24c486ca7938d563568b2a3858d9637e864e17f89563ad8b564be8c8e3009ea9377c6761a2868e7be83221c68d7a10083f23868dde5c294f24778ee23568d427c199425c851ef0c8871a1a391a32818cd13b8c3627939e8e0e8975a5b281aa32f8bbe5d04e1b0ba82e65384d7b10083f235e930e5d594163b894fa47989fa0ac8d2a0d8842e0e281765ce4d7b10083f21e38a063348e1a51e943249b948a4e58e1e2568c2e1b2831e2d09b0635e8d25386ce1a4098c8e30091425df97ca55086ca6c191471ad881d450c9fa19250270ba9025386d3624ca929244989fa0d893727938d5610b838a05d9345334cb763108a473239e7e324478f1e3947a0ad926d1e3c2ae0ae93610c8c6761a2868e1e38a46334943237683223dc91510c8c2ea51e94160ad895a386944a03a832234a8b2a)) (q (ReplayFast.packedGroup 6 0x8855a1a2930a19d970e0ba868e5d78c2a25c8322231849e24d80860229736590859e0a181a21c88e8e5c987ea21897460778aaa53d9832632982e1b087960824aab0ba8c2a25c87a21e19dce5f697d636247eb6ce853a1429ba20ca9b611c8d8c26de9b266dd87a22aa872237d8409167c08a02180820428022007825a167897a1fa459f590855a5c9859e13a849a2c08e0a29c85063e58e2a63087a66dd4f9762987a66994e2b159857e6da4e0b69b9b7e15f9ba5167c4d22f48bce1678e0a696853a69c4e0b15f85726d4459f6979b421679b8524dc022007855a09e828a24d889a08349370a2973622989350f4c6f20768a420f4914238249375c982ea30a8972217889a5d18a121d987ee469827a068882e38a8dfa26b8f9624d97613e5c6c63e551a7020808a1fa892a368514324a89d23ecc08202288e93e5cb8a1d987ee76c88393c3cf0e3e4c7ee5cd4f0f217882e1d988a65c941c30be81c13bedd527484edb2e2889a5d141c307083d51faca0a23a43d70be83d60f483021fa4e0b0be8a4207683020f4827a0dc810a01441c707181d20144dc30219a4d0f3c68e0f3972a21e97390f3c68e2d383ce5d288665ce43cf2238bb22f8438f1028b223968d750c8c68a0e383ce0c8930a1a3930e3c388fb331931120ac3ea3f147171ce876627a8e09192cb4e2f843cf0e383220f394120e383220f3871619294f51c5c6760e383220f3970e5d48e021b28f0e5d8464b0c8838e0f397520ac89fa19d970e0ba868e5d78c2a22c868a798882a37088fa1c597622858c123be91e23b6864a34a8c0237a8f925c999225d18c8a2dc973621a990d3e4c3220e383ce5d486765c382ea1a2868e5d79e6255897353bec7621bc8e8e0fa81da5c983d21d989de5d18bba2164dc33498db523ec3220f3838e5b386765c382ea1a3975e30a8dc63c397621b1864e17f88d120ad7520ac89fa0ba8829234c6de0dd86a520ac7363be478f0dd83d10f3c38e1a386760f397125d582ea505973a25989ea0ac8db634a8b2a234873655888fa5ca8e8e47943cf0e383ce3318f0e5d643cf0e386760f38c021e393fe20a8dc2538906641a9ef22d64dc30ac89ea25983625fb8d2a350842e2ca8e760e288d27a887fa5c0482b33197151e3cf0e0e38cc60ba8c2a27a88b22598a0e50682b23b68d2634a8d423048b2a39d88d27a887361e1972e3a391ea23e973d075c77a075884d0f3c3ce0ac8cc60e38f0e50646430ba8d42365832619580da76a43cf27a89660e386762358cc62ca8e720f3871a1929ea224482ea2178ea25c5906a4198b123708b750f3c38e1a386763b98cc65b694e25c586fa20a8cd10e3c6420f3878e30189ea45082b674583ce190878e4508c060ad89ea19283ce19086760e3868a0c89e621e38fb24508c060ad89ea2358b2a39c8cc62448ea22c48f923e594362dd8dc22179ea1450c3ce190838e1a28cc63c392713ecc78e1a283ce190838e19d8fb21b8910f33192713ecc9ea30182b619286de3874f672a08c1d3a3c11e7bb4e3b38e9ac2189861e6cb4e3b6af9b8a18c9b291e3c3ce190838e3c38cc651f43cf0e3868e51e86420e3868e1a2878e38e42fb0db82fa0f34e3b1a3868a49b867650c82ea27a894e0c78d2a3508e3a2ca8e7645488d228c945e1cd885e1ce8e8e5124e3b51788fb27a894e23e46430e383221a386425204ddb1b783d135cc2fa36846430e383221a2926a0e383221a38676190947630182b650b93920ba86de0dd864a1a989e635c8c8d190c32219d868a0e3864251d4d736428c91190d42e0ad82e6301864a79889e62d094863ed8fb262c438f0c8868a19d86420d88d727988dda0e38e3a0bb8f660ab831e04e8d2a1b28b2a55697c53d9c2ee4db935e27e82ba443438f1b88dda35c86420c8868e1a2867633489e6798836238e838e4d78c0613c86b64b5438f0bb83620ab831e34a842e2ca838e55686b65a84e3b4c9977a7a982e60ab9141376c68a35c86763768cc638e932e3c3c6e23d94e3b35c8cc637686420d8868a0bb8e3a1af83a63558b2a55686e24d94e3b1a28d723768cc61908e3a0c89e620d88f664d984f21ad8f0e1c74f6732f8b9e4e78b76310868e19d8cd22748eb61aa861600f850538ecc023018f663da93661b89ef22dd4ddb19089f21a2832235c9e620d882e60ab831e3498d2a3509d3210b8b2a39d83a60e3955a74386b621786be0c88dda1a386762dd8cbe3348c422748eb61aa84261858b6a0138ba62ac8dc37548be535cc6420d8868e1a286761e38d7227c8dc24ca977e0b989660c78d2a350842e2ca8e760e288d274387fa5dc4dc31a2868e1908d721e383623708e3a259813a459c6be1c74e3b370868a1a386420e79e8635c89f21e39362253910e3729371370c68a1a386420e79e8635c89f21e383621c68dc24d8894e44393724d1912655b8e39449c94e27c8d5674c842e2ca8e6e0e288d21fe8a31443c36230b86ca7938d56356842e2ca8d9623597f2) (ReplayFast.packedGroup 6 0xbe909242280b663184ce04581026dc9b4a014855e0579b5d02dc78202a80ba60a982601591e21a2930a19d970e0ba868e5d78c2a25c849e03880b61959b4a37384ca1348d026cc9b922b78a9e0e340b701580ba02a845a0369412478973605d999a053818e6dc808608e857613a9b8e2f39b95006c78260a9826478855a0ba908e42188c653d81a67a39a6235682063508d9637e881a0c78326195864e02d828e03884661da8cee347801a0af813e05b81fa666801e06340bb015868a101805647881f219d868a1a3832201580aa02e975e4c2970e4789412033972625e812a1db888e1d3412b008801e478855a5d1820206b9a99033c2ea30a80ea7c18d2634c8dc63458656033991601d80720739af5033c5725cd817621f824102ed412478930a5c382ea5d78c2a04a885e02e888e5c980ea7c18d2634c8dc634586565cd8176093857209040bb2179412478855a30a930a5d181ae07a820a08080ca03380ba0a7972625e8b4e1f89736063873627f81766768e3268085763848e260f0429f28482ea30a89721d980ea7c197ea362420b50491e2053820a05d9735082da0207cc5e659041eb47881ae504930a0ba90924229cea6a69aa20b29a560e0995e07a83da0c080520559a9215a855e0f086561ae8e3507ac372063412b4789092422812a07a974606b82aa6aa41eb73a81ea0f68e7e277877a21341eb24f830221387f2014412b478855a4c2970e0ba975e30a8972424908a0ee83b60a981ea07c820a01483c60a782a20c78d263718656192972604a80ea645857664e43c75c382ea5d78c2a25c88b617f864e373846a0c99f06036972632f861225e876e7518c522bc87e50a9d41247897460a9803e05382ca0aa9cc66c5838269042a75d19412478820200d80ba0b282a60aa9cc60e0818e69043c33e4843d0aac86a5cd42a76c59af608e98b9082ca2a22d8846052ca0a27840ab015855a19d970e1b086c653d97620dd86a61aa8cbe2d6894231083da185815e00d8bb2080405719d970e424908a015814a02a86c253d83ea07040ab05280aa015868a4c286765c382ea1a3975e30a89724239092422849e08281c26dc982660a94f60a986566d28dce13284d213384323409b326e498c60eb80b20178a9e1028ade1e681ba33b8d750a9c57615c9b9669883ae2108d5e5d18a363c3420b0ba83ea09c826650494f60d8813a76081ce3568d9619585721fa414b02a868a4c286761a3975e0c886de0529762282909242281df3248efa323414b53d8a1a1af970e0ba8c2a25c814a26f89ae7608d5a2828c8e3858d4237e8c020c98c62229879a5c9414b325814a3ba84327939411052d76230a8eda20e40ab02a814a06cc6de53d414b02a86be07781b21a3975e19d970e30a868a4c28972052828613684e61908d5a7c49411052c6be5c382ea30a8972423908606883ae3568d5e3598d423658eee0c78326195864e01680da1188576157828e0a2816a1b8976220e89be26d8c7e0528cea13e40ab077805619d970e424908a07094f61b081b21a2930a19d970e0ba868e5d78c2a25c80aa0c78d2674c8dc60eb857219540ab1a2930a19d970e1a3975e25c8c2a06c81de0c8941260a98266e382120ba9092422849e0d882a60aa9d823568d423658dfa0c98656193876202a87960368576157972603d9b966d7897a1f98cfa2da8b3a34e8bea13e41df06c855a1a2930a19d970e0ba868e5d78c2a25c83221c683ea50494f628686c20d8813a7608d5a3508d960c986561578572077838208282566049a926aa8dfa055832a1e59ed65c941df03698760779cc5082c0da6039a42077cdfa1d887965c98b4e06dc97a1f941b31a2930a1a3975e25c86765c381b206d83ea50494f61b0836204e871a073da020e09c8906dc28a06d9b7906cc05619d970e424908a06c86be1b094f60fa8d723688e2e0f541b3015868a4c286765c3868e5d78c2a25c832212781b21c698226079b7a06d8286630814e077972625e81ce1d88b4e1f941cf06882ea424908a37e89163568cf61ae83ae0c7864e53d82a217f81ce0f183c20a78051077c7821e887aa6dd9d866df41b760798220ba8c2a25c80da139811e7739b7e5c98d261e48c1106cc2120ba908e421986a72a9b7261b83ea09a825650494f66459a9a0d881b606c813a76082aa0a98d5a3358dfa33e879603d40571a2930a19d970e0ba868e5d78c2a25c908e4218056077871a0fa941253d8a1a1b0836204e9d820a98d5a3508d960c986561188466082986a7228dfa0e09a02095808a09c9a9a7299caa06e81b21e89e81082c68a4c286765c382ea1a3975e30a81de0fa94f61b094120d89d823568d96195897204e871a15685761578572082872209987eb65783826a84723077871a50486765c383ea53d86c21a2930a1a3975e25c836204e82ea30a9d823568d96195855e156857615c820a1c88022156859d1c8d9ea0e09c6d167d29a141420b00882566ab9dd66a441df0428056)))) (q (q (ReplayFast.packedGroup 6 0x1b090aa42996d63238c023038c1a324871e3188b7a2c48a962eb847a2f885de0998405070c1de0c88a0a32380ba006820a27b81b20bb80de30a896228383222318c1a0a39d7e0618e6e39d9d323718d4204a80ce0a786be1b0939e2dd8cbe411904a070429f0169cfa0eb89b20d8836a0d980a237e82be1c99d410a3c3223068c0e30080ba006820a2898a0a06c82ee22d885e219887a0a78d5a0a99cfa0eb835e06889e21cc828e41f906e2ec87c90a9c6be1b0939e0a98cbd0a7c0de06c8c2a02e801a2588e163188b120a78be21b08bb60a9cbb25b1429f02e801a03781b230a89621908be21068bb24208a5d0a3dd623be8bdd082c322282868a3d38f5262c41df0c88a0a41d907a07741f32dd8cbe070cb9e2e941b319d906641a80de02e801a0c88cc65c5814f28298b104ac40e1058651038dc3a39c40df04a871a03780ba006868e1a2930e03886be73e9d3239b81b2217973a21e830a5ca412b1a3868a4c386760e79026038812a73e8d5a74c8d9639b868e19d97121a2930e02e801a0c89416743885e05383ce5d98c2e1938a0a32485fe2de86a21a9837e141414f1a3909a42883222828c8e3038c1a3248b7a2a58b362eb8be104ac68e19d97121b286c25d9939e5b440e31a3836250540df02e801a1a3868a4c3896619d839e409909642797120c888c6479813a04a81c205389a60da836628c818639d80e20378d42339831e34882bd070dd3239b81b375f89ee5ce414f7a3815a76083a25b497661af81aa053413b220973904ac39e02e868a101836200689f21a3930e25986765c48a3239b9d324599d8102ec3221a3868a19d8a0225d80ba1c683f21009d66217812a4c3971250594fa40991e60d881b2222813a5ce974a1cd81aa23a83a20a8813d06cd1e653e930e5ca98ea25b83263499d323899e8e0568b865b49766053c1b25d2413b0d8885e222973a5d2817627f87ee20281aa76e8e1104ac32202e9d6610083f228089761a2812a0a888ea1cd813a458937e49e89722178b5622594e653a81c253b413b0c88a0225d812a0a888ea1ca80ba10083f21c6868a19d813a0d8816e4ff925244f8e1e0538ee2506416f10984221a8413b19d868a0c880ba1008a0225d812a0a888ea1cd81f2759885e1c6816e3558dea04e913e22591d647689fe1fb880a060919504ecd5a3508d5637a82ee30a885e2d5820a25a813a37488964c0413b3578a363568a1a04e420b2179402225971a5c7817627f8e3105bc15a05b41f3759885e28092f64ff91ce25c8b5622596fe5c09706070c0ea05d89fe1d1412b0c880ba10083f21c6868a19d8129053ca0262c413b06a876637e89aa20b412b7598a0204e812a05381c24c4911a49483624bf813e47d41eb7828d55070c2ee25c831e3499d3205b89b20d8941a44f931632f416f0bb956e0e8816e06a91ea4e791b906ccbbe32f416f225974e4e796c5053cc2a458937e49e8b5622582ea25c94e653a94ee0c7817627f8a12053412b7598a16309812a458937e49e994222582ea25c94e653a94ee0c7817627f814f1d98d2634a8c1210b89b20e2412b04a911a494836279392fe04fcd5605d89fe782413b21792f653891ce25c8e1a2d588960c796fe5c18d421d981aa774412b1b282ee25c813a0d88ee244f40cf25c831d02edda20c840ab30d80ce33740570659999006c0aa084805600696ce1a29092422832222d8a0a1c78c922de80ba2eb847a17485de13f81161018a2a07d9f01045c37610141030e78405033c0920b240b727486a902ac322422909200696ce01591e202a94f619d970e02d8d2674c8a0a5049e4e62c976102ac3ea02a40b7478801a5b39092422832202d8ba22eb80bb282901632340b70c8801a5b38a0a02e89222498c8e30680b62cd847a2c340bb0c8868a4c286765c382ea1a3975e25c831e0a88a0a23a832200696ce1a2930a19d970e0ba868e5d789720c782a20c980da3378aca02d8b3611e84ea2f888a640740b742290920c88c0e2a58b7a32440ab0f481c1015c01a1b696cd006c68a4c286765c382ea1a3975e30a89720c88056478801a02e972625e80ce2d380b6349832603680aa375974502ac1ae1af82aa5cd87ee0408dce19585760f08e3635980a9040c1ae10c8cf27a3843e53d8b8a1be9761033c32202e972625e80561a2930a19d970e0ba868e5d78c2a25c80ce3ae8d0e349831e0c982a203697360408b123188c022828cdd040d1e2375974606b955650440cf0068056478868a4c286765c382ea02d40bb0068056478868a4c286765c382ea1a3975e25c80ea7738d2602ddd3202ade8e06c401b01591e21a2930a19d970e0ba868e5d78c2a25c80aa02e982660a801a5c980ea77398c634984ce1398c126dc9b4a6e4876615d85721e497466e59a622109b8d006c0ba02a8056478868a4c286765c3868e5d78c2a25c9092422832200680b60f59a6204598c60889b7102dc0ba0c8868a4c286765c3868e5d7897230a805602a801a) (ReplayFast.packedGroup 6 0x3214fdb7239ca22329af13eac9225594ab71f987da2ad8e951ebcfaa3eb80511d6c75a1eb4fd73f58fda014506f1c2878d330c70a330506b27d964d419c9fe6464df30ba8df1411c97255c502b25c9e552f3c41e2f3433b01d8339119c9ea11950271429ee1405de6275e4fff7bd9edd3f3c2ee7a34f9727c9e310a3c1560a34a430fa8a41238c5ae2384f9325389ea7874da30bd8da138ac97638a441726384153e3ca06771474b25e8749368c3e23684cdb22d8cd93d4c3760f24f4f1fb89353c6c9762808c353c3c1823c94efb3dd8cc63de4e332298eb91d0c39638c87426ee84ba63f4eef2f4826e0e5874d3bac51a6224123265872a1cb8b4e048457b27e85793b8c85e1be8edb3b6886621e90bd3b6d0ce21b90b9038c9ee21987ee03889b53aec72a1cb811a26587d93acc89a39fc7321cb9e9d396c02e00e8132229812538cc3966479bf21299c411bec72a1cb9029118c6fa01243a711883a515ec2ba0d8857938bc72a21047f31b6871d072c1ca1fc884d38aca0223a4e0b05c817653145bb0578b6a16e4cfb3828cfa617853260e4cfb1438cf9382d866610851a6164df70558d8b1b6832935dc01e00c819134ec08a348cac23a54ba32eb8ba22a545830558329103c40e1604bbf03081252e9cba62ef4d1f29c850533ec50a6124cf3021845133bcafa1234b3b2ce845633accd6600980a14c97fd335ccd6610853e6124ce712f85361154cd714d854a61943c725a83c5334caba1388c9701e844d2eac4d62ea4ba72e997f612e984d2e9c4be2e94c7f2c08495310ccc650d4c1b33194612fad1524558cc64534bcf29e84860144bbf61097e613098712edcafa1254bab2be80c21254ba713197dd2e7cb0212340cb03284892e3cb8e61497e612998412e3cb8e12884ae5f74b8f5f884ba60d4b8703084912ddc0c21224b5b2be84912cecb3a2d6983612f98552d6c4b2128984d2ced84261c84aa6144af333193b92b7cade52c86c256f4adf1b386c65264acb5628aab5648cc65634a5f0298a5116fc5be0834a532ba8471289c36227c838926dc94e7a849af3968d8525fc15e16a850516ec5ba14148fb1bc88f924dc76621b882d23ec3ea3ac484707d8305210c97e2828c1630d47772ea8776212480b21a9e6d1fac8d674295511f3c95276b47cb2ab8abe31e479767f9be21549c991d5c07e2ad87ce1d5428f0218199012c04a05b828e2a1804632f8bb614180b5012c16e0a38b761ca8a862498b8e0128cd11e4ca0a3a5476b00a804206647172b08aca32243c721e87150e5c39612f84b213198d10e5c39613084aa63b428f07c8cbe2dd8c420a3876a0f19ef10e5c396636477b15284aa674464b6ff854a68643c70c8871e2dd893a2498cbe2e386ee2af8aca46883c61a5834a192476b2ac8a5d1d3c74e71e9c161429c951d3c74e14385326f4474f6fc851a71747232da9ebd1aec6ba7059a2e14d9c951aec6ba683853267046bb152853e6fc464b1f88bb222b8be5190cc922828321184c4aa12c9be113ec04600b81990cec33a04944672539e19118c94e294424f05d824d012c8ea2dd871e0cf8049105c3fe0ef43d30ac8e4d0f3c18205c91d50f1c71e0fd83c30c886950e6c01a1a540ab78b83a1012c926282804a2828c1a74b8c35012c0aa011804902aca0a2e98c1a02a8c850e5c4b66eb42db00f82d90c0cb8e1a540bb0548fb2066404b24983020128ba600e80b902ac92602a8c362b080490e3c9563ff404b012804e2e943873018ea10dccac61a0430b02082d90c0c02a00b8ba50a7c9fe0608395077c386269839904ecaf231440df1f584e61f640bb0b280521ca88e9006c32202e801a1a3868a04e930e037927a3d48f4e07782aa07c88f9077c6fa23e413b03780ba00683221a3813a53e8fd23f38cc605394fd04ec0ba00683221a3868a077813a013802e1ca90a233190aa1be8b762828926082c2ca23a41df20a80ba006868e4268cc642986fa32f8bb241f8f8e27c832228286760a782ea3c6887606180da3248bc6077413b19d868e0c880ba006829e0ba89661a2820a20a91e604e941627c9d0e0618e7239d98ea37a8d420c782a25ce817625e973a28288ea1cd88162dc8c910bec43e0afc9a228c420b1b783222828c9202e801a331820a506964a5cf818202e801a27b8b7a2dc83220aa8a0a19d868e0a782ea1c78c8e0fa8c0e47a8a962208b360619d7e03680ea39c972e37a897a37588121fb974d0aaca0a0a9cb7e3068c85082c20a2df82a5082c20a0a9ccbe2e78ba62d6420b08283210a7d71241a906633197161be828f2dd81f2754820b3068c89077c41e10684e9070c08e23d41b3023809623a411f06e83ad037c1c204780ba00680de04accc65cf411f02e801a037868a23e80ba00689ee0c880de258812a28c8cc6220886621e91ea5d3972e25e8b4e0478dd504ac0ba006832228281b20bb80de30a89620e78a0e231868a39b8e7674c8dc63858d4204a80ce0c9829e1af86ca)) (ReplayFast.packedGroup 3 0x11ef2228a3d367c61e3674e4728d8e45469c08642a51a329e8a8a314907d459d2ae03b91212b4c0962b44e5337e8e51453c7161d451430239a4d268c48a12380d2019481725d84ee7678e29203c80e2688815433c2e679a491f24789e142fc95625a979542acace11350a72208866488509f06985e609141cb1db81c93d9ca663d9509b2c487dd425c7ee06a83a277b882d423c9f663d508b536969e06a91b5421dbf64099c6141fc72e22e89450bcd07e219943d0b0c9820b082f141fc86221e946941dda1a2329971321c3721a08ace)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,39131786),(2,26757124263),(3,14315832778760),(4,8636282449259699),(5,13353362459780),(6,86580),(18,130750),(21,13078213196812),(25,8142874722520726),(26,5316783586016496644),(39,203625),(42,896327513964255128590),(45,58031274),(46,7826077935576205),(50,12530342776463),(51,19257700396052),(53,4458087161577702562),(55,7614145052117161),(56,3806589404092940),(64,15414811762719),(69,15414812553360),(71,10068167589903894),(72,27028968089),(74,17471012902964),(77,13766483845257),(78,8953906156130998),(79,10103210088343569),(80,185137),(82,15284367365274),(83,34281456802),(84,15285306858123),(86,19670830431770),(91,97443),(97,3419217028459528),(101,73869),(103,147229),(108,15147331832453),(109,8177439543233672),(112,8600133714397829),(113,3500961728144154244),(114,14321486996107),(115,6694659757718037),(117,14321487258247),(119,19524392069132),(121,917894696594268122326148),(122,10104240880494604),(124,17554119163042),(129,14179607584911),(130,3970782160052364420),(147,4902736442195976712),(163,44911245),(165,1659510221278818836),(167,5118802502559740948),(169,60143829),(170,117461),(175,24202298040395),(176,14658763564680),(180,55652501),(181,28494080647),(182,28493289092),(183,19246962976785),(188,4042487003710003740),(190,3252647643033599254030),(191,6838365632402564),(192,17549015732376),(193,48053902),(194,28493292685),(197,37587527688),(200,108713),(202,31855302282),(206,5922058382938758),(209,32931145362),(220,62214309),(225,2183901134749723156),(227,4263158245243418),(229,11429480550953),(230,33333784628),(232,19657937923086),(233,1750392832935080982),(234,19662099985422),(235,19662099983374),(236,10066995192540174),(239,59093152),(240,33341664408),(241,2183160955518882316),(242,11016497343630),(243,9902595783181),(244,3418735590519313),(245,3501489495608204420),(246,13078081645710),(249,30247042713),(251,59063953),(258,10280715587439108),(259,20217631100425),(260,20492643227146),(261,115353),(267,213789),(268,219935),(269,25168269068846),(270,22989052548),(271,11759150178276366),(272,8777776389260450),(273,44124813),(274,61165733),(275,30645766788),(276,31853726340),(277,44062760),(280,130719),(281,7984500744212),(282,219929),(283,10351222040580135),(284,10351220965264902),(285,10351222040579590),(290,12530342776454),(291,15829952975015),(292,15828877659782),(293,15829951401606),(294,15829952974470),(315,16797808044692),(316,2092772301066222106),(317,65389216),(318,99981),(320,4151347050203399322),(321,31452649098),(344,6696735323741704),(350,1071499418283345197590),(352,31855302285),(359,27962988170),(366,62740111),(367,3717697805418828934),(369,199463),(379,31998186126),(380,130809),(381,7047325694566921),(384,4087232486191633),(385,11980184309381),(388,11284102795815),(389,32528492178),(400,121001),(402,4401293109648187437),(416,59855013),(430,15964967063597),(443,130743),(446,33474843331),(448,34290130110),(451,130735),(452,34267545241),(453,117445),(456,32123737741),(464,15965241806889),(465,435270817099997948942344),(466,60140233),(467,15965778661421),(468,30657319109),(469,61180553),(470,548755403131451269745732),(471,11016496292491),(474,83597),(477,31058927306),(478,1533605472466631938597),(479,15833181032070),(483,25543392910),(484,30659676804),(485,8314800613384237),(491,3824198903642761244),(494,4385324640052536982),(495,7367231530934409),(498,17144229513944),(499,2093475991198667276),(503,15970888681608),(506,548644650503305244977169),(508,89760),(509,31461054090),(511,211839),(512,1173371688894230452264),(514,4902701255539038216),(515,11688643994617868),(517,15490523146372),(519,28496441388),(522,81553),(523,11757088458443790),(524,11759150178274318),(525,11759150042745870),(526,13449173917031486),(528,65383108),(529,27831131807),(530,16383207118022),(531,14321487285390),(532,16383207117966),(533,16383207115918),(534,16383071587470),(563,11970670340647492),(564,91295),(565,11970670340647444),(566,3100489518952980),(568,32125834919),(569,308843015668114285426134035590),(570,15147331848340),(571,65383060),(572,16796599290004),(573,16797136160916),(574,23529862289),(581,7786378383466204182),(583,15147465282714),(589,11758256689549838),(607,31451860623),(615,4476101559684493364),(616,4006810749039628455),(619,185127),(621,47270111824),(624,7786519121491432474),(649,9999031630833676),(652,24202299093072),(653,217935),(655,30256771280),(656,23529860241),(657,33349548244),(658,33479303328),(659,48054431),(660,10351839440555526),(661,196431),(663,10351839440555529),(680,7746407183430161),(681,33482186953),(682,4584394925449436200),(684,119525),(685,3898583485611839620),(690,4584398362247191592),(692,55675557),(695,4582072343223623208),(700,7892861297381404),(705,125153),(713,24755145314344),(714,213845),(718,8178121360099468),(720,1173461020980951662105),(725,59095241),(726,16035036089990),(733,12530342776457),(737,15828877659785),(739,15346766516265),(743,16448428265639),(744,8531072653024930),(745,15972892217385),(746,31320526473),(749,16036109831814),(751,5922471102452356),(755,8139638313653380),(758,4439367835572841607),(762,8953903043328016),(763,146201),(767,33081648818),(772,7444104811786046486),(774,17471012902940),(781,16797136956100),(782,33484295896),(784,8949353721130012),(799,16448426692230),(801,57757861),(805,30645766793),(811,24472538767),(813,66972910),(814,5588619561847771670),(815,66968766),(816,23530126998),(820,61164169),(821,29973568013),(822,8670639898856598),(823,16797136956052),(824,203559),(825,11558977817101),(826,29973616685),(827,16036111405223),(828,31853726349),(829,221977),(830,29975201837),(831,185097),(832,7732335187937758230),(833,44124804),(834,207631),(837,217873),(838,221969),(839,31049995914),(840,31865277060),(843,416278973473437990789640),(845,8378010180539919),(846,31865277069),(847,5136923763748385806),(848,215833),(850,5137909820337460236),(851,221981),(852,112757),(856,30255718603),(857,221983),(858,39922317),(859,201509),(860,42024595),(861,37821063),(862,496791068624948602080260),(864,64311461),(866,31859758730),(867,4494186326662677666),(868,8777913827689634),(869,215863),(871,2649235659231792999445),(872,81561),(873,24202299085329),(875,64083676),(876,16383070511758),(877,19252869607958),(878,7887907310047788),(879,10106032023686166),(880,62212749),(881,211767),(882,130720),(884,9857681303284753),(885,15971963998856),(886,21516596366),(887,22989052553),(890,213837),(891,10915890115400214),(892,9857678894709273),(893,31859758733),(894,7588219999861902358),(895,7516303143849202714),(896,2994939625224729),(897,17479206497820),(898,10861711467021),(899,217929),(901,215929),(902,12528164811287),(903,12528158519831),(905,211791),(906,30254925972),(907,65383107),(908,27028959889),(910,12254120585269),(911,45774809096),(912,30256742553),(913,174927),(915,3418735590516753),(916,295536007888346133676176406),(917,199535),(918,14388587212937),(919,208751),(920,208769),(921,1750498381620848652),(922,1588262417285523468),(927,34280152771),(930,6128983214411520585),(931,27029230225),(932,130798),(933,30657317508),(934,3500503712831706249),(935,4367909821395862690),(936,2183901960995908116),(937,59095185),(938,11759150178277961),(939,15147331818117),(940,34279884433),(941,58031282),(942,14320680120977),(943,59064479),(944,2236333623835939931298),(945,59088544),(948,28942315827734),(949,3418735993172502),(950,14183106921041),(951,93856),(952,17138849727057),(953,4088064368194068),(954,1570500051329181030408),(955,1121131609495450435213865),(958,8953899153146392),(963,6870854209380365),(964,46744218),(966,32808217284),(979,11758256690336270),(980,21516594318),(985,33350342356),(988,59064465),(992,31197601455),(995,65389264),(996,6677218756628),(997,9999035523676692),(1002,13696690890888),(1004,15147331820165),(1009,82079),(1011,19661164658193),(1013,1681505132091699915806),(1014,8598475693652016),(1022,7982875949593),(1023,11704359477805),(1029,8741145934869076),(1030,30256766624),(1031,52529829),(1033,31687202341),(1034,13237654558633497),(1041,9859944751049745),(1049,9997661133616145),(1050,11968745252885012),(1051,23530126990),(1053,4400730155536113676),(1055,16934844335766),(1057,8315216164053037),(1058,4582916079096453135),(1059,4263160526942742),(1061,739295614441812929553),(1062,14320680374377),(1063,4902734380209545740),(1065,3826310373306311245),(1066,32927468164),(1071,7895894752280665),(1075,10068163423646225),(1091,8947292136814616),(1097,5173551107811849236),(1104,62212757),(1105,7470171135699485),(1107,55677125),(1113,1958386648694261035017),(1116,3428587610832396329),(1127,31452649093),(1128,4584398230452530326),(1129,32927468173),(1147,15491466895049),(1229,15420046226005),(1315,11548799724179985),(1347,3825468013987003935),(1364,9997656972077073),(1365,4902701257823887886),(1366,23380884744733),(1367,1750181518664540686),(1368,1588263041667183126),(1370,14320670945937),(1371,19661164658202),(1372,9857677008317457),(1373,32004739729),(1435,4583128826526853151),(1444,19253279076884),(1531,19253272785428),(1580,34283291810),(1583,4902736167321215500),(1587,7982882241049),(1592,7982875423254),(1598,4263157299952153),(1608,27835850399),(1613,171849),(1616,115401),(1617,16661983364258),(1618,3607949280643653641),(1619,8945502205022764),(1681,1921997137093655018001),(1683,62212740),(1715,2300843185038520583330),(1734,1921997418912634147348),(1767,3419217028458504),(1818,8596687921635373),(1848,32528492181),(1849,15828877659791),(1850,25543124622),(1851,147225),(1852,19734307548168),(1853,10878244114462),(1854,19662099985433),(1855,181021),(1856,30654171797),(1857,12006060317747208),(1858,174877),(1859,24202295917081),(1860,181077),(1862,16995225774216),(1863,33479309472),(1865,4185190698962670092),(1866,101029),(1868,211743),(1869,147217),(1870,10351220562611727),(1871,64317079),(1874,32931145381),(1875,8742729321386152),(1876,17556680574114),(1877,20278834384912),(1878,59853444),(1879,59853453),(1881,59091664),(1882,7367300252774537),(1883,33484826825),(1884,3419217036325384),(1887,24202299088921),(1888,19662106279450),(1890,30256767177),(1891,125037),(1893,11757088457373198),(1894,59089056),(1895,32935873156),(1896,59091616),(1901,31199174863),(1903,24262142864398),(1904,11970671011736084),(1906,6019629290724015633),(1910,20440225412),(1911,25543126158),(1912,8213862748890262),(1914,32122949258),(1915,171807),(1916,7047339814490756),(1917,30256763552),(1919,5064866169173584910),(1920,30654171789),(1923,59085472),(1924,3085762254072306215953),(1925,3085761198471752987662),(1928,181071),(1929,984062534368080607590929),(1930,33081648823),(1931,19735533105232),(1933,16383207118025),(1934,31862131332),(1937,1163827537165161588665478),(1938,19662099986966),(1939,19670830431773),(1940,813190677336820036620),(1942,1750639122602799633),(1944,15421656855129),(1945,8388132652801695),(1946,10068163423644689),(1948,1750639120719555601),(1949,4422058708693517474),(1950,17471012890668),(1952,246989877151181639122422788),(1953,8736602387934743),(1954,10071464107322385),(1956,3753896878814827068),(1958,13244458461614168),(1963,10068165572441110),(1964,15285306885786),(1965,159513),(1966,17488058538012),(1968,8953896320130092),(1969,17488058554412),(1970,64309892),(1971,64309909),(1972,8953893367339032),(1977,16240626391589),(1978,22860077101),(1983,159519),(1988,19662099986969)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25333,get4 s25333 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25333 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a959111cc47226b8b1d230c36206a9351200c87a26d474723089e11cfd2764de873e1ac94d11cfd2764de9da252e97e646484020ab94da52f915e19f94d6759885e25c99424a694c253294c638280ea1fb89fe1d183161cf8d2634a8d323898dea3838d163aa8812523880209351934de927620782ea28294ba1ac82ae53484027599502457885e5358c920338b7234a8dea4a694ca5318e0a1fb89fe20446b352e86b225986da1b586e252d94be53682ea37c8cc634994d6371868e37b84551acc3121ac94d6406d502207871d1acccc601294d9109c42610886b1403d00e6c9501314b9bbd403db561479991390c41e10885d5292d62239092ba0ff8a49390d62234bc312292881e2808e424038a4a4f183f252d83620b98402464896e03a8d2e585500f4f182ae5824e432d59611292d61639092ba7689e0e587961225689f61ce901a589900e292919222580ea4049619406ce4240692b9390ca0639051ab3aa895e27b97e1409d1aa7b9902671351ab6f89c1a1459bc1460c95a0d882ba236411b03e811a0cd9e451c4c3de1c4516b1348bb50ccc3520cc89452e4c5762e44ddb0fc8dd9448d12248c914b1b88049448d0a648b8cc648a99421058a063248a462df8a760c891aa48191de429922e460813645983722d48b1610a98e5429d1de429869244850a719f91fa0ba85f248c8c2e5fc922a25992124528df23498d4274c8dc639d9e4e743916a21e90a61b7837648186a664885fe46f86c619357f345291de5fc86b646a57f345291de13d83fe44882ae0b483f245a85f248c867e47e86ca1c69b055fac6f21c757e71c680495f8de2228c4ca31728be1286c76625b82e62868d2633d9d323899cfa3aa89b232889153abceae23a48172808eae2054e3f0ad8e3d5b6c6da141516745996da03c80e6481516745993315f7d72e5d8887a5cf57db24a866a5f5c00a12580d2251578b0d88dbd55accc65b3412f00c802204b462f5e295a918adb6e1289b45188c62255a862a18d861a6c0462318897d6708862e70057d7187863a70146236b69ade1889ae118ad56a6bf862a6c4556b18f86321899cc1366c0320088125342c3561f4813506fc1be3428d99102ca9e1024dd30fd9569228c8a276243cb25b8dd10dbc9ee2209d7d098c2620db83c95ebc3fe3904e3f38f9069538ce2674c8362538579f011802e064579b27a89ee27c945502ac36225889f202a578b56b8cc6569578779e96415bbc01a5694e4b55682ba3928d4e07747971e596ed23fd62258988fe52d57772d986a95dcc032124576f02b857211c47975db879614c853668c47975db9a1215287955dbc54e154853a67f56ef5db96ee66c85561e556ef15096ed5dbdbf6671853e706576b6cf9ab22329b355d2c066791574730b86550a5c2ae0a542930a482c9295c88278b8fcd244cc2a32e48370eb83aa243891226e89be20d8a5620e5743009801e1858a76125562b0ae86b665d55032828c16323501b25c96163dc919228183be6508976584901a587873a58689f603a90131d181764f1500f22a8a492dbcb6e14148ff23f9609255c2b223648ff25588fe4ae49574f1836225882ae2368cc65d048ff23f94b64f189565878a0a404900e62c950123fc8fe1189629255c4165888cc658a86ee255960d5d0c6be0129629255c2ee5d089561059622331962a01286be15e96095d0cc06582550358a88ff331841658848333899d3254042fb35782fa28d88fe20c57372539dc1233c94e23357233119e2942fc96242f506b2549069239cc3a23947eb27e87e91dec5321de556325695612d0c95a2d04e372549e511d1c8621d1443f06a8e3610f571f21d8b3d5c6c2b611957071d996ff30b815a26c8c115bec3461a956ef15199b55b6d18203a95c9593d96208b9a9d230c8c222f861556fc0f275c550b00e80461cb81fa2134b3f3899d3206a83ae0ea890e76548930b983ad1bfc6fe5428501072c8920724b332cf8b3110ec08610e4b332cc8a95563c8ba7ac556729b8a8a307551322f8c1d233c9ea233550b12085dd540c1aa784890e20c42bf3579d3228d8e6e0af882d53bc87627b8a3239b9d3238994e31fb81aa78542fb3579d3228d8e6e0be536f09c8be53b9c2b63b9508f1db936d337c2e642340170058cdd0a7c6b60a7546b1b08362760542f37e8e75397c73a4354d873978d85337c8c227848eb23a9d9e337540f0238d05502c542204539f3039e29297c4ae297537350682b651f536f0788bba36c47b31d988621ec4cbb0bb86c232e4dbf0bb86c255b845e36f4e3738d8d660e84bef2fb97ed4d4c2e673c83a14d0cafa2d4533b27f81820e4424b74d82494c9c1824b047071ce87063aa531724e8cb53aac8623aa4e472298be534fc1aa1fb8d3e0e4470739187054bbcd1a392470725589f6233470331387061c04ac32b087514a6c896759528f1d08455488c98647b51ff2ee885147dcb6e1fd51f321f87ee77244ef25d84ed3ecc9763ec8815) (ReplayFast.packedGroup 6 0x65968a45c817612b989502ac9f228b96b659291b65368c2a258836236f82ee23f968e220817653b80aa28c8e665a781a239b8e722ee85de371842e116865218783910e5c0ce03d83121a543172209e590aad4ce7688469040c3723608c89033c67a1bb810203382aa0c5846a1ba83960fb881d11ad4da33194d10e5c6ee0e58a4e536439719e83163318a4e5344317281839677d42ab033867a1bb810203d84560aa9eba4fa93e24f2924a4f48c260e58b1676893de33f93d630189f63a842ab033867a1bb810203d84560aa92de592967a25c82ae2c580f20c5839676896aa5569d060e143170ab96b20c58d4239d994e74342ab033867a04080f61158cc630982aa59092d659c94d20ab8b161ba83865a883ef22d8a0a1fd438727e83850aaca060aa839676882d206f84563a981364b398b506fc2ae06f439720783f21cf42ab11592764af83ee477911604d89764b2819617d82d24b481760ae987d033c67a1bb810203d8456033924a7b492d628199423a992ca0658c924b1911604d81762c585f621f989a2f4989d033c6ee04080f611589720b982aa0339eba4fa93e24f48c262818b163238c023a98c6244d8eca11a83c9033c2aa19e810203d84561d28cc630987b628180ce0b4881e0b98ea604d83960ab98fa45998b50e5d63258f956258d40cf25c84567688402033963246580f24a688c258e40cf30982e625c839e19e82ae48a80ce1b38cf634b8ece19e9da2100813625d88b62818a1e1158c8e3218c0231883964a6866a19b847d1edc2e625c964259c82ae63e8b1603396a233d8a0a3b39e991d2c2e604089721bb80f6115964a59e82ae63e8b1603c80ce5aa8d3233d8a0a3838ece3238c02318890a1ed885e759994e5ac42ab0b9839e1bb81020b883620aa964a0ab98fa03396aa3498d42282874a74c8e763238c920e88c0e29088a247b9089290d03e41096b27438b7a2cc885e5a38a962199db65a742ab0d882e604089721bb8cc6650964240b90320ab98fa03388da5a882aa5a18d2a1b38a0a10b8a4a3238c925548c0e2de91ae2cc8ba255d42e37ae99424f8410319e92da03d948e5ab9646115810246c80e64f982ae0c58d4239d836e5a24103040962619e92da03d948e5ab89661bb96465ad9eba0ab882a53586ce36e410319e92da03d948e5ab89661bb96460409eba0ab94b65fb831e53582e229054b727c89663508e7628c968a219887a5a6908e59d41031bb80f652386e65ab867a4b6964611591b2039810253588467ae969a27c82ae21d9b9d040c1021c7548f19e948e5a68ec64a6881d523ca063a992da591845646c80e652394d60b993e60d882ae79a9cee0c5548f11592da46c80e659191de0fc93e626189760ab81360b498b54b3c5f6652519b0fc8a4d03dc6761a280f50a9c9fe34f40f71a380f506fc2b258f40f70a981be0f0839a0129da20fc84021cf80f65ad965e4b693e646c86ca7a182ae7928362355842e554968903ddda20fc873e759885e10080f64b093ce598919a25c922a0ab97ee32a8d2620c929a59440f776883f21cf84020bb80f64b7924a44586ca7928d5e650929a4b28a364b191f24b340f725c9da20fc873e0bb8402650929a52386ca48a91364f493da03d93d5523d67a4fa91b65a780ea23053ab0d893e10a9c1be006868e1a286760c8804a22d8a0a1fd82a65ab96b259694d21b293a90a9c04a28293c67b48966323816e0a98c923038b7a1cf9eba48a8df21b086ca35088fe4108e762e88a967438b362178be14f1d65e33196611fdca2a0dd8c8e32497761aa89e21a9816674f85061fd81f677741bf1a3801a1a2832206f86e24f196ae4b689664b686be1b7922a4f953c71af86de4ea8cc625892de48a93e94ead2d64f8897248a502f40b8cc640f522b0ab873e36ec3622364cff0ad82ae4f74a1b286886e36e4a1b59c8866599459327b8a31104c2a20ad88ee5aa41bf0c8871a76840f728683c9028c0a21e980f633f8b25051c146164882206f841126bcae22c889ae74e46671998b9d2aecaba75740bf02f83360494d6348a8d6111ccae211c493b24e8c7930fc7fa08c920130ccc7a30f8c3218553a33179231447d11e05e8182442511f447817249752334e8817205e945d48bc19648c922d4e8d21a06091514d4d352663850a661535314d85126c8523348c853e1449b5948cd996143998d48bc1966d599921499b6d48ad22a151852e6d5522b6d985126e04d6366499a2145998d11fc47e5d2488b261888a3589e35070c09607052130249e393ecc4027474d470b995611fac2b225687e90c6c17628089764198d46350831a0a888163ec9891481c1765388d0e20251ef280897647b51fb3039ce21a9438b27e82b20e251df0fc83bd3d4c2f60f78f5146fc5ea62f475f1a886aa0de8345098c2f60f7875e0988e99464c9ca251506f2818a3d34fc36205d886a34f41db076906d3b4ced2351515f26487e5382d3c24e886ce1b1937629393a9166c59a)) (q (ReplayFast.packedGroup 6 0x3cb82be3dd90fe0c488762968fba4368a0a40e9d0e05d955e43d8e720ac80e210b8542077470326a8c110eacf2e0af8f7643f831221d81aa0b98fba0d89dbe74342bf0c48da21ed8ff23cb90fe21d81aa3ee83621048b820af90fe1048b823a4910610f90d90afc90224382ee0af90b60ea870232a9105104c9f20d8887606a82fa20c84111edc3123688ff200e804607f83fe3ee8f2e00b8046436818e1ed4ea31009da1399ce324314e5f00b80460638f2a3ed831200e840607f87b63fb4e2f33190c9383ccc63ef4e0333190dd37fccc63cc4def0c88131374deea4a349873318fed227dc8271985326f647db71d9c5a14c9bcd037c72a00b872e00e8986037889e1f64dbf25e820b1ca802e0138a0a0824d4b39790f134cc7ee21889fe4ce81823524cf733d8f3d1f6c1261f64d2f26383fa0ef4cff38a9ece3c640df1ca872e261889e0374cf703a80e64004cc319f90b132ece6e1644c9b19f8fd5321c67e3c74c631a38495316de2e7924c4b1ca8c4927ac9ea3ed89fa2a049eb27c89ea1eb47b706a87b5312c8423fa4c2b22786f9164c8661644bdb22986f92e6c72a21090f92a0c72a21090f11ebc72a00b804e011803a21087ad1ecc0ea1ec42cb1ca802e01382ca38a4a5b28a8376563431329690ea45290ee2f68a5a43a914a43b83122e68f610c4ca5a43a914a43b83122a08bef1ca802e2a2804e29b8c8e0b28e2a3074bdb2818a812e6c4162a0ccc64394a5b296867e42b4a5b29686923d84a5b38b90e22a090e63e9898a19190824778fe617c8a5a4604a832a085f243b4a8338b90822e68f6228b8ee22a08e6e74c8fa67938da23f94b9b438894e28b82b60ba831e3508e763b88a812e5c85e3ae8ed904fc36204f9e492a0d0e226d90e5296d0ee1b290ad295c9c62729de1292cb6625f4a432e58a5a2e64a272fb81dd269ceb632449570608172487491709c819520bc4da42a47b31d9873a1fb87b264d882d244cb4a2f5490b33196d1241d8de12b9bb123fc6a61418a8218548db0fa81d9230c17658d43df0bd83de33048a321a9205215ce1220447f726c8df910fc9fe0d88a161fb886a4259e6a10f89063558c9a37f43cb06a88721d982e677f83c91edc17665441b306c9ec91d6cc02180474b2f697491cfc9521ce88621d987591bac2b203a906a4bb824d187c36205d8c2e79382ee1b28d56356842e3658a26419861e19346b31b98b8518dcbe679d8be117dc2ea37b447f01d9df111ac9ee295445b00e804e0c3907d104c3a239b81bf2408a3103ddc366a5858671340cb1708b9d02ac0ca17c80a9032c0aa03280f61a484f6207884230588ee4848c8903dd94203240cf0d8895a25540cb02a869219f80ca03380f652f962e4b096620b9896606f97ee3499d32116960e1b39e4a4f341bf0a882b623b965503dc0ce02a80f611581be1a492de49d8c2e492836236f845a4ae41bf03280ce02a869203d81be536964a25984125fb8d2a540842e2ca96aa20781025cd93ea0b48f9618d9ab106fc0ca03380aa11f85f60a888ee06f846917dc6ca30b82ea2598a0e5fb88da3498d4233d89a626c89be0d89d321ff8e7624583ae20e9d7e1d881a22098b8221788564f6447f1ac937911accfe4f2445b540881e1fc4433007803206643b32598df10b8c2ea55c42ab2828c8d032d6b203294d2033c0aa1a486de40640cb02a867e59686ca1a492d654096a238093e102ac0aa1fc80ca11680f611596ae033965a292846a53482ee24486c237384320aa873e4ea83b10aac0ca11696b203d8456033965a5ab8a4a11a94d22448dce10c82aa2c5967279382e111ac0aa3f140cb11680aa03380f6115914a1ba85f611a96b630b847e46c874a589845e1b187b653586de0329b491edccba7bf8fcd1d2c0aa1fc447f02a87f211a914a11680ce1ba80f6115962620a874a4f9446b033845a45286ea0aa80aa03d84562588cc631687f27b0847e46d882a4fa978a11a447f7b189ee29583165368da211f43872298dd10aac45a0aa914a0e1473f06881a606e91ae5a58bb24c58db10e5c48e2e78c4a32d43877ae93e1032c48e032848a29e801e0f542ab0e182aa0e545f740b90350e5c0f611680ce11596a25a996563318c2a5aa84621c394ce5e288fd0aac3960e1845a1cf914a36880ce11686ea03d80aa11587f223f874a17d82a91d2d6b65358c2e5e2473f3d08f46053847d194c88e78d43870e5845a033914a11f86ea0e1865236894d51bad3c659646530d883865ab96b65919e4e0ae91267b1438730a83865e145f730a978911fded24b5445b03d80ce10586950fbca762d443870ae838502ad7e60e580ce02a845a0fb92c20ff9659116c0aa03380f61a583fe4f843ef02a83960fb92de0ff96b10fbc0f61c680aa03384561a583fe0d283e204094d21b283f646b81960fb81765a143ef62599ba12e9a0102ac39603380f61159ed24f1834a1c683f60f89eba04080aa33191b25359e4e1b282ee3568d965d1845a) (ReplayFast.packedGroup 6 0x29c897d104c0de23943e739086fd0bcca2e0bc43df54280dd0f5cc464e7419f06790650f4cafa13586b22ea439f27c8c590c4d75a331975106dc79602a408b0228d3a06d9e390afc2be0c49bee12c9c250c4c4aa1289cb50afdc4a70f84be6ed42471088022011815e0f541db0ad93a5048d3a611793fd037c1220f4903203781224528cc641041230f481da0e780de0c4843e18082be45283de4358f2a39781aa21a94e20f98d0e048824617a90050f7c36225889f20f78a3239b8dfe10494ee5c78caa437443f10f86034528e0e3ed443f10f90d64528e0110fc4fa0d8872a00b8a6e060843e38c8e8e2298dbe798844e180886616499be39c842e4ce8532682460300b804e0b384fa43c8f6e0ac84f765d997214c996910fc43e2198862430443f06084fa0d8872a452843e28290be13d860243c8d4a39a999e0ac83f63db460306083c633190f913dce2e430443f06089fe1fb8c922dc88123888dea3538e724ce86b610f90c2258859110fc96a16490910f4c3d203743e706a87ee27f843e5388d3e3438e1250295550f4ca0631584162fb42bf05c8f0d083ccc641841db03782be0f9820e3db81da00b804e0b282ce3ed90f20ac84f642c82ea0dd86de1a985fe11891023098a5a27990d625c83125a498ce3498d2a3008dc637a864e1b1905a23e8f2a21a83d113dc2ca43c90d63ed8c5600b8a8a0118a6e29383ea4248c1e3ca818e3018176660420f08381d90f9cda207642bf0af81d90f7c8762198f250f4c3121fb817676388110b2ca0a29642bf0378cc636884623ef8f7a20a8a5a4378f3228283d243e41db03781da261914a3fd41db0378c561ca81da2c1956638a833e0b241db0f7835e3df83be3dc8fe225d898e3c181da3fa87ea3ce41db1ca8c023c68fea3018fd1037c0de0af81da0f98fe23df84f61058a060f78c8e31284023ce835e30087ea3c143e70f981da03785f23ef84f61058a063238b9a1008f7a30086023cc471333d8f0910fc86a2188f210f9c1da28180de07683123ec97ae0b283e65fc8f6a0b98fae10f90d10f9c0de076898a28f885e5eb8fb20c483e63cd8f0225681aa3e78c2a1ec8f990f9c1da03783e63ec97ae3bf82b225689fa1c48d567938c851c4cb2a35488d50f9c9fa07680de5eb898a28f885e0c481aa0f987ee538817634f8d0e3848246204854202a43e72a88f5d0f7ca1e1cc88ba28189e1076c1da03783de17c91010f7c1da0af80de2a086923fb8fb63db80ce3fb86ca330420f2818a59082c2ae65941db083882a08380de0c4802e013804600e8bda0768fe23f7895e1648e763508c9a1a48f3a3f483b23df41db0c480de0838bda3b683e62f683de25787121648e6e39d8e263508f4e06881ba08281da1a48f49082c20a076c6da1778a7a00e81d9082cf8a08290491c4c95e1c443df42e89ee0f743e72f68eda0c48b820f98fe246a8fdd0f9cbda0f990ba2578eda1c4ca2e1a489ea3e78f5e41e8a3239d8d4208243e72e08bda3b6831227b91aa0f7c6923d6907275f8e76350820a3e6424f2578eaa3898cb9083c0de0af803a01181fe0838a2e0c4872a1cb83de22b89922d187e203683e606a8c4a3f888763df89b63a08d1a0938fca17a868e3f043e721d83e63f88c4a27b894e3df8a3205d849b3a08d1a09043e71ca884221d849a26d83e63a08f9e346824205c9021126c7ae22890d10feccea02a43e7228887626d8e82346880a05e8f850f7c8761be83de06a9a6a28b869210143df1ca802e0118fe23128fde1ce818e6918f7d0afc2be03743ab26487e1083c20e0afc3761b78a8a01386a619f8615083cf260c488661ca820e74c8e6e26d8842429420f17c8f323c1867e3c79e4e3c041db19f8c6106bc1ba2e286ce0be8835037c0de06b81da0f78ff2399820e0c481ae07690da1c390fe441895e1d98a121648e6e39d9d3219e90b60bb8c2e1fd8159083c1ae34b80dd076c1ae43680de0c482be43f8a1e2638e3243188620768ff20bd83e61c491a1076c0de0fe831241781da011803a0e7820e22a9a690afcfba06b8da23fc83620c480de43681ae4178da23fc8b9607687ee0fd867a4178a7a00e90b6126956e77b87b5076c1a206e8f523fc41af0c490da1fb80de29e803a3dd81ae43f88663ee9d0e39b9d3238982be076905e0ea8ff229390b612687b606886de1e347b71ca893643188a63a39b4e11790090eac2e60d89ead076d0da2198fba7438e7635081da3fc90a2082c96608242bf3dd90da0c480de06b90fe2198fba7438e7635089662a18a8a29e8a6e0fa8ff2267820b0ab97ed06bcfba43681ae218820906bcea222a81ae082d94243141af3dd872a00b804e43d82ce0ac9b19037c1ae00e804603781fe077c3f23af40df0c48f2e06b820a0af8f763ee81de3fc82e60d883a23578a363cb80de43691f2431420b06881aa3fc81df0dd8dd906bc3aa3fc837607781a20c48f2e06b905e1c283da24a90fe0af8f760828fba43683d243d41df0ea8ff2))) (q (q (ReplayFast.packedGroup 6 0x755846d0feccea2e384550e3c4fe05583fa254429f04382972828c91043cede207867e3b784020438b9a0fa86ee0b4829e0a585020e38b6e15482d21bb83ea1c6867614884f21b38a3d13cd2e25b084f25374523100862e18285e214896d1182daf60ac8a25154ccc65d5438f30086221c68676196838e1ad860a0ab82ba18f92ea4a286ce702438f0e387ea30193be4fe926e17886ce0ad9af5140cc020b48502188871a19d865a154948a301947d154c6b6154860b6b79af26c19ae610a856e2aa450353f941a5d6973e4c484f30608c610a5c90e1bb82950c4c3125d542975e6850218287060d88c3e1ad84f226686ce0a58cc64d8499b1ad96f25b78c464ba47071fa87062db47eb33194791c1cee62ec460b0b4838e28f87061ad82ba3319ade19d842a52b450314094fe553952e4e695461ad81823924503140941a522946249c8cde51f429f3b78b9a0a787e9140c36230f86b613c8c490a7cede19d86e604382d2100890e2e683ea1bb8b7e0a784221828a762a297221408c020d7899a2e58c3e1ad84f23128cc657e936210a82ae6b74c4b1ad97ca5ea9366311c18225c4c3f30f975a3fe931130fccc65d58ffa4c34b972db8bb23b98b952ecd10e49b499b0e38bb21ad84f21ecd5461c1ccc6550467309c82762298c490e3d39633193990bfc6b60ae962a6b78ce66bc429f2df9eea33e826a095827213e8d3a1da85da1738bc62ee8ba219b866a1f788be0bf410f3b784020e3867e24382d219d86e62e683ea1bb816e20787ea2df860a29d88be2a29722311860e1408c021a8835e275837e0438bc60a78c3e32186b613c97c64d782ae36e8caa6c3429f4e4953e53d954a0a79525043c10e2f88266229889a1ec82ff2668749043cb722e08bca2ee85ae19c892a24f82fe1c1810e1f94707330953654f87065524cc32438c3e32186b613c97a65ee8d325e54c875d48ffa4c2460b2df86e605b867e2918eb602d860a19684fe3218cbb0998c9b2ee80de2e842672f882661774c872de8bc6177825e09581e207480de0148b32312d14e02647eb19f8c8a1fa8796183936e2ac8c1d0e3cede0fa84021bb867e207838e4e495260608c490e3cc3e0d88c864c2936a4d786b60e34c8732197a65d497c206086b625c4c870338c6206097b21b396e1318c3620b98c5b3b48389312c67e3b783ea100939254f94f655291463924c3f520941249a945a33794751c1d5261c19519297d34a297935930dc89a3b04c2b3be8f6d309dc6a3099a3a1449c85309c53e14399f52fbcbee12c84ae6274bef62184c667744b762399d212d9a0d1fac6d6269452f09d8cd22f9451714b85162fb85121fa4bef1459c7e14f99f1145c54215185166794a8300f8a812f6c57270c4bb328f94fd2dbcb6e5064b9b19d8101052c8b60524b9727a947d2e2c89a213429f0ae955a742829d2dbccc65054b2326081b12b7c072066453b5b293ee0ac92e1147c53a1474aa35c39716331971106cca0a74a81b123dca0a23d45530ae82ae4d941b306c8c35148c40255a451f14785221549011148d9b214899e12a0c0260664a5f4ce9cfe1644a3f33194f928dccaa6854a27331930d0b6c0220b64a1317a99b127dcb2e11049eb51e8cc651d49b71ce887a3e449ab331939525cc2ae25c8a25268c23a088964d267c2e6259839d25dc976263c3761aa498733195f925dd58a52a86ce58148a352a86c256e42fb2b788a255e419f0679e4d06ec1ba0be496b05c91bd256c49a26d43a30ae8e4d06fcd0e3459d3239e81be0e8451f14e9bf6718851e684495314186020df89e124dc9a24a3491f57b93be5748d3257844ef3c69d0213b406b3028bfd016c0a610387aa0168069243d016798894e2569369240c02277644d71cb80de13581fa2ec885923ec69249448e77ba80a9235d91212d9c95079c70a07948a356486ca52448770d2813520dc5762ba846d20bcae25db407f01f8d21205ca9e12a8ae22c8480b15d8a5d1fec91a24747f71e887fa45f8b4e48047eb1439a3114bc7ea14b99e214a99fd14bc55614b9c4d1fada127188526726453b14e853615185126f5453b14e99c614299f114ec51614e99ad07ec03a01181f91f8c9523a247b71e88c3d035cc4603545ab41d9a05083d352403418f06385aa41787b64168462083418f16a905e1ed905a037818e22687321cb804600e81fa2168bb208345ab1ed905a063885e1ca884241580de223904e414873a3e486921fa418f1f8818e1ed905a1ca905216a905e21086fa415904e1ce9b9a3e483f61facf4a0ac8f8916ac7b641685aa08347e316a90621ed905a414887a41386fa331905d063cf1616a90621ed905a1ca802e0118f8a331905e21086fa414818e415904e2209e251edc7b628180de2258ea60fc83dd1edcec603747b325097d91cfc9f61cf431727b83151ebc976205466717086651e3c4e634243df1cc83dd1bfc07a20b46b305991f5180c1662db45ab39f80dd135ceb2037443f16a9ce6) (ReplayFast.packedGroup 6 0x56f87e20c893b51bfca2245284224e5944a5228fba1f886ca51e83ae22d8a0a04381a225486da15b46c33878966283881a037861a27b82f216487ee02a8e6e39c9d3237a88121b086fe27d9396512970652246ff72d853e73446c372e853e735461b283945e50e9462540886e1864293452805a119810a0fa8e1e2598a0e21788a6226865e0a4945e50e9462540861b1d98c2e5e6945628c88b250b4293259810a119863e21788a6226865e1ac80de2f28bd22de914a2df805a0fa8e1e283859239b861a19887660a49d324e396fe51f46635129502510465f51b945250f950227b946628c9d121f8463f119810a016858e09c80aa166c59a1e5461b5c6873e500411f4e593fa047946d182cc8a2b384222a58b3636045cf2b38a7604383f9166cc8a165dd4a1c689a5163cc8a108805a2f78be605b8b6a16e8ab211d827e33487962078f8615ec10e2a544772ac8b6a10884fa2a589f611d44671c783261198bde16e85b61c88281119cc8a1c788a611981565b68a6629c8b6a3248bd628283f9119cc8a02a879604084de1bf8bd616e82790c9c71e2de8df65b6815e059828222983260c88a0a119447704383c10e3c71a540868e0e3427733a8945042c2762df8b7a04288a62f28bd222680de1ac829220a914a259842201683220c9871e09c838f20781ce16343275b68df61c68032008815e04c82790a4c4220168a0a540810e2a5846614196da1fc826611e8695042c2762de8b7e016838e540810e0a4810a02a4293108815e16e85062f881e21a580de2cd8a95042c10e10895022de8b7e016810a13e858237d856d042ca0a32388b609f84761a5839a1bf810a0c9829247e44775b686da00889526938ce90e3c82a09d8b7a108805a11d857a0e3858f1c783222078b7a2df82d20f083720c994f23868fd253a98e236495623009d6e539457b11d882a09d8b7a2df842201684fa1608df6055828e06687f20078072095832215b8a7612583c21778d923028bc675b874252694a652794a20ba887a3b5447709d8b7a2df8422016847605a84fa1608df6055828e06687f200780720958322318856e29d84960f085de3648c0a2e08bc62ee9d6e1d095da572824e57a456f2a58c9a1778afa2f8447709d914a259805a11d871e0c881ce20744f36889a0214c99b9073c3620b982d20dc83260738db63168d260609d325cf9e4e5c041cf59b81cd0c9c6b60ab9ade6bc853665d41cf0b99f1236e8d5a0ab81ce3508d965d6970a568832612b974511dc2762de838f5b6815e1c6828109dc05a0e382963228276322885e26786be269871e752827211bc796207438f0a5838d119c02205889021fe88e90e3cc8a0e38a6629c8b6a2f78bd622983fb0c88c6e2d4438f108914a0fe882a0e343fb30082b2119885e01682750f5c1565b6438f55195223fa8cc655089f62f98bd6391889a2e0951609395310a7cb4250541af0a7924e49c8f364908cc649b89f62f9885e22681ae498429f016829e4b9932e3d5927e0e38be627d8cc64ca438f217889a06b931d0a7c29e4d992ea4a28f6a331936227d8be6217889a06b934d0a7cc02253829e4bc92961b082ee15e93110a7cc020a7928649e82ba11989b6331885e4a08aa64a4429f30b894e22c8a0e3008cc60bb9e4e0d886ca15e8d5635683a62ca8dfa21788ce2f987864c38b464be42772f98c6e0f040cf57d94aa4ee80ce4ac416f2f78aee2f9414709c936e2bb8bdd043ca0a3038c8d016c10e19f8a0a2e68ede10086461bb871a19d829e2df8b7a05b8c8e0f5838e1aa86a20d789d62778662197865a0168256239405b09d8b7222d846e2a583fa0518bc62bf8cda25188de01687420af826a7ba8a1a5a5967e21e9669016c2121159eea1d3826a13c8552016856e11d405b69f9bbe6f99bee6369ad6163805915bc50e6f19ad26f398d615b8059154dbaa6eb850e6ec44f313c85231489c321429c35148c5321469c2d13cc47614c851a6ba9c5a6409c526a285960164477173891e11d9aa27229c6e1598ac911dc5ce25d8cc6564856e03d427709c82762f48dd1051c5ce08480aa7ba826a11d848202b850e6f1889e63584f26ea40af69f9bbe6fe9bee6eb80ae2d78145120c5321469c666409c2e71484a61664477173848214080f611d45031429c6e2279c3264184f312b8599120dbb26f098de6a09c127078b5e02981450fec46e2268e9e214438f0438a0a0f58ede1c6816e0a78b7a2df8b7219d867e22d8b9a0fa86ee0e385060fe897e19684821a99946277846f1cb8b8a03743fb05b8c9a15688b619182121778266097825607880de1ac8a962cc8ad60fe89e20d7869e02a846e11d84f214d9bb26379c1e12b9d5620d44f368899d668d989212b8caa24795ae52c93c225c92b511ddc8a6f89c9e70d991232a84a602986d21408a5111bc46e13c854a6fe9be66369bae32a80a61b48476140cce237844f36809a1666c988e67499fa32a84a618695ad11bc53214f988266a84ae)) (q (ReplayFast.packedGroup 6 0x1fc404f1cb8732037889a07240170058a0a0138c8a01a88a60198bd6026cab20fe807f29d8b2e30740670058a0a013806a2268c8a0168b6a01f8bae019407f2da80de10884420f0406b322805a2f78be605b85ba11d827e0a0852e11b4067452882a0138c8a0058a0a01a842206b404f0058a0a0c9881e0fa8b7a4528c822df807e01a84220168066026879275682d202c871a0c883c23ad81562498c6a364804e30c415705f9d6e05581864c193124bf92fa1b2887a1ce9cdd061c6b606193664cf93321b2887a73141871ad962a0ae81826b7842a4a9417f4a2928649e818258a415727c885e2268bd21ae8c7a2528a3239b9d32055928a0bf9279055c3627938a5e1ad9311026c0662de801600896da3ad80162828b7a00896da0c8850600b83262078c822df8b72273807e01a842201682d20f083725d086723649d6e453809a09785de47f8bc61ae81564bf82fe4cf415706084f6055934e0ae9301055c86603882be4ab40670c983ea0058c822de8b7e28289ce27289c601a842201684fa245858237d8156095828e066826a47f8eb615b801e00983222fe830e1a5974275b84121778c762e087424a892aa09392a5005cc9200585820558066066401732483262de805a0058506058803e32383463c44017324832601a84221b68066005881e3d1950205640671b68c920c983ea2de8b7e3238422016801e009802e0c383461a989da275815a31b8c7230284420198cb9005cc9269386da324914a0c98c8e01a8a2e1088cea0058c2a056cb7e01686960f0810e6518c9a2cd847a09940171b684fe0fa8b7e108805a3198c6e31c8c0a11699463268c3609986b212180162f340b34c892f658a93264c6407f01a925e02c8b7a2da807e2f588a62268b1249692623228c923008a0a1cf926502cc15a0c9815a2df8b72016806a495914a49c8c2e4978f3649284220fa92420bb86ca331926e5409266253817e02c8c0a27d886630d9261056c06a4978f36492807e229889a4969262047824e32287962e08bd61738609047c916055810b1fc850501fcbde16e858e0a082860558add01aca0e108805a259810a11983ea387863e2df8b7a452807e300811e0568f9e4e2946230686ca30b945e5408d925159d6e22c861a514889a01a415b016810a11983ea18f807e0478c022de914a2df8b72387896627b818620781ba0a4947e0a78a3239c8e7637a8d420bc9472056944e4dc89b50bcc7ee20188ca0c7429f21e8866513815a51c42932dc89661b28c2e331829251e80b221e8866512815a51b429333189ee2de8b7e259842205f8fae3649d6e198887a56f868e4ed417f30b86ca2de8b7e2dc8a0e10888b202c885e21e817e0568f9a364806b32389ce1dd994601a85fe07287623408dce19341cb0a7884905fc0de36382f102cc8b227b8a0e28c83a639b8e7226e89be0d9836a74c87fe3048dea20483ae20e87621c9880605f81a202c8b822b988261ce8db23e89e8106ec9ee300914a1088f7e4e68cc64e58d9275b938621e95be1a39375061c07e30082a9047d14a259942250d93820618cc604794325409429061d3ce5088c022dc8e7239d8dea3508c8e282942a0619426226815a5078ac221e873a732880e14f9cad061c9ee25988661fb880623297ed01fd14a0428966016807e5088c4250c950250a811e39c8b2a5cd82b64ff411f2008592507815a509407f18f914a2dc805a119810a0fa8e1e259807e3818c1a27b8cc604788a6056947221985921fb818639c8e760368dea385880640a8736426415b22981ca423859d047ccc6047887a513411f2598a0e27b8cc628c81865138e6e39c8e7637a8e1640a87a61e68702201407f18f914a2dc805a119810a0fa8e1e2598a0e0a48b1201f811e4e5944a517948a27b887a30b8a3239b8e7274c8dea05689b226e8c121e28805047c10a11983ea0168e1e18f82922c4807e4528b7225995025e6811e217889a1978a3218687ee39c8dea201896628c8e763509502061831e1e993721c19385047c466540881e04283ea0168e1e18f82922c4807e45289662f8811e0c883721b081ba0a7892224e46c372e9cd614c9c290a7c5ba2ee860221341bb0bc861a514411f2f885ba2de8b7e1088c0a32685061c880320088dee09f407f2de914a2df8422229811e54086fa2648d9275b84421dc915e01f87d5047c8a62f88b821e18b7e4e5948a3ee86ca0a78c36326946e04793fa21981b90a7c10e0a794790a4c63e45284660fa810a0a486c21bf93963ee93e62de8b7e1088b6e3b9947a043897a2cc81b22f886ba32685811bfcb7a2df84225408b461be89922078be23648c7a16e868e1c68c0a0dc856e1c886b91b0c29218f8b7a4528b7211983ea042842201686c21bf8787517938a51895025158b4250146ff18f914a016846604283ea38786fe21e938651387071988b4250046ff27b8b7a2df89661978a3239b8e7274c8b2a1bf95021c194425c694011c1c96627b8a3239c8b2a) (ReplayFast.packedGroup 6 0x6939eca322401701b80ca01680660288072005808a2f8815206b8741022c2726c94017005806e0329bbe0168066028807202a806a2df8b721d3816a05498da022885e22a88a62268bca09c825a780871e69f9bea1af8a9a1e989ae073408b032806e01980a201c805a02a815263680166ef9be201a8b7e2dc874e05a8be206680ae6c9840209584fa1da9a7e056808a2ee8ba20438d3a1f795c257395c603895c9022d58a560957e21987de561876e022415b15685862e78551054c26a6c940cb01b8066005805a028807202a874e084815a054826a09b82521c78be269e80ca15484b215c816d054c15a005806602880aa1d3806e08498d6054817e15c9a7a0959b2105fc4c60614153019801601680a201c80aa1d3815a01b98d6131806a2df8152154800a06e8be202280ca2e787de01288da05f9bc506ecb7205a805a21788aa229889a2f282721c786be073415b0058066028805a01c80aa1d3806a2df806e0548212143815a63784c606e855207482726cb41d30028be20328b9e022804a2369c0a1f7817f575817e56c41bb131855e061dd56103415b1d3821209a826e094871e2f8815a6a08666154861205bdd5620b41531e09e02054850e703879e1e99c1209b98dd054dbca1e787a61f6826e635406f005806602880aa01a8b7e1d3815214c850a01b87827809c721e787a61f6826e641406f0168066028807202a81521428532005874e01a806e2298be205b852200280ca1c7826a02287dd05bc4be2a782122058e86171882e6a38252641805e061406f019801601680a201c80aa1d3815212f850a14c8a9e01a8b7e0849e0271c806e05b8be206e852206188166418e8609485c620b9a8d06ed5b20328b9e01288da71b95d605fc6ca527416f09c9b59054c066005805a028807202a874e2a7806a2df8b7205a821205b817e054805e06e885e22a88a62268bca09c9e021c786be07487a606181cd074dc8e1469c55073d5ce57192a257095b21fb89ee0ba88123848dc619597463088cb657541bb005805a01980a201c80aa05f8152017874e05b8a9e01a8b7e0848be2066818614881af2c08432125419b1e087aa1e99e0272b41870298ae235e417f01680161d3816e01a8b7e09a826e094871e2f886661489b562a7851a6a5813226b87821e79e02723416f12a84c2148815209a826e2dd871e1708be1054d912146990101cc0aa02884fa019876a01683220438a0a005801a324994635a88b633e8152066802601c861613a8b022f8891638e415b6a09be21599bc1055c51a14c86326ba40a300588e6005803e0288ace756807a00b810210680662de81560a283221328bca04381b22a589222498b0d055c0a20169d4a005871a1a84147720857e6a340a374a8c8a4508145018c062028414704088f60c8414305085f9019c066137810102cd89268d880a6754067005806623940af1f6850e6fb40670198ab202c8b7a2f180c602b83222cd810e1da8a9504cdc761429c9102bc01602a80b22f1805a02b80ce0fa825609a97e61c685da33b81321409c36722991212982f904cdbe26ec98de0559c0902bc06602c8bc602a8016016821205181320fa825609a97e61c685da33b855202b850e6f198d6055c4ae0be413302c8bc602a81460058131051c016016851a14c9b56095826a5f9871a1768cee12041336c9850e6c840cf6cb9b5a1429b6d031c72e1cc884a03740b300580b1019c0162f480662ae80b302a806b409806a02c850e1509bd502cdbf614a9bbd01ad0267b9854e42140672f4801600fc51602a401701680161198c8a3248a0a207806600f85961e5406711980163248a0a207805a4db859900fc0161198c8a016891605184762f740172de914a2df80160168066160850620a8032008803e0588326100871a1a983463238a0a0c8881e0b3848a11380b201a86ba2f48b7a01985060088b7e00f805a05883261c686a60d18c8e2828322113881e1608016452882a10082ce00c848a02c806a057827e04c86fe0f040b356288a2033406b02c877a01a996a14f9ad502cc6126759c3614d9bb101ac77a01a99b212c99a901ac38214f93f652193921b39be5019c0661a3804e2de8b7e1088d9201683261c680b201a815a2f180c6248893e24b893200285de07481e210440b310895020c9881e0fa84021a38372452801601688a609c8bd21ae815602c933625b9795055c2d2055930902cc68e540816e0e3941251180f202c40c70c9871a0fa80661a3804e2de8b7e1088d92016806a32389c62728eb60568bc631d8b2e25197d60a6830e03185dd056c0161a38422540832610083ea0138b7a2df8d9275b816e0dc805a31e8be225288e216e815a09a874105bd5f652a93ba4ac95de35195cd056c3261c68422540881e0fa84020b4868e0dc914a005805a1ae827e036815a53d94120739309056d502207868e02c81574d782fe49a40b3540838e51d945a38f944501acc6e3028c9a2f8406701384221b6815a)))) (q (q (q (ReplayFast.packedGroup 6 0x9e826909fc34a1c7427b0d2862909cc27263784c6705427312f84ba64b426f24184ba12898f109ac34a6cb40931cb8091099cac61068579073c80a36181cd098d13249180ea4eb425f31a97d5096d13249193b20f293ad094c17a518424f659999e23299a5090c5366cb420b21186b1079c98200541e364482166a5415305c8151014c9fa01441d70ee8945074c47e1eb41cf2ba8b91071c86a53841571cb815506fdd2a33f415729b8a8a05541bb1cb8732024405327f805106bc5ae2f0419f0dd870a10981e5019c8421ca88ee3058a0a36b8066244419b21380dd061c87e1ba417f2748c8d05bc17267f415b2f481b5055cc9a1cc9e660374153060921504fcb462649d6e1f98be23028afe18d411f231811d04cc3a254a411f0ae8539046da9634d9c4d03ed49645d959a56780af21a80f901ac7321354017005869201a914a51f801610589e901ac0161a480ae01a8016368914a1ec406b005869201a805202b8006448914a28b83120468cc6187977d046c8820d889fe5f2896228c8e7210b807e02a410742781a606f40af0058da20148416001914a54f91225f183625d4806a5de82ee0679e4e1b28c2e367813d01ac67a005c06a0778106499806a014938e0b999420059442448887e452947e4f7817a02b93f27a29d3642740af041938e0059122014806a650944221f926603a83ca02b9465041c06a0148006448817665080aa0c881964598136623989217a86b656840fb05d89fe1fb94e221540cb343824102bc89641b8f821e38001020cd5e345824101ac05201a9476499896602b8016448836e39d8d4219f832250a82e24ed406b0148082005912205d83224ab930606580aa1ad8069020c0524528016448817603e88820db8e763a08d423468082032832204182ae0ec82de56d41075c2831656840cb448830619d81a209080e657f867e2614083014801644880fa0db8e763508e6e74c8882259914a10187f204180ca020950e267410700591220148176452867e0b48312065820903ec016448805205d81960b497520ab9976038c6b602a40cb551978251a96f502ec9ce32340af243805251d89ea51f86ee118870e005942a4e393f211a9121028c2e27ad85f5024c85a03740835418df253c407f05c86b60e4406f3a08d1a25a405301480065a09456448819605c8322576806b17a99fd014d68251586b65cc404f05c9965004c66e19a8749001c0160fd871e01a80062f480120a28df6014806e1a4868a2df8b520dc80aa33e804e32389d21ab405300583f601a80062f480120a286921a2806e2df8b5229d867a2a08615013cb7e320805201f401300180161a4868a01b806a2df8b5229d81060d083360d58a5623a8a45001c0aa020800601a80161a283f60dc8b7a1c786be1a4867a01b84161ae9eea108804e452810a057828209e885e0d082620228c5e004869a18840130048aa1022c08a024853214d9a39024c64a728408b7089bfe14f99cd020c00601a80161a283f60dc867a1c7806e05a8df602a874e0208a0a2a084320c2808a20a87f212280920288c5e02b9c226ff850e6f740af0559ca21429c85028c6921a295d273d95e257e93be0d88e35024c42a154861212c9ad618e9bfd022c06a10c80161a283f60dc871e37d867a02a874e1a4806e105914a1fc848a18b8eee02297de024973a5ca887a5d740932c58cc65c940830018c8d004d4fa0bb94165ca975e53e895e0e7400701a80161a283f60dc8b7a2df869219e871e01b8c820018a7629e8a7e3078c3600480822e9845633e8df633a40830b0898222d8a7e29e80520a2827a2f280820b181c62549eea24d408326088ea3ea9d1a0d6801e0088b0e0bd85bd004c982020400701a8c82005868a0fd83722de8b7e1a4806e02b80062f2809228880123078982014828a020c3423ab405326088b602e401300180160fd806e01a8b7e2de868a0dc8c8202b8bca0248bba288871e199867a00484162a388be2a289521ab89de0df837a0758e9a014828a1d0808202a808a38e95a6565887a566408b1f6808a1468131024c67a1a480ca0fd871e2f08ca216d828602a80fa0d083360d58cfa1df8eae5448945001c06a32080161a283f60dc8b7a2df867a1c78be222680de001842237d810a1ac8a9600c816222f84962ce89e1001cbe222680de217801619e869202b80ca01a8b7a2df8012300868a0fd83722dc806e10587f21ab848e27689d60df80a21d084567ba816a1da80062a5810e02495ce57787ce57d409338e809102bc0160fd8dc9024d596568959a56783c656a408b02b9c1101ac0161a4867a0fd871e322808a2f98bd6226809232489c62728a0a3d9806a03880a209e85ca1b88bc1038ccb2032cbf2314406b32280161a48c922828f660228be61a291a602a811e01a40a30d58119024cc8a2988a760a58c1d022cc8a00586921a2806e2ac8b520a5807d01cca6a0fb406f0e18015019cb7e2108d920249d6e78e40170288016021805b) (ReplayFast.packedGroup 6 0x2f285ae17080b22d880d9002c3162f181ba0448aae0038afa001841e2de994602a88be01e8b5200283d23348baa1f487c217680d6377866a09d400b0c5811200380060658bc62ab8afa06e8b7a107994622f807a2d485ee02a800a19e86e60358372176871e1968cea1ac805e3208bfd002caae2be8b7a107994601e8b520438bd20028bb6007803200d80d21138ab62398996042819e101407b107867e36482d60028bb627180d201e4113134800d02ec44202e406309c80620508111051c31e32d413f1b582f1018c0626a541132a68b262c787a62b6993103dc4ca003d14a00340cf2b18c95024c256033407b31b8c764648c8d017c116278400f0c5800e01e831601780aa0b3833633a9eea2f1829a0038b7e02482c20c88a0a02f409300183162df8bca16e80b210880aa2d8809236480fe1a4832a04d8bae1109d6d024c2220ab8172024400f04483160178bca370800e2b1841a2d880060dc868e0c89d5a043801e0088c9a141821a03d802e3a78201044c05e0c58bc613a826602a8bca2d88b7e00182ce7ba86ba0a384223c2822245f9502364912204f914e45e82fa7a4407b2b18079036c0b6051407b01e827902cc72e1cc8199024c0b2656405f0c5816e01784220d38cbe011873202485b20ca40bf2d9895102cd9fe08a9a29017c0be01781b20c58372017c0be0178be20c580aa05b8b6600183221a282ce22d8a0a33a89521b687f203685dd017c0be0a68be20c580aa2df816e2d98422001805e0b38cea0cd80b203f810a5b6832a17786923969d6a1ef8406364899207540ff1a48d9902cc3160b380062f88b7e2d984220d580fe0bd815e029871e0ca86920458406278815607d8c823649d6e22b405f00180be2f8831602a816e2d982ce33a833601780b228289521b687f2177834a036c0a6045814902cc0be2f880060b3805e03680aa0a6822221780160ab817267f9a360a08aca1b685de13c81a232a895a581405f02a80be1ae833633a829a088831605b82f6078871e057832a156805e282862e02989e2045869e0ab833e05c84f666d862668740a720f86b1017c0160ab817267f99d666d989202c80a62a7805e35f82e235b8e4a10240ff06581e102fc0060c580be03f8b4a0dc40ff0c5816e02f8bd210e8cd20a380aa040849e0a481522fa40bf09b84e602a83162f480c609b816e0018dde33a83360d686920c580aa2d98aae0018dde0cd8cea1d584220b187c21f48b3204480fe04380be2518bf209a80160ab822205c81ce0ce99950b1c0062d49d4e04b8af60b181090d6c0062f480c62d98422366813604296da0ca87c21f48b3210185de04583ba1ee86a50cdd8466188536601426f0cd826e00180aa0c58bd22d281960a383570a491320d0c18245f43370c58aae05b8b661088bd203183362cd830f0af8a950a3c30e0d09c920a399290d0c23208d99110cdc31609b8bd2001822202a82ce0ab81720c3d9fe0a398910bdcb6637d96da05781e105bc3160d9816e1a38371099c30e0999c3509ec4da11342670c3827a63c416f0c58366106816e0d581ff118806a0d3416f001816d073d97668988ca68e416f073816e0d981b30c583222de805a06c802e24889262c38265073c16e12781960c583661388b4e2f4800e40780aa0bd81ce17e8daa3388bea02c815325592323318151073d91267f9c921fd9c8d05bc16e0c583660d681962b180aa11382f6007802201e83360888aca0ab85d21bc817207f99fe20681cd0cdc30e749836a70c41cf68d99d667998922d781cd003c00e64499fe08c9c9105bc3162f4836606580aa33482f605b83360868342174416f08882ae003816d0d0c34202a435b03d85d62b2821a0cdccf22b180aa11385ea01e9c3664499fe0c382322f49c910bdc3360bd85120d6429367f8292675436b1449c350d9c0060a1435b70c857672040cf03380a90d5c6f6174434f7548cb50d0c71a48b428706588e501dc0760a1433770d9c4e1629c9d0b5c9f6323429b0a69c361849c9509bc2d609b9c35051c442323411b051811909cc2726f899121309c950cbc5a272243272c0977277a431f3138395086d1c64708cc647241e308681e10c5c6420c542930a09d56624880a68d40f70a480f50c5c006040831306581b50c3c8d612c84ae64b42d709b82d66f842ff1a08d06299919d0bec2fa0bf430b45f95c203a92a50bfc7aa64942fb1e787a264b42f768d99d616299e50bcc48a123803234742eb21683aa22b406301899110b8c61211c42d71299911078c1e267f42cf00181950b1c34e0cb89450b0c42232682bf04383210abd3be0a7caf24f0425b0969375003c28e003429b0a684a212c9c150a6dbb212f9c450a4c2926a3855e6a142931598bd90a3c23a08b9a2906bcb6a2c081ad0a2c07a2ef42870b581250a0da3615d99d5088d18a4638cc6461400f6248236003421b088989208698ad088c22208b995909ec4c612b9c45097cafa31d825d051c14615a85666a9426b)) (q (ReplayFast.packedGroup 6 0x2a5408704a9419020dcea0c18345010c42210688e500ac0aa108841a00a804200181927ba406b06a808243340470dc8d06021803d00ec1224fb402f01a803a28280de001804600b8bba2f28a5a0f7402f001803a28280de288802e1cc88ba06e86520b281fa27887f2045833e0d488e9011c29600ec03a118804500ec06a00e816e0338fba3318fb5033c06a013813e42440c71b7898d01ac0de2818ec60fc80de22580c62ee8ea60f740471c3806900ec00601180aa1a480de2a1803a2ee80ce0318896101810a48b403b00b804606280de1cc8a861cb850600e83de07e81ea216403b2a18046141802e06286de05d8a86011850600b8a6e756868e0638692037802e29e803a049849215882022238bd207f420300e8a7a124802e1a4812603186fa2f181ff1d0871107acbca05dc0aa00b8a6e756851d03fc67a03f411b143996e23299ed041c53e1499aea2329c5503fc20228b800a1b586ee02a80fe28a882a0dd830623486aa057860e19f867606581021e58b7e0ca88461ac814a00582d230782ae0228b6e10a863a301923265a40ff19f820228b800a1b586ee02a81760018676101819604087f2041811a152911e48c9b320b98cc60a781ea03f9461046d98607f9999041ca2e494913e046810618b42031b58a2e0388006101871d07fc42a38241eb455912e1b39139078d992665853266141d718089e106cc36207a9f11067c0e249493fe79693a503bc0ee4be419b45691323fe911105dd39a26a939105bcfbe0139101055c04e44f415350680e25d8414745480e248d4143455804e48e4133092889104ad3fe1b2937d047c2b20b741070b980ff27b888279c406f58080e24ef404f00580fe01381061c3811e0d8821225380e228b80aa065817204a8cc61fc813e0c88406046862e040806e0d4834a22094ee17a87965d39a0a2f48dd504ac0fe02a81720848196005804e041870e04780e228b86da1fc813e0c884065d9810219e84f21b28aa1047c0e204a410701380fe005814245281320d889f228b80aa04f811e0418882046413304c8cc65b583a25ba414301380fe00580e2452812b04a8cc653f83a254b41335b983a25b4412b038813253e411f05c88c1013c69228b80e203f821200584060b4811e0ae804d047ca2e03880fe08484061fc867e0b48016013894e03882b2047927a4bf846a4bd406f56b806e5cb40ff28b813e00180fe452811103fc00600580fe04a8a2e04f412b17c91ea47586920d880e228b911a10182b20b987f24499e4a1b391b903fc0060388a2e04f9161038cda2038406f27c888601b8da5038c46228b800a038812a03f800602a81425408399050c19600582d20c882b2040814205c84f5050d1d606084f504aca2e04a813f038800904ac0fe0018a2e006830619f81a218b8112039811a0db81762208499046c12a5ce411347a8cc647940ff11886de0018a2e03f800a02a86b605c93124bf819600688824a7810217a879613c9a0a2f28a3503fca2e0028006038911903dc6b600240db23f86a9035c4d209740d316b8325033ca9205540c32fb84b502edafa72c88ca72f40b311e84e9024c2e625b836227f8a161fb876639489c23298d667c4407b7598015013c19601380a9019c2a223b9371018c6b2052403320c8caa2cf401f08a823661e400f08c9955002c0060658316003800a007843e0dc88e5007c00e002831603d801e2928285007c00a03d83160038a4a02488e5002c00e007800a00180322e18a623258b760308196239860619e812500cc00e133801f00c8316007800a001800e018858233c8d762d6849212282722c086ee0468ac9018c0320c580aa007800a001800e0788062051822208685e20469a96727813e0cb40630c983727ba40330018196078831602a801e0028006003841e00c81fe086811a0ca860205884ca016c32200dccea05240330c5800e1078b022f280b20af9945007c00606580360c5800a003801e19f8489007c01e00c805a0ca88e500dc0060658b4a00380362f884ca1a188e223940372d2831602a800e1078b7e00280062f280662c284ca239833633a832a18080be00887920ba400b0018196002800e001806201e80ba2f881ba03080360c58b7e02a8c962398cea1ae85a61c7834a0ce9d6a04985ee1f180261ac81160f9814a1a980160d1808a4e881cd01ec2ce0188036002800607883161c3807a08840bb03085ae31f88e619e8289018c00e00183162de8b7e11e841e018979e0c3406311e841e1328322239810e16b81ba651403700181960c5800e001803601880ce23985a62de80c219f80fe042869204981165d086a501ec37209c40630b381e2002807a2f8885e00d8c5615680060c5837254080aa09c912245d86ba1a4918601891120ad8f9101ec036001800e2c085ae003831619f849600780321148192239403700384ce0c5800e1078006002847a00d80672f881ba2df8b7a01980ba6b389222648ac20ba4037003847a1078316) (ReplayFast.packedGroup 6 0x4081b62d9802e0d1811900bc1b62df813e084817e0f69d6e24a813630e802e056800101dc0462394073007821206581ee07d83b60ee80520f8869628a8cae16e86b201c89ca27980760248c6e31a815a04b409302a807600283e2014801e1ae8be2217819e50495a605c85ea1de99b101dc44a0dc8bd501cc0521bc8a2a017c7461a9405302a801e084805228a80fe466941205c867a19d80c60dd8306293930a56981a217a80e608f8d12350811e00588b6282805e075405319e807201380f201486ee650807600781a602a85e6494940650694021b3809101dc052007807201381a603c80aa084817206580763b182066544077007821203c80aa065805205c99421bb807201380aa007821200688761c6807603b95ad01cc0f200782121b986761c7867a0659942004810221d81b603b8b7201c80fa4e940ef02a801e17a988e03980ed03cc01e08480f2013867a044c4061fc40f303f86ee014867e19e801e4c297625d782e67a28d5a35090465bb409303a8131014c0fe53d801a19e801e525927a03980aa53a817a17a8212065818a623401f001801e45881de007916247880e244f401f45280f24788416024839a03c91e2105911a47591ea02491ce1b280aa540913e0058052060801d03cc1125408155024d1ea02480fe478409344f9942474841644691d602a818206586d619d917604d80f262586ce01380aa06591d606097d265091d2105911a3278caa02498a22ee91d9036c15e0ca404f013800646e404f02a804e027c212065404f4fb804e5b3813a036812253786d602d809e06f816a5b2409f5b080da537809e5b1813a04886d602d836201396ce05e82123ff820e0ff92224b896be0b9818625b80ea5b281d20c68eea620416b1058c8e1d692e104ec0da01396ce53793ee00396c202796c5048c0da53796ba0bb804e5b381221d78b05048c04e5b393ee05c80da537836208486be7928d5610b84164b8838a5b281be0a140db0dd93ee03886de5b3919a0fc8d7203682461aa404f048950201393ed048c02a24296d64fb8122013413321f8131049d51e2189539007c2b206c400f01c889618081ca248906d000c00e000813a00798a9003c126003414305081e214f824101ccbba01c41430789b6e1529b2501cc8963e38896759888a2f88a06291832201c401f268801d04ec22a087988d049c226049400f593823a003412f2f88c761044127268964e0859a09046c3761c286a5035cc16210871613b409f07180ae0a981aa3438542555407717986ce680406702a88f20464013019801202a80d6152853e040914a027800601d9942063816e636409f019801202a914a10580770ab817205d406700480d6040869254080aa152853e00582d26b583820769245004c06619f8012019816a03f810202a80d614f854a1e58bc66fe9eea1b59be6191983e4528cd632a800601d832a15686d23798e6233340770588166278814a281812d004c0aa040816a7ba87961ae80d6152853e60f8cd6001807600480bd01dc16a1e58c824e88089004c10202a816a0199eea1b5867a1c780d6152853e60f8cd601799423e088761d080d20048a3a2f8405f017820a1014067040816a02a80de1ae80d6152853e7ba87964528126315806629280d20bc9a7e6fe855a1698ada6f9871e32a86923328ef63bc809e39584362908b1a20887826fb9d6a636821603c800644a406704087421a4800602a80d6152853e040816a1e59eea2d9813636689920ca96da5409be601d9ad60e080aa05a9eea1e58b664528042447806632a9bfa2df8bae00b412702a810203780d6152853e04987421a5834a6c9412700180aa040816a7ba82f2169871e035853e15280d26fe9be632a87962929a7e0498216636834a1a5412702a914a2559155037c0aa035854a040853e05a9eea1e58b664528042064812600180de2f1810e6fe9b261c69be632a812f02a89560948141049c0aa035853e040854a05a87962f49bee0019eea2d981266fa87b6636812e04d834a042412704080aa05a8796035854a14f983e7ba8b664528042335914e78e810e5408022049813a0428af60cc8695064c0aa035854a040853e05a87962ab8416001994204d98da2f49d666fb87521ed9be9035c1020359be202a819210a80aa00183ce44f817a501419300180d602a800a1058a062d58136644816f09881820c240d702a853605a81020cd8cd60028416001819205b867e06298de09c84ae0359bb1064c0aa002800606481720d04193281841602a8536040913208b98de2d58135063c006105818905bc0aa0028006105853605b818b650813505bca0604098de09c84ae2ac9bb22d59341046c01602ec16e02e853e1509a4a69488ca65f410730981063f681ce1449aee2329c7102ec0ba15585a9041c10604685a905dc006088416f3f681ce1519b0a73388ca736414f0bf804500bc02e6b3413f00b8d9104ac02e07c412700b9945048c02e05340df00b8b31033c02e))) (q (q (ReplayFast.packedGroup 5 0x1080222df9d5a0b380aa320802a00d82da0048cea13d89e200286325fe40370b3803602a40430088b7e75682ce01680a900fc00648b80a900bc0b669388e602a81c2025808e0418015007d76a152824d000c0023dc80aa065801e0009da20c89d9a32281022f4808a31786b9007c002007802b3dc819623983be3b18a061ac8c921c78d8a05887f9000ca1e10083fe0fc8196010871a00a800e2c18c0200781b62d98abe04a8a06650803e0008bca00b832222d810e07480be02c80cd00bc0aa06581b62dc871a004887613c804632a802e463825a57c94b202b95e500bc6ba1d082722c5843e00b920d011da36672853268540036508a060fc840200381960ff8a1e759807a2f8906e0c885ba06b891a004887603080be000819900fc4020658b0600781b66508bd2759809900ec322040402b239803e2b1801e00a8a022d584ed00ac8e602a80162b483225038105007cd8206f8321006c0aa00a803a007801a0dc8d061a084460088a665b68d61007c01e0848196013803b1c6802b00a8052007821200e871e0ff801a1a5819626281b674a8d82503806500ec71e00e802a014871e0ff801a0c0403b2dc802a01480aa00782120ff83f2065803a003801a0dc9942004887613c808602a801e084817203b80f900ec01a01d402b00a836600a801a011402b00e801a00a804a74a8d82111940e01c404b00e805606d403b00a8692006809200e804a18b409300683722d9871a0f5804d00ec01a0dc802a00e80d22f1827e1d0404f05080a900ec01e02a801a0dc802a01482123a4803a0bc8cae1fc800a0d2804e065802f00b86b9013c21245a8bd235d800100ec01e02a85ea006837200a805200e834a1d080de0b399b267484a6623403b00683721fc8582013802a1a4801a014800a2a8845e00e998901cc0aa02e81e6019402f17a802e66c84c2623402f1529a7e08598d900ac02e00a801e084811100bc02a0078212101802e015c09e007402f02a801e01385e600b832a0089a4e050403b01480aa0078172152803a6c7402f02a9b6e66485566e0402b00a8052007802e03893fe5fa804e11881523319416540868e00593a625380a223e402f00a97ea013801e02a941205c80525c3802a084846205486c61b7805500ac01a02a801e00a804e179821206583e2014814e01d81b60ca83761b78022240815e0f6892a25086961f295023a5801600486a674f85a900ac01e08481960f8805200a86f21a5807601c9cea) (ReplayFast.packedGroup 4 0x756867600981165be402b000800e00783e20fa83f20b3800a008801e00083f21b783e20fa8abe28a81161a980822fd80da07d8062307402302a95021a3801a00582d258a84f60ad86324918a12442401352280e25f3400f00780021b78a2a2d984222df801219d832222d810e28280ce02f8b362eb847a2f885de0ed80a6017400300780aa0088402000800e48c868e004400f00780220b3800e00a83fe02a914a540801a0b4867e005962a13d871a0ad84f249c92421b2925500ad9420358039003c02200080222818c8e452801e00883fe1008b72650800e1ac802a00d926e4549396517946e51281aa21a803203a80c900dc0aa00f916e4869226482836200d8d3100fcc0228780aa00f953a54a951e04987ee27f87ce2048016388814a353801a0d7807d00fc36200f93465e397a203a887201a403f0d88c0202a80ae4d597920b98ffa25b80ea005831a00dc6b6006402b5ef948a48f97b602b954d008c022040801e00184062c88321008d14a007800610182ce02a868a1a4801a03d8bea0ab801210a8a11007c03e2d9810a05981620088b7e756803600a803e2d9810a0088b7e75682ce0058d220b68b0602a801e002402b006803e2d9810a0598162)) (q (ReplayFast.packedGroup 2 0x19d802e00983461a84013040800f0b38002239400b00082ce2b188e5000c01e00086de00a914a00383e20fa83f20b380aa00c80160c8810213c808a00280220048c0600640130028146004806e17a8caa66c80462f180d21de86b900cc2aa00acabe00086de00783e20fa83f200a8102) (ReplayFast.packedGroup 1 0x600280020c4400b00086420404003004800e002800200782ce1c69d5a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3288:=zl 63 0 [62,61,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  intro h16 h64 h78 h86 h88 h90 h92 h93 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u94 := (R u126 (R u96 (R u93 (zu 29 1 [28,31,61] (by decide)) 93) 96) 126)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25333 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u96 Z823 96),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1962,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1962,Z1962⟩,⟨Z2946,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z177,(zp true [47,62] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R u93 Z1083 93),(zp true [14,26,35] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 4 3 (by decide))⟩,⟨⟨Z349,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z349,Z349⟩,⟨(R Z1275 u29 29),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 35 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1610 93),(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z908,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z2032,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2032,Z2032⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1110,(zp true [14,41,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z375 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1330 u28 28),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2484 u128 128),(zp false [5,30,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u92 Z605 92),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1755,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨Z2670,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z2670,Z2670⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z980,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z2064,(zp false [3,5,17] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u126 Z3201 126),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z267,(zp true [7,19,41] [] 0 0 (by decide)),Z267,Z267⟩,⟨Z1159,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨bk107.2.1.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z403 u88 88),(zp true [11,14,35] [] 0 0 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u92 Z1447 92),(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 47 5 (by decide))⟩,⟨⟨Z688,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1837,(zp true [26,41,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2787,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z2787,Z2787⟩,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1005,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3262 u128 128),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z328,(zp true [7,22,47] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1192,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1192,Z1192⟩,⟨(R u45 Z2312 45),(zp false [5,17,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 25 5 (by decide))⟩,⟨⟨Z489,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z489,Z489⟩,⟨Z1589,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1589,Z1589⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 59 2 (by decide))⟩,⟨⟨Z764,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1873,(zp true [41,47,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2839,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩,(zp true [14,19] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1967,(zp false [6,30] [40] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u126 Z2983 126),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z182,(zp true [7,11,19] [] 0 0 (by decide)),Z182,Z182⟩,⟨Z1098,(zp true [14,26,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 7 2 (by decide))⟩,⟨⟨Z353,(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),Z353,Z353⟩,⟨(R u93 Z1299 93),(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 37 0 (by decide))⟩,⟨⟨Z565,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z565,Z565⟩,⟨(R u93 Z1614 93),(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2628,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,(R (zp true [7,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z933 u90 90),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2046,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2046,Z2046⟩,⟨Z3047,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3047,Z3047⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1114,(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),Z1114,Z1114⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨Z380,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z380,Z380⟩,⟨(R Z1384 u28 28),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk49.1.1.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u92 Z610 92),(zp true [11,38,47] [] 0 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1778 u102 102),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2678,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z985,(zp true [14,19,22] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z2082,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (zp true [7,21,22] [] 0 0 (by decide)) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1164,(zp true [19,22,62] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,14,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨bk113.1.1.1.1.1,(zp false [6,20,30] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 51 5 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1843,(zp true [35,38,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨(R Z2810 u56 56),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u92 Z1024 92),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2177,(zp false [3,17,18] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z332,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z332,Z332⟩,⟨(R Z1196 u88 88),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 26 5 (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1594 u29 29) u32 32),(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z774,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z774,Z774⟩,⟨Z1883,(zp false [3,5] [40] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u120 Z2878 120),(zp false [17,20,51] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z2006,(R (R (zp false [15,23] [46] 0 0 (by decide)) u16 16) u88 88),Z2006,Z2006⟩,⟨Z2999,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z187,(zp true [7,11,41] [] 0 0 (by decide)),Z187,Z187⟩,⟨Z1102,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1102,Z1102⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z359,(zp true [7,38,41] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1314,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1314,Z1314⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 37 5 (by decide))⟩,⟨⟨(R Z589 u28 28),(zp true [11,26,41] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2651 u56 56),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zp true [7,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [22,62] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z953,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z953,Z953⟩,⟨Z2050,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),Z2050,Z2050⟩,⟨(R Z3076 u28 28),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1150,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1150,Z1150⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z386,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z386,Z386⟩,⟨(R u92 Z1390 92),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 44 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,41,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1784,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1784,Z1784⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z990,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z990,Z990⟩,⟨Z2093,(zp false [3,5,54] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨(R u64 Z3216 64),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z300,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z300,Z300⟩,⟨Z1168,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1168,Z1168⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨Z459,(zp true [11,19,35] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 54 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2817 120),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z152,(zp true [38,41] [32] 0 1 (by decide)),Z152,Z152⟩,⟨Z1031,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1031,Z1031⟩,⟨Z2201,(zp false [3,17,39] [] 0 0 (by decide)),Z2201,Z2201⟩,(m.conC 2 (by decide))⟩,⟨⟨Z336,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z336,Z336⟩,⟨Z1202,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1202,Z1202⟩,⟨(R (R u109 Z2328 109) u125 125),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(zb 30 2 (by decide))⟩,⟨⟨Z512,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z512,Z512⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u96 Z809 96),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1887,(zp false [3,18] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z904,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z2020,(R (zp false [15,33] [46] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z191,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1106,(zp true [14,38,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 11 3 (by decide))⟩,⟨⟨Z366,(zp true [7,41,62] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1324,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z1324,Z1324⟩,⟨(R Z2457 u16 16),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 38 4 (by decide))⟩,⟨⟨(R u92 Z597 92),(zp true [11,35,41] [] 0 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [25,37,41] [] 0 0 (by decide)) u90 90) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2660 120),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zp true [7,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z959,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z2056,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2056,Z2056⟩,⟨(R u92 Z3094 92),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z261,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),Z261,Z261⟩,⟨Z1154,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1154,Z1154⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z394,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1412,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1412,Z1412⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 47 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,59,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2734,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z2734,Z2734⟩,(zp true [11,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z996,(zp true [14,19,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3255,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z314,(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),Z314,Z314⟩,⟨Z1188,(zp true [19,26,35] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨Z472,(zp true [11,19,47] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R (R u93 Z1518 93) u125 125),(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨Z750,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1859,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),Z1859,Z1859⟩,⟨(R u120 Z2821 120),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z161,(zp true [41,47] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1064 u29 29),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2205,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,(m.conC 10 (by decide))⟩,⟨⟨Z344,(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),Z344,Z344⟩,⟨(R Z1224 u56 56),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,22,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u96 Z1606 96),(zp true [22,41,59] [] 0 0 (by decide)),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 63 0 (by decide))⟩,⟨⟨(R u96 Z813 96),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(zp true [14,59] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1964,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨Z2962,(zp false [17,24,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z178,(zp true [59,62] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R Z1091 u86 86),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z350,(zp true [7,35,41] [] 0 0 (by decide)),Z350,Z350⟩,⟨(R Z1279 u29 29),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 35 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1611 93),(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z930 u86 86) u90 90),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2038,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1111,(zp true [14,41,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u107 Z2241 107),(zp false [3,39,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90),Z1360,Z1360⟩,⟨(R Z2485 u128 128),(zp false [5,33,39] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u92 Z607 92),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1756,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨(R u120 Z2671 120),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z981,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨Z2067,(zp false [3,5,18] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z272,(zp true [7,19,47] [] 0 0 (by decide)),Z272,Z272⟩,⟨Z1160,(zp true [19,22,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z404 u88 88),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 Z1448 92),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 51 0 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1838,(zp true [26,47,59] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2801,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),Z2801,Z2801⟩,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1008,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1008,Z1008⟩,⟨Z2155,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,⟨(R u64 Z3270 64),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z329,(zp true [7,22,59] [] 0 0 (by decide)),Z329,Z329⟩,⟨Z1193,(zp true [19,35,38] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨Z500,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z500,Z500⟩,⟨Z1590,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(m.conC 8 (by decide))⟩,⟨⟨Z767,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86),Z767,Z767⟩,⟨Z1876,(zp true [41,47,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u120 Z2867 120),(zp false [17,20,30] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zp true [21,37] [16] 0 0 (by decide)) u86 86) u102 102),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1969,(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),Z1969,Z1969⟩,⟨(R u126 Z2984 126),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z183,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z183,Z183⟩,⟨Z1099,(zp true [14,35,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u43 Z2225 43),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 7 3 (by decide))⟩,⟨⟨Z354,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),Z354,Z354⟩,⟨(R Z1304 u90 90),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 37 1 (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [11,26,35] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1618,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1618,Z1618⟩,⟨Z2648,(zp false [9,30,39] [] 0 0 (by decide)),Z2648,Z2648⟩,(zp true [7,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [22,41] [32] 0 1 (by decide)),Z35,Z35⟩,⟨(R (R Z934 u86 86) u90 90),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2047,(zp false [18,51] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z3052,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1115,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1115,Z1115⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z381,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z381,Z381⟩,⟨(R Z1385 u28 28),(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,9,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u92 Z611 92),(zp true [11,38,59] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1780 u102 102),(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [25,59] [16] 0 0 (by decide)) u90 90),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z986,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z986,Z986⟩,⟨(R u120 Z2083 120),(zp false [3,5,30] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3211,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (zp true [7,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1165,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 20 3 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,14,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u113 Z2521 113),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 53 1 (by decide))⟩,⟨⟨Z696,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1844,(zp true [35,41,47] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨(R Z2811 u56 56),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1025,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1025,Z1025⟩,⟨Z2178,(zp false [3,17,20] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3317,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z333,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z333,Z333⟩,⟨(R Z1197 u88 88),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 29 0 (by decide))⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨Z2575,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩,(m.conC 1 (by decide))⟩,⟨⟨Z775,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86) u102 102),Z775,Z775⟩,⟨Z1884,(R (zp false [3,15] [40] 0 0 (by decide)) u16 16),Z1884,Z1884⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [17,20,53] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z2015,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z2015,Z2015⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z188,(zp true [7,11,59] [] 0 0 (by decide)),Z188,Z188⟩,⟨Z1103,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1103,Z1103⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z360,(zp true [7,38,59] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1315,(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),Z1315,Z1315⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 38 0 (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [11,26,47] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2653 u56 56),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z954,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨Z2051,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),Z2051,Z2051⟩,⟨(R u92 Z3082 92),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,14,26] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1151,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1151,Z1151⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 14 5 (by decide))⟩,⟨⟨Z388,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z388,Z388⟩,⟨(R u92 Z1391 92),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 44 5 (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(zp true [11,41,62] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z992,(zp true [14,19,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u120 Z2094 120),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u64 Z3218 64),(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z308,(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),Z308,Z308⟩,⟨Z1185,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1185,Z1185⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨Z460,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z460,Z460⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 54 3 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2818 120),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z158,(zp true [38,47] [32] 0 1 (by decide)),Z158,Z158⟩,⟨(R u92 Z1035 92),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2202,(zp false [3,17,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(zb 0 3 (by decide))⟩,⟨⟨Z340,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z340,Z340⟩,⟨Z1204,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1204,Z1204⟩,⟨Z2329,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩,(zb 30 5 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,22,26] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u96 Z1603 96),(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 62 3 (by decide))⟩,⟨⟨Z810,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z810,Z810⟩,⟨Z1888,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1888,Z1888⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,(zp true [14,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z905,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z2021,(zp false [17,18] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z192,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z192,Z192⟩,⟨Z1107,(zp true [14,38,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z369,(zp true [7,47,59] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1325,(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90) u102 102),Z1325,Z1325⟩,⟨Z2474,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2474,Z2474⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u92 Z599 92),(zp true [11,35,47] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1731,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z1731,Z1731⟩,⟨(R u120 Z2661 120),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [25,37] [16] 1 0 (by decide)) u90 90) u102 102),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z962,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z2058,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R u92 Z3098 92),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z262,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z262,Z262⟩,⟨Z1155,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1155,Z1155⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨Z397,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z397,Z397⟩,⟨(R u96 (R u92 Z1444 92) 96),(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 47 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z999,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z999,Z999⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z317,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z317,Z317⟩,⟨Z1189,(zp true [19,26,41] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z475,(zp true [11,19,62] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1536,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z1536,Z1536⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z752,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1862,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z1862,Z1862⟩,⟨(R u120 Z2822 120),(zp false [17,18,39] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z164,(zp true [41,59] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1065,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨Z2206,(zp false [3,18,30] [] 0 0 (by decide)),Z2206,Z2206⟩,(m.conC 11 (by decide))⟩,⟨⟨Z346,(zp true [7,26,38] [] 0 0 (by decide)),Z346,Z346⟩,⟨(R (R Z1225 u32 32) u56 56),(zp true [19,41,47] [] 0 0 (by decide)),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨bk45.2.1.2.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u96 Z1607 96),(zp true [22,41,62] [] 0 0 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 63 2 (by decide))⟩,⟨⟨(R u96 Z820 96),(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1939 u102 102),(zp false [3,51] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zp true [19,59] [32] 0 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1965,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1965,Z1965⟩,⟨(R u126 Z2973 126),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z179,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z179,Z179⟩,⟨Z1096,(zp true [14,26,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨Z351,(zp true [7,35,59] [] 0 0 (by decide)),Z351,Z351⟩,⟨(R u93 Z1292 93),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 35 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1612 93),(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zp true [7,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R (R Z931 u86 86) u90 90),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2043,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2043,Z2043⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z218,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z218,Z218⟩,⟨Z1112,(zp true [14,47,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2242,(zp false [3,39,54] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 13 3 (by decide))⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1371,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),Z1371,Z1371⟩,⟨(R Z2486 u128 128),(zp false [5,33,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u92 Z608 92),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1771,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1771,Z1771⟩,⟨(R u120 Z2672 120),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z983,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z2080,(zp false [3,5,20] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zp true [7,19,59] [] 0 0 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1161,(zp true [19,22,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨(R Z405 u88 88),(zp true [11,14,41] [] 0 0 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u96 (R u92 Z1456 92) 96),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 51 2 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1840,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1840,Z1840⟩,⟨Z2807,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z2807,Z2807⟩,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [35,62] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1017 92),(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2175,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z330,(zp true [7,22,62] [] 0 0 (by decide)),Z330,Z330⟩,⟨Z1194,(zp true [19,35,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1591,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 59 4 (by decide))⟩,⟨⟨Z772,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u86 86) u90 90),Z772,Z772⟩,⟨Z1877,(zp true [41,59,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u120 Z2869 120),(zp false [17,20,33] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1996,(R (zp false [9,15] [46] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R u126 Z2989 126),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z185,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z185,Z185⟩,⟨Z1100,(zp true [14,35,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z356,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z356,Z356⟩,⟨Z1312,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1312,Z1312⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 37 2 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (R (zp true [25,35,37] [] 0 0 (by decide)) u90 90) u102 102),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R Z2649 u56 56),(zp false [9,33,39] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z936,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z936,Z936⟩,⟨Z2048,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,⟨(R u64 Z3057 64),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,14,19] [] 0 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1148,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1148,Z1148⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z383,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z383,Z383⟩,⟨(R u92 Z1388 92),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 42 5 (by decide))⟩,⟨⟨Z613,(zp true [11,38,62] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1781,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1781,Z1781⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),Z87,Z87⟩,⟨Z988,(zp true [14,19,26] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u120 Z2085 120),(zp false [3,5,39] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u64 Z3213 64),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1166,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1166,Z1166⟩,⟨Z2294,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,(zb 20 4 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u93 Z1503 93),(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 53 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1847,(zp true [35,41,59] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2812 u56 56),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z141,Z141⟩,⟨(R u92 Z1029 92),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2179,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2179,Z2179⟩,⟨Z3318,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z334,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z334,Z334⟩,⟨(R Z1198 u88 88),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,18,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 29 1 (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 (R u93 Z1600 93) 96),(zp true [22,26,41] [] 0 0 (by decide)),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 7 (by decide))⟩,⟨⟨Z776,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),Z776,Z776⟩,⟨Z1885,(R (zp false [3,15] [46] 0 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [17,20,54] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z894,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z2017,(R (zp false [15,30] [46] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [7,11,62] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1104,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1104,Z1104⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨Z363,(zp true [7,41,47] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1316,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1316,Z1316⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 38 2 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [11,26,59] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2654 u56 56),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z957,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z2053,(R (zp false [23,30] [40] 0 0 (by decide)) u88 88),Z2053,Z2053⟩,⟨(R u92 Z3087 92),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z247,(zp true [7,14,41] [] 0 0 (by decide)),Z247,Z247⟩,⟨Z1152,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1152,Z1152⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨Z390,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z390,Z390⟩,⟨(R u92 Z1394 92),(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [11,47,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1807,(zp true [26,35,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z993,(zp true [14,19,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u120 Z2095 120),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u64 Z3220 64),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z309,(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),Z309,Z309⟩,⟨Z1186,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1186,Z1186⟩,⟨bk45.1.2.2.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z470,(zp true [11,19,38] [] 0 0 (by decide)),Z470,Z470⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2819 120),(zp false [17,18,20] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z159,(zp true [38,59] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R Z1038 u88 88),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2203,(zp false [3,18,20] [] 0 0 (by decide)),Z2203,Z2203⟩,(zb 0 4 (by decide))⟩,⟨⟨Z341,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z341,Z341⟩,⟨Z1213,(zp true [19,38,41] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,22,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u96 Z1604 96),(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 62 4 (by decide))⟩,⟨⟨(R u96 Z811 96),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1889,(zp false [3,30] [40] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2893,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z2893,Z2893⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z906,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z906,Z906⟩,⟨Z2022,(zp false [17,20] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z193,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z193,Z193⟩,⟨Z1108,(zp true [14,38,59] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 11 5 (by decide))⟩,⟨⟨Z372,(zp true [7,47,62] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1326,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),Z1326,Z1326⟩,⟨Z2479,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩,(zb 41 0 (by decide))⟩,⟨⟨Z602,(zp true [11,35,62] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1742,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102),Z1742,Z1742⟩,⟨Z2664,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [25,37] [32] 0 1 (by decide)) u90 90) u102 102),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z969,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨Z2060,(zp false [3,5,6] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R Z3099 u128 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z263,(zp true [7,19,35] [] 0 0 (by decide)),Z263,Z263⟩,⟨Z1157,(zp true [19,22,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z400 u88 88),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1001,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1001,Z1001⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,9,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z320,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),Z320,Z320⟩,⟨Z1190,(zp true [19,26,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk45.1.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z478,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z478,Z478⟩,⟨(R (R (R Z1541 u29 29) u32 32) u62 62),(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (R Z1541 u29 29) u32 32) u62 62)⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 59 0 (by decide))⟩,⟨⟨Z755,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨Z1866,(zp true [38,41,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2823 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z172,(zp true [41,62] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R Z1068 u29 29),(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z347,(zp true [7,26,41] [] 0 0 (by decide)),Z347,Z347⟩,⟨(R (R Z1226 u32 32) u56 56),(zp true [19,41,59] [] 0 0 (by decide)),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 34 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 Z1608 96),(zp true [22,47,59] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 63 5 (by decide))⟩,⟨⟨Z821,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨Z1956,(zp false [5,17] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1966,(zp false [5,30] [40] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u126 Z2978 126),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z180,(zp true [7,11,14] [] 0 0 (by decide)),Z180,Z180⟩,⟨Z1097,(zp true [14,26,59] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z352,(zp true [7,35,62] [] 0 0 (by decide)),Z352,Z352⟩,⟨(R u93 Z1293 93),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 35 3 (by decide))⟩,⟨⟨Z559,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z559,Z559⟩,⟨(R u93 Z1613 93),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2626,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,(R (zp true [7,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [22,35] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z932 u86 86),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2044,(zp false [17,51] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1113,(zp true [14,59,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1383 u28 28),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,39,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 42 0 (by decide))⟩,⟨⟨Z609,(zp true [11,38,41] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1772,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨(R u120 Z2673 120),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z984,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z984,Z984⟩,⟨(R u120 Z2081 120),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [7,19,62] [] 0 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1162,(zp true [19,22,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 20 1 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,14,47] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u96 (R u92 Z1457 92) 96),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 51 4 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1841,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1841,Z1841⟩,⟨(R Z2809 u56 56),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u92 Z1023 92),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2176,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z331,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z331,Z331⟩,⟨(R Z1195 u88 88),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨bk109.1.2.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 26 4 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1592,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 59 5 (by decide))⟩,⟨⟨Z773,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z773,Z773⟩,⟨Z1879,(zp true [47,59,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2872 120),(zp false [17,20,39] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [21,37] [32] 0 0 (by decide)) u86 86) u102 102),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z2003,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z2003,Z2003⟩,⟨(R Z2996 u90 90),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z186,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),Z186,Z186⟩,⟨Z1101,(zp true [14,35,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨Z357,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),Z357,Z357⟩,⟨Z1313,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1313,Z1313⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 37 3 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [11,26,38] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128)⟩,⟨(R Z2650 u56 56),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zp true [7,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [22,59] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z941,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z941,Z941⟩,⟨Z2049,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u64 Z3063 64),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1149,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1149,Z1149⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z384,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z384,Z384⟩,⟨(R u92 Z1389 92),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 44 1 (by decide))⟩,⟨⟨Z618,(zp true [11,41,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R Z1782 u102 102),(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨Z88,(R (zp true [25,59] [32] 0 0 (by decide)) u90 90),Z88,Z88⟩,⟨Z989,(zp true [14,19,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u120 Z2092 120),(zp false [3,5,51] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u64 Z3215 64),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (zp true [7,21,35] [] 0 0 (by decide)) u86 86),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1167,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨Z455,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z455,Z455⟩,⟨(R u93 Z1509 93),(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 54 0 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),Z724,Z724⟩,⟨Z1849,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z1849,Z1849⟩,⟨(R u120 Z2815 120),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩,⟨⟨⟨Z146,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z146,Z146⟩,⟨(R u92 Z1030 92),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2197,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2197,Z2197⟩,⟨Z3320,(zp false [30,33,39] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z335,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z335,Z335⟩,⟨(R Z1199 u88 88),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk109.1.2.1.1.2,(zp false [5,18,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 29 2 (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 62 0 (by decide))⟩,⟨⟨Z808,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z808,Z808⟩,⟨Z1886,(zp false [3,17] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(zp false [17,20,57] [] 0 0 (by decide)),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z898,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z898,Z898⟩,⟨Z2018,(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z190,Z190⟩,⟨Z1105,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1105,Z1105⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z365,(zp true [7,41,59] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1317,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1317,Z1317⟩,⟨Z2435,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 38 3 (by decide))⟩,⟨⟨Z596,(zp true [11,26,62] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 Z2659 120),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zp true [7,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z958,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z2054,(R (zp false [23,30] [46] 0 0 (by decide)) u88 88),Z2054,Z2054⟩,⟨(R u92 Z3093 92),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z249,(zp true [7,14,59] [] 0 0 (by decide)),Z249,Z249⟩,⟨Z1153,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1153,Z1153⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z392,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z392,Z392⟩,⟨(R u92 Z1395 92),(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 47 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,47,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,38] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z995,(zp true [14,19,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R Z2097 u102 102),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3237,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z310,(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),Z310,Z310⟩,⟨Z1187,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1187,Z1187⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z471,(zp true [11,19,41] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨bk113.1.2.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 54 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1858,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1858,Z1858⟩,⟨(R u120 Z2820 120),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z160,(zp true [38,62] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R Z1063 u29 29),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2204,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2204,Z2204⟩,(zb 0 5 (by decide))⟩,⟨⟨Z343,(zp true [7,26,35] [] 0 0 (by decide)),Z343,Z343⟩,⟨(R (R Z1223 u32 32) u56 56),(zp true [19,38,59] [] 0 0 (by decide)),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨bk45.2.2.1.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,22,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u96 Z1605 96),(zp true [22,41,47] [] 0 0 (by decide)),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 62 5 (by decide))⟩,⟨⟨Z812,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),Z812,Z812⟩,⟨bk45.1.1.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z907,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z2026,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2026,Z2026⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z194,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z194,Z194⟩,⟨Z1109,(zp true [14,41,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R Z374 u16 16),(zp true [7,59,62] [] 0 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1327,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),Z1327,Z1327⟩,⟨(R Z2482 u128 128),(zp false [5,30,33] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u92 Z603 92),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1743,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u102 102),Z1743,Z1743⟩,⟨(R u120 Z2666 120),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zp true [11,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z979,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z2062,(zp false [3,5,9] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z266,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z266,Z266⟩,⟨Z1158,(zp true [19,22,35] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,9,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z402 u88 88),(zp true [11,14,26] [] 0 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1833,(zp true [26,41,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1002,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1002,Z1002⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z323,(zp true [7,22,41] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1191,(zp true [19,26,62] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 24 4 (by decide))⟩,⟨⟨Z484,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z484,Z484⟩,⟨Z1572,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1572,Z1572⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 59 1 (by decide))⟩,⟨⟨Z758,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨Z1870,(zp true [38,59,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2833,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2833,Z2833⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z176,(zp true [47,59] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R u93 Z1082 93),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,18,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z348,(zp true [7,26,59] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1254,(zp true [19,41,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 34 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1609 93),(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zp true [7,11] [32] 0 1 (by decide))⟩,⟨⟨(R u96 Z822 96),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1959,(zp false [5,17] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨(R Z2942 u125 125),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
