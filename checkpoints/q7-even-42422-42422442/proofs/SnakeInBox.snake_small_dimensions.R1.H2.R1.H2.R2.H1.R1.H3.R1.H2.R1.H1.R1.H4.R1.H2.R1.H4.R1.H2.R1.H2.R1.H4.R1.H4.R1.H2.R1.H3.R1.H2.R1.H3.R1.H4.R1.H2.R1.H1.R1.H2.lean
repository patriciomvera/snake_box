import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s28016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 319523) (lf 6715389545532692463640) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665754) (lf 8855392020763685584954) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709957996704) (lf 87970460172302) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 110512261111943) (lf 1080971122617221136) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 918821190502875166) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 116008409333780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789388489) (lf 936838893184614436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175854089) (lf 107214866989114) (lf 26939175854089) (lf 26939175854089)) (node (lf 25841409253391) (lf 8855392010868080934952) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1004417078864248894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16174948529) (lf 855774093315112996) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282224791) (lf 7379481334988652527632) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 8265060175009817395246) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 6493920523659648335884) (lf 974919) (lf 974919)) (node (lf 3522833) (lf 97860561862706) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 1008889885857579032) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 173726931304500) (lf 8855365009061525962828) (lf 173726931304500) (lf 173726931304500)) (node (lf 1990891) (lf 7674647253467540111374) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 107212987334686) (lf 11476770955) (lf 11476770955)) (node (lf 58827831861259) (lf 8855446048566051340318) (lf 58827831861259) (lf 58827831861259)) (node (lf 57729259970569) (lf 1004396186398179364) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1071950180540858410) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417992841) (lf 1080980471888609364) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524477583) (lf 1080958476085526572) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 936836692550746120) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 792724797909237798) (lf 2007253) (lf 2007253))) (node (node (lf 972865490711117960) (lf 7822239221555506102288) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 64325255864371) (lf 100064014286900) (lf 64325255864371) (lf 64325255864371)) (node (lf 1630359) (lf 7010501415318493364236) (lf 1630359) (lf 1630359)) (node (lf 3178789) (lf 134148203708472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 7822347312344609701912) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325103) (lf 950352988990685192) (lf 12819325103) (lf 12819325103)) (node (lf 1876133) (lf 87970862792724) (lf 1876133) (lf 1876133))) (node (node (lf 11611021453) (lf 878301994438541356) (lf 11611021453) (lf 11611021453)) (node (lf 1053944579064422538) (lf 7822203205952626606120) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560226109437932765320) (lf 116009617293350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574799) (lf 6272640672762163413028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850316) (lf 684626316653428752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 900814491930394668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 7010528434717234380808) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523833403) (lf 792726996664057898) (lf 8523833403) (lf 8523833403))) (node (node (lf 87971266199692) (lf 8265060158517142978576) (lf 87971266199692) (lf 87971266199692)) (node (lf 64324987297813) (lf 1080977167783411764) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 7674611223571009454092) (lf 761931) (lf 761931)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 756691607272882206) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441952) (lf 1004384090293698574) (lf 1441952) (lf 1441952)) (node (lf 15503777959) (lf 801722101290909716) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 116561319460916) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390243469) (lf 819747499614322728) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 122607358115888) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 792723698397610020) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268876933) (lf 7527028265980833103888) (lf 10268876933) (lf 10268876933)) (node (lf 11216124826914795094032) (lf 954858784151732270) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 855758700152324104) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 1071950177185005610) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 7600770210677578252312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1107989974220062870) (lf 918834387998048310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126021966727823514) (lf 1071933684510556172) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 8264916047727113371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911211163) (lf 1080966173606936634) (lf 105015911211163) (lf 105015911211163)) (node (lf 827427) (lf 738668408241160206) (lf 827427) (lf 827427))) (node (node (lf 6198790635083801870468) (lf 107212584681496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 1080950779504132126) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 116009886548010) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 792724804620124198) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361882121) (lf 1008916280780783688) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810447) (lf 1080956278002286632) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 6272523563778688778248) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 1071946878650122276) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 8855220860888101011472) (lf 31337759285257) (lf 31337759285257)) (node (lf 92487031301390908245950482) (lf 8265069182209072152622) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777875) (lf 8781316788803793485836) (lf 1777875) (lf 1777875)) (node (lf 3375385) (lf 855781789896507442) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 819738703521300504) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 8855446073854818779212) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1071934784022183950) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 918841536971112478) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 6715389554328785485864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 122606552809508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175161517) (lf 97867272749106) (lf 16175161517) (lf 16175161517))) (node (node (lf 114910844559503) (lf 131954482593904) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403519221903) (lf 8264961094718503436332) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412305) (lf 738665109437841416) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023607) (lf 801731996895559718) (lf 2023607) (lf 2023607))) (node (node (lf 1269907) (lf 7822257235954015617040) (lf 1269907) (lf 1269907)) (node (lf 29140480991253) (lf 1080966172666970164) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 8781388846397831544844) (lf 6510288981) (lf 6510288981)) (node (lf 3309861) (lf 1071961172301299772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531660455) (lf 8265096191712208519192) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12819226783) (lf 950367282642059272) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 6567779561946705330196) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 1008913530458210348) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131661) (lf 819747494782468136) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 950357389318963242) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567834670) (lf 7010510435711887654948) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422724115) (lf 711647909451644944) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 8855364991469339918380) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 792708305234821128) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315707) (lf 7674638261661448142890) (lf 16846315707) (lf 16846315707))) (node (node (lf 10738630796) (lf 8265096187314162008080) (lf 10738630796) (lf 10738630796)) (node (lf 31339772796951) (lf 116556688949300) (lf 31339772796951) (lf 31339772796951)) (node (lf 614427) (lf 6567833600744187363340) (lf 614427) (lf 614427)) (lf 3244337))) (node (node (node (lf 40133315338245) (lf 3178881) (lf 40133315338245) (lf 40133315338245)) (node (lf 26940786647049) (lf 7379472335485979164702) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 950352989393338382) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 81367887446036) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113811198697611) (lf 878304194132918326) (lf 113811198697611) (lf 113811198697611)) (node (lf 792728653582860428) (lf 7527172394363048755240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432133) (lf 1004417077924724784) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913457) (lf 9002803831672416895012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 8855193839290336739344) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 6863008546213539004462) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327135043605) (lf 1071931485487333384) (lf 64327135043605) (lf 64327135043605)) (node (lf 3285391) (lf 801737494453698608) (lf 3285391) (lf 3285391))) (node (node (lf 10805829785) (lf 6420223625954293252120) (lf 10805829785) (lf 10805829785)) (node (lf 31339638497305) (lf 954863185017077814) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 1044912086343712780) (lf 794719) (lf 794719)) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 6715398552731947221016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855786745484361882) (lf 8855355999663247949896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106994141370981130044981282) (lf 747675607495917582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 954870333587488792) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 792726454291169416) (lf 8855256897381701435422) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512007) (lf 122607493185586) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 1071947981517602854) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82209907429028706310520840) (lf 1008918479804039244) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 61027123585039) (lf 8264925065921484406828) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 7674476113383164837896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 900799095143563280) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 102266796662930) (lf 954858786970566702) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777815) (lf 87970325954572) (lf 1777815) (lf 1777815)) (node (lf 3490073) (lf 1098976173398392882) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 7600959361861928157208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 1008919574685155406) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852564549) (lf 1044913185855340558) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 1080971123556745246) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 8264916056523206393896) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147913) (lf 950373881590972452) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974477) (lf 127554087092280) (lf 1974477) (lf 1974477))) (node (node (lf 114909770817677) (lf 6420151563962208682000) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015105904783) (lf 7822257251347178405932) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388905489) (lf 8560027915313891016712) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443580633) (lf 855775192826740774) (lf 16443580633) (lf 16443580633))) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 33538930286613) (lf 1008916274136809524) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288921) (lf 747674507984289804) (lf 6510288921) (lf 6510288921)) (node (lf 3227943) (lf 1071964470836232252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 1080947481909264408) (lf 1384489) (lf 1384489)) (node (lf 105015642808479) (lf 950349690724188172) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040927463) (lf 9002749779680795328532) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204103) (lf 900827139535339566) (lf 17043571204103) (lf 17043571204103)) (node (lf 33538393350181) (lf 927833887449972776) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 950363986388828202) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 6567806592340562624548) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 8264852992934283558928) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 8855446056262632734764) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178546321) (lf 801715504221143048) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800687) (lf 801734196187250730) (lf 8523800687) (lf 8523800687))) (node (node (lf 10551960982613777399822) (lf 1008885489824694288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 93696104730989123407757334) (lf 7379535399074901999670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 7231916387398939181068) (lf 2056415) (lf 2056415)) (lf 3277107))) (node (node (node (lf 40134926082057) (lf 878294295977984016) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 774706005782396958) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734143692805) (lf 116008006680590) (lf 46734143692805) (lf 46734143692805)) (node (lf 13282160193960214593576) (lf 855765297222090772) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842263877932630150) (lf 1080971125167358006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 900812292907139112) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 116011227922488) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161841) (lf 8781451909986754379812) (lf 7584161841) (lf 7584161841))) (node (node (lf 2080563207) (lf 6862963493724590800912) (lf 2080563207) (lf 2080563207)) (node (lf 97318390276241) (lf 8264979110216524578862) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974708232082422267924) (lf 8560226073697495678984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293449) (lf 1044931877552980016) (lf 3293449) (lf 3293449))) (node (node (lf 10805829785) (lf 7379454317788934766616) (lf 10805829785) (lf 10805829785)) (node (lf 1405154423310975000) (lf 7600959380553625829434) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1843423) (lf 8781505939988143390732) (lf 1843423) (lf 1843423)) (lf 3244351)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 783709906502271000) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126002723126591642) (lf 954873080621727816) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876163) (lf 7010528438015769264142) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 2885787659) (lf 2885787659)) (node (lf 1044931881915957384) (lf 8855337962174994251806) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486430125394151096454) (lf 116012436684880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958123) (lf 93469226270762) (lf 1958123) (lf 1958123))) (node (node (lf 79724190736521) (lf 1008919579315667022) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015240155307) (lf 900814488306352172) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523156041) (lf 7674512142180183867400) (lf 44535523156041) (lf 44535523156041)) (node (lf 1675403389523623988) (lf 7010528451209908797478) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 720660063086346376) (lf 1008885487811067920) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1089973376620322962) (lf 837769590141796404) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827015) (lf 6493992581253686394892) (lf 1827015) (lf 1827015)) (node (lf 3440927) (lf 104457765879864) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 900803496814116888) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672799) (lf 1080987064327864416) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241477) (lf 7674728318260832927758) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940491) (lf 107213658423336) (lf 9731940491) (lf 9731940491)) (node (lf 837765199746654346) (lf 6862972514117985091624) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595131529) (lf 950352991003951142) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876141) (lf 130852622024764) (lf 1876141) (lf 1876141))) (node (node (lf 114910844559497) (lf 7600743184681767469072) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458746023) (lf 7527172396562072010796) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192777) (lf 7674593206973476683784) (lf 62128917192777) (lf 62128917192777)) (node (lf 135256306680024) (lf 1071947978161750054) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10805797013) (lf 8855337954478412857360) (lf 10805797013) (lf 10805797013)) (node (lf 64325255864341) (lf 1008918473160097844) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 765688906225369100) (lf 15101272265) (lf 15101272265)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 6862945487022662680606) (lf 57727112241189) (lf 57727112241189)) (node (lf 1556656) (lf 950356287794053132) (lf 1556656) (lf 1556656)) (node (lf 16577847527) (lf 7010528441314304147476) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 1080971124630487086) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292621) (lf 92367432876072) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1044951123436044330) (lf 1679437) (lf 1679437)) (node (lf 131407143362735) (lf 7674611236765148987428) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695639569) (lf 837765192095268910) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906933904) (lf 855758700152291336) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 25770836080) (lf 855777391849996330) (lf 25770836080) (lf 25770836080))) (node (node (lf 105014166282383) (lf 6420178589958019465240) (lf 105014166282383) (lf 105014166282383)) (node (lf 855784546461073558) (lf 8855337975369133785142) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 9002803818478277361676) (lf 1728667) (lf 1728667)) (lf 3506487))) (node (node (node (lf 79791760605869320014209028) (lf 878304191582781456) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 8264925058224903012382) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 950349691261059092) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 792723705108496420) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 927848738104918074) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 918826691416653864) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197556295) (lf 116012436029500) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 936838887815708708) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282175639) (lf 8855211853688846254096) (lf 12282175639) (lf 12282175639)) (node (lf 11879653521) (lf 8265042160611307880494) (lf 11879653521) (lf 11879653521)) (node (lf 1098997070630109332) (lf 7674485122781442850828) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293455) (lf 1044931877553012784) (lf 3293455) (lf 3293455))) (node (node (lf 15100813465) (lf 8855193843688383250456) (lf 15100813465) (lf 15100813465)) (node (lf 33539064487979) (lf 7822338323837052616762) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321745) (lf 747685508603494414) (lf 6510321745) (lf 6510321745)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 352291) (lf 6862963498122637312024) (lf 352291) (lf 352291)) (node (lf 94905178124558541550600218) (lf 954865384040333370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 855771899660582926) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 107212048416784) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824393) (lf 927828389891833886) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 122605479100436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 1044925284241702948) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898505) (lf 918844288233209928) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049810471) (lf 954855488435683368) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 1004417079266902084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789224625) (lf 882795691481989156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159239) (lf 7527055287578597376016) (lf 12282159239) (lf 12282159239)) (node (lf 32439284441139) (lf 8855355985369596788782) (lf 32439284441139) (lf 32439284441139)) (node (lf 581655) (lf 666609714691473420) (lf 581655) (lf 581655)) (node (lf 3358995) (lf 936846584397103154) (lf 3358995) (lf 3358995)))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 125355601207428) (lf 1080947480969248792) (lf 125355601207428) (lf 125355601207428)) (node (lf 173726931304492) (lf 8265096220299510841420) (lf 173726931304492) (lf 173726931304492)) (node (lf 1925315) (lf 8781451897892126474254) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 878301993499017246) (lf 13624254603) (lf 13624254603)) (node (lf 90067113590792198824411146) (lf 1008893186406088734) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 950356289404665892) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 1098971778305130538) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015049) (lf 116561319805012) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221927) (lf 94566456131628) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434569) (lf 6125057697579801018376) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 7674638259462424887334) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 918836583665713204) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023575) (lf 7231862344203410636812) (lf 2023575) (lf 2023575)) (node (lf 3195173) (lf 936853181466918968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 8265069170114444247064) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819325087) (lf 1004399483054063624) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 87970862825492) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758505101) (lf 878304193461829676) (lf 13758505101) (lf 13758505101)) (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 122606687060006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574767) (lf 6494001601647080685604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850312) (lf 6198817656675055681552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8781442908838841073806) (lf 8265060173910305767468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595533) (lf 7231889363602151653384) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056435) (lf 792726996932493354) (lf 2056435) (lf 2056435))) (node (node (lf 10738679956) (lf 8855355968876922372112) (lf 10738679956) (lf 10738679956)) (node (lf 1499191) (lf 113258154016820) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 8560054939110678544396) (lf 1007709) (lf 1007709)) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 774706000816341022) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 87970460360718) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 801722101559345172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 123158389325876) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686309) (lf 8264979106917989695528) (lf 11879686309) (lf 11879686309)) (node (lf 14027432139) (lf 116010288382000) (lf 14027432139) (lf 14027432139)) (node (lf 1076488969238724782) (lf 7010555471708161441828) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295441557) (lf 7600815242275805528080) (lf 14295441557) (lf 14295441557)) (node (lf 11216124826914660876304) (lf 1008901980485484590) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1990867) (lf 882780298319200264) (lf 1990867) (lf 1990867)) (node (lf 3195139) (lf 1098971775351881770) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104910) (lf 7822131139562495524888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 31339772813353) (lf 8855364996966898057270) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 855760899175579660) (lf 6510321749) (lf 6510321749)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 8855211858086892765208) (lf 55528894308389) (lf 55528894308389)) (node (lf 138001528610987) (lf 7600977402648716738632) (lf 138001528610987) (lf 138001528610987)) (node (lf 876647) (lf 7010501416418004992014) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 878301993096364056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 86869874737182) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 122606956314666) (lf 5302198343) (lf 5302198343)) (node (lf 16175145129) (lf 91270202982438) (lf 16175145129) (lf 16175145129))) (node (node (lf 44533509398541) (lf 109964250038344) (lf 44533509398541) (lf 44533509398541)) (node (lf 34637770711055) (lf 783720896652492844) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 6493884492663606050824) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 1098968476816998436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 783705508455759888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92487031319405306755432466) (lf 927837189206294574) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827033) (lf 738678309214519308) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 882803388063383602) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 8264979098121896673304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148511) (lf 8855392031758801862734) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852597349) (lf 855761998687207438) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 927848736225869854) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 6862963506918730334248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485861384) (lf 116009483075620) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925325) (lf 97867272781874) (lf 1925325) (lf 1925325))) (node (node (lf 88520417976457) (lf 5829855753602429288464) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015105904807) (lf 8855256905078282829868) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434513) (lf 738665109706276872) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 91263492096038) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 8264979093723850162192) (lf 1269899) (lf 1269899)) (node (lf 64324987412517) (lf 102263037575220) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 9002749775282748817420) (lf 5973385289) (lf 5973385289)) (node (lf 3326245) (lf 1098982770468175932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 8855392002071987912728) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 105015911309487) (lf 950373879711924232) (lf 105015911309487) (lf 105015911309487)) (node (lf 7449944167) (lf 738671706507608084) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 1080971124496269356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124898341) (lf 837761893560385576) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 116009885696042) (lf 5302231115) (lf 5302231115)) (node (lf 110620845065368920025317422) (lf 7674593222366639472676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 82814444134824463330082835) (lf 6715326490739862650896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189365801) (lf 8265096202707324796972) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353743) (lf 7231916385199915925512) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846250171) (lf 8560081977201117233194) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 8855391997673941401616) (lf 1302559) (lf 1302559)) (node (lf 34638441930791) (lf 1080987063388209204) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007643) (lf 792710503989641228) (lf 1007643) (lf 1007643)) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3342721) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 7822194193255813709854) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 1004396184921784334) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 936830091722686484) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198697607) (lf 918841538581725238) (lf 113811198697607) (lf 113811198697607)) (node (lf 1433647) (lf 7822320299542938452008) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1044957720908464176) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211025) (lf 801730897383931940) (lf 7584211025) (lf 7584211025))) (node (node (lf 2080579607) (lf 756683910691487760) (lf 2080579607) (lf 2080579607)) (node (lf 11879702673) (lf 8264961095818015064110) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632900) (lf 7674701293364533772296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326211) (lf 801737494722134064) (lf 3326211) (lf 3326211))) (node (node (lf 10805829777) (lf 756688303771942936) (lf 10805829777) (lf 10805829777)) (node (lf 11511025036863824265240) (lf 8855446061760190873654) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778319) (lf 1071933684510588940) (lf 778319) (lf 778319)) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 7379481339386699038744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126004372998078634) (lf 8265069196502723313736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892581) (lf 7674593210272011567118) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 1008913529116033048) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044931881915957412) (lf 8264979101420431556638) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503843527) (lf 14966587448) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 792727003643379754) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750796) (lf 1080976073842098252) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91276186993368266130636814) (lf 783720901618548780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092566125265038) (lf 8781280757807751200776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 8781587017975575740452) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 918813493921480720) (lf 88520954929289) (lf 88520954929289)) (node (lf 133053390700723) (lf 8855446057362144362542) (lf 133053390700723) (lf 133053390700723)) (node (lf 1728711) (lf 936836692819181580) (lf 1728711) (lf 1728711)) (node (lf 3522841) (lf 7674701316454277955634) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 7822320290746845429784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705567) (lf 1080977168723214414) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564517) (lf 1071934784022216718) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 107212987940894) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 8855211866882985787432) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107132035269) (lf 1004417077119418404) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974445) (lf 134151156957240) (lf 1974445) (lf 1974445))) (node (node (lf 114910844559501) (lf 684626311687372816) (lf 114910844559501) (lf 114910844559501)) (node (lf 131404458746027) (lf 8264979109117012951084) (lf 131404458746027) (lf 131404458746027)) (node (lf 62128917192781) (lf 6494001586253917896712) (lf 62128917192781) (lf 62128917192781)) (node (lf 135256306680024) (lf 882796790993616934) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12550660251) (lf 7600959357463881646096) (lf 12550660251) (lf 12550660251)) (node (lf 64325524332597) (lf 1080973869248479284) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973286937) (lf 7674593209172499939340) (lf 5973286937) (lf 5973286937)) (node (lf 3260711) (lf 1044949469739221052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 6346436652957855711262) (lf 26940786663461) (lf 26940786663461)) (node (lf 860289795624386718) (lf 1004392886252634124) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577798375) (lf 6494001592850987663380) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 918841538044854318) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941055082509) (lf 954855485616848936) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 950367284923760682) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058063) (lf 765702100364902436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 8855148803294062952464) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688721) (lf 1008900882987483180) (lf 62125695688721) (lf 62125695688721)) (node (lf 8265082710607389065360) (lf 801715504489578504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735103) (lf 7010564482205951082538) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777367054) (lf 1080943083862753296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015642841255) (lf 7822257256844736544822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 7674638245168773726220) (lf 1826971) (lf 1826971)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 878297594512916496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 783713200071098398) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 950363984509779982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145191) (lf 1098959680723976212) (lf 16175145191) (lf 16175145191))) (node (node (lf 7600842271574581174410) (lf 107214598553654) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026184060971) (lf 7822338313941447966760) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 122608297689144) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 9002812838871671652388) (lf 7583965233) (lf 7583965233))) (node (node (lf 3691241495) (lf 7379472327789397770256) (lf 3691241495) (lf 3691241495)) (node (lf 11879686289) (lf 8855274920576303972398) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 8781587002582412951560) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178765) (lf 855780690384879664) (lf 3178765) (lf 3178765))) (node (node (lf 10805829777) (lf 7527028270378879615000) (lf 10805829777) (lf 10805829777)) (node (lf 1531963) (lf 8265042167208377647162) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 8781587004781436207116) (lf 1827023) (lf 1827023)) (lf 3277119)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 125905424130181) (lf 900803493190074392) (lf 125905424130181) (lf 125905424130181)) (node (lf 33539064504365) (lf 8855446071655795523656) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 792711603769704462) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 107212585287704) (lf 2885804043) (lf 2885804043)) (node (lf 1044931881915941000) (lf 7822338308443889827870) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1646665) (lf 122609506451536) (lf 1646665) (lf 1646665)) (node (lf 2056427) (lf 882798996190953514) (lf 2056427) (lf 2056427))) (node (node (lf 88520417992845) (lf 1080977173353726030) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318524510351) (lf 918828887084269612) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 792721504474628104) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007283) (lf 7674611237864660615206) (lf 2007283) (lf 2007283))) (node (node (lf 972865490711134356) (lf 1080943082922737680) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33538930286643) (lf 918834384642424884) (lf 33538930286643) (lf 33538930286643)) (node (lf 2023647) (lf 6567779557548658819084) (lf 2023647) (lf 2023647)) (node (lf 3473695) (lf 114354578489400) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707719) (lf 7822338305145354944536) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216607263) (lf 122606285029384) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241445) (lf 8781587005880947834894) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 1008913530189774888) (lf 11610988683) (lf 11610988683)) (node (lf 1053944579064430763) (lf 7379481348182792060968) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107132035209) (lf 1004396186532397094) (lf 128107132035209) (lf 128107132035209)) (node (lf 1679533) (lf 134151156957244) (lf 1679533) (lf 1679533))) (node (node (lf 114910844690577) (lf 7822104113566684741648) (lf 114910844690577) (lf 114910844690577)) (node (lf 131403384938639) (lf 7822320301741961707564) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 8560036922513145774088) (lf 53331750363153) (lf 53331750363153)) (node (lf 16510681304) (lf 7674701309857208188966) (lf 16510681304) (lf 16510681304))) (node (node (lf 10805797005) (lf 900799098767605776) (lf 10805797005) (lf 10805797005)) (node (lf 33538661720085) (lf 1080976068271767604) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843417) (lf 765688906493804556) (lf 1843417) (lf 1843417)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 7379454321087469649950) (lf 31339370061863) (lf 31339370061863)) (node (lf 1556640) (lf 1004399483322499084) (lf 1556640) (lf 1556640)) (node (lf 16040911047) (lf 6567833605142233874452) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 107214061682734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686315) (lf 6863008542915004121128) (lf 11879686315) (lf 11879686315)) (node (lf 100344237589254090412032012) (lf 1071972721200316458) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796814) (lf 8560054952304818077732) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182836929063844724740) (lf 756683905725431824) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215841098488869093392) (lf 900815587817979950) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609772716176) (lf 936823494652919816) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 25770836064) (lf 882798990016872490) (lf 25770836064) (lf 25770836064))) (node (node (lf 105014032031887) (lf 711652307498156056) (lf 105014032031887) (lf 105014032031887)) (node (lf 1107989974220161190) (lf 900819989488533558) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 801717703512834060) (lf 2056395) (lf 2056395)) (lf 3178809))) (node (node (node (lf 84122371432583) (lf 918841536031588368) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678565896) (lf 819741997224329246) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713432342661) (lf 1004392886789505044) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257833) (lf 801730904363253796) (lf 15638257833) (lf 15638257833))) (node (node (lf 9346855575561) (lf 954870335869190202) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123601455) (lf 8265069178910537269288) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 122609505796156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194289) (lf 1044925280483213348) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546515) (lf 774698309201002512) (lf 10671546515) (lf 10671546515)) (node (lf 16174686377) (lf 900815591442022446) (lf 16174686377) (lf 16174686377)) (node (lf 1098995421161226388) (lf 8781289767206029213708) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375377) (lf 1071953475719888944) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 756688308737998872) (lf 1319057) (lf 1319057)) (node (lf 33539064487963) (lf 8265069188806141919290) (lf 33539064487963) (lf 33539064487963)) (node (lf 12986944728738600517712) (lf 792721504877281294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 417827) (lf 7379472332187444281368) (lf 417827) (lf 417827)) (node (lf 94905178124557991190806554) (lf 8855446063959214129210) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876645) (lf 936836692953399310) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 878288798956634136) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 954849988058710046) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 116009483894820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 1098968479770247204) (lf 15638241449) (lf 15638241449))) (node (node (lf 44533509398543) (lf 927851487487967304) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637770743823) (lf 8855446054063609479208) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300559) (lf 1071979320820219984) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367650955440) (lf 936838887815741476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6715326495144419672198) (lf 7822203192758487072784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 92484965266054652776169490) (lf 918829989951537198) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974871) (lf 7010429357724455305228) (lf 974871) (lf 974871)) (node (lf 3178773) (lf 1071954575231483954) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 83571339853848) (lf 125355869642884) (lf 125355869642884)) (node (lf 173726931255340) (lf 8855392030659290234956) (lf 173726931255340) (lf 173726931255340)) (node (lf 1990851) (lf 78069352562702) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 878304192522305566) (lf 10403045515) (lf 10403045515)) (node (lf 90068884532267570048622626) (lf 6420241649148895789096) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877828) (lf 1004399484933111844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 96767761154096) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 1080987068958376032) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015240155279) (lf 6863008545114027376684) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523123217) (lf 6272631650169745866760) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023667) (lf 8560081975002093977638) (lf 2023667) (lf 2023667))) (node (node (lf 3959676955) (lf 8855256889685120040976) (lf 3959676955) (lf 3959676955)) (node (lf 33538661834773) (lf 954865381221548084) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002143725928598) (lf 7674584201973245181964) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227941) (lf 1044949469739221048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 8855364980474223640600) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292335) (lf 122604673761288) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 1098966279941685268) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 1008900880973791267) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131685) (lf 8855220874082240544808) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 950356289807319082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 747687701855387684) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252833928) (lf 6346391609265000529936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715618958) (lf 8855355984270085161004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 7674611221371986198536) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056427) (lf 7010555475006696325162) (lf 2056427) (lf 2056427))) (node (node (lf 10738679948) (lf 8265069165716397735952) (lf 10738679948) (lf 10738679948)) (node (lf 34638441930803) (lf 1008922871206674484) (lf 34638441930803) (lf 34638441930803)) (node (lf 761883) (lf 8781415867995595816972) (lf 761883) (lf 761883)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 6715389548831227346974) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 122606285078542) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 7674647256766074994708) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 131954482479156) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686285) (lf 8855274917277769089064) (lf 11879686285) (lf 11879686285)) (node (lf 13758980293) (lf 122607358148656) (lf 13758980293) (lf 13758980293)) (node (lf 1974385) (lf 7674638258362913259556) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 7822176171160722800656) (lf 14295408773) (lf 14295408773)) (node (lf 11879702701) (lf 1080959575597154350) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 936823494652952584) (lf 1728659) (lf 1728659)) (node (lf 3219847) (lf 7674701312056231444522) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843072142) (lf 8855148807692109463576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 31339772813337) (lf 927841587252805686) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 882782497342455820) (lf 6510321741) (lf 6510321741)) (lf 3178813)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 774702707247513624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102816351084699) (lf 7822338331533634011208) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 7674584203072756809742) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 878304192119652376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 6863008537417445982238) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 116010289201200) (lf 13893181639) (lf 13893181639)) (node (lf 132506789159081) (lf 91270203015206) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44533509398537) (lf 927853686511222860) (lf 44533509398537) (lf 44533509398537)) (node (lf 61027123585063) (lf 6862972516317008347180) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 630578718649188360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 8560145024297365651492) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 819734300642934800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816619585683) (lf 8265096203806836424750) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 765699906978791436) (lf 1777863) (lf 1777863)) (node (lf 3424537) (lf 936846584397135922) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 8855274908481676066840) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705591) (lf 954876379156611150) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 882783596854083598) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 954870333990141982) (lf 13624500363) (lf 13624500363)) (node (lf 102816082665643) (lf 7379472340983537303592) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 122606552842276) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925293) (lf 1098976176351641650) (lf 1925293) (lf 1925293))) (node (node (lf 97316510998665) (lf 6198790635077291409424) (lf 97316510998665) (lf 97316510998665)) (node (lf 96218744414351) (lf 819749698637578284) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 7010501413119470108680) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 936839987327336486) (lf 16577781943) (lf 16577781943))) (node (node (lf 1532059) (lf 8855274904083629555728) (lf 1532059) (lf 1532059)) (node (lf 64324987412501) (lf 918844280247222324) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 6272640659568023879692) (lf 5973385241) (lf 5973385241)) (node (lf 3162407) (lf 936856480001851452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999046) (lf 954846692342661144) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 105015911309471) (lf 1004417075240370184) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047274535) (lf 738671706776043540) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 107214061076526) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 900812289283096616) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 116009885728810) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332567638062) (lf 8560036937906308562980) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 7379409277394614468624) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 8855392013067104190508) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595473) (lf 7674638242969750470664) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056437) (lf 8781442906086034505770) (lf 2056437) (lf 2056437))) (node (node (lf 10551960965571011592206) (lf 954842294296150032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638307680295) (lf 123153758814260) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 792710504258076684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195187))) (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 8264916051025648255006) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 950356287928270862) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1071938082557067284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 927848737836482614) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 8265042157312772997160) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432077) (lf 1071979318672736304) (lf 14027432077) (lf 14027432077)) (node (lf 7584210993) (lf 801730897652367396) (lf 7584210993) (lf 7584210993))) (node (node (lf 3691192343) (lf 774698304234946576) (lf 3691192343) (lf 3691192343)) (node (lf 16174686383) (lf 8855256906177794457646) (lf 16174686383) (lf 16174686383)) (node (lf 102762089264516544363790356) (lf 8560145008904202862600) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3547567) (lf 96761050234928) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 6715371531134182948888) (lf 1319071) (lf 1319071)) (node (lf 1405154423445291048) (lf 1008906380545622070) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1040479) (lf 1098955282677465100) (lf 1040479) (lf 1040479)) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 8264925054926368129048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1126004372998078618) (lf 8855365006862502707272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925349) (lf 8781397854696597929998) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 1080947480969109528) (lf 1138699) (lf 1138699)) (node (lf 8560081976655523119240) (lf 8855274911780210950174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 14161281084) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 801734202898137130) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605750792) (lf 112163273293900) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91277957943850287122169870) (lf 819749693805723692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 639585917903945736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675403390463279156) (lf 6494019617145101828134) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 88520954912905) (lf 927820693310439440) (lf 88520954912905) (lf 88520954912905)) (node (lf 133053122240658) (lf 1008901982499110958) (lf 133053122240658) (lf 133053122240658)) (node (lf 2023635) (lf 6125057699778824273932) (lf 2023635) (lf 2023635)) (node (lf 3359007) (lf 7674728338052042227762) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 8265042148516679974936) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638307647519) (lf 8855446078252865290324) (lf 34638307647519) (lf 34638307647519)) (node (lf 6778560549) (lf 7674701296663068655630) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 878296496611885096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 774711503340535848) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 1044957720103157796) (lf 114912455598217) (lf 114912455598217)) (node (lf 16174915757) (lf 114359947362364) (lf 16174915757) (lf 16174915757))) (node (node (lf 97317584773257) (lf 7379382255796850196496) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403384971407) (lf 8855274919476792344620) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 747672308692598792) (lf 53331750395921) (lf 53331750395921)) (node (lf 16510779624) (lf 936839987327369254) (lf 16510779624) (lf 16510779624))) (node (node (lf 12550627475) (lf 7822320286348798918672) (lf 12550627475) (lf 12550627475)) (node (lf 31339638464533) (lf 109959619084340) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368585) (lf 6494019602851450667020) (lf 14564368585) (lf 14564368585)) (node (lf 3326247) (lf 1071971067906097212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 6420223629252828135454) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819243169) (lf 950352989259120652) (lf 12819243169) (lf 12819243169)) (node (lf 15638257863) (lf 6494019607249497178132) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 954870335063883822) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538393350157) (lf 1008898681950601256) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 950373881993625642) (lf 13893197963) (lf 13893197963)) (node (lf 132507192058031) (lf 765702100633337892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 711647914417700880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 1080958477025542188) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855378520966094717072) (lf 7674647250169005228040) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 115457101795695841518534718) (lf 93462515351594) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 6198817661073102192664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015642841239) (lf 8264979114614571089974) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728715) (lf 8560081960708442816524) (lf 1728715) (lf 1728715)) (lf 3408183))) (node (node (node (lf 79791760605869319544422404) (lf 107212047810576) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 6715398556030482104350) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 1004417075643023374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 747687708834709540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574581174406) (lf 900827140340645946) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 8265060171711282511912) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 127558314950712) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488242360368) (lf 90163980468260) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671562903) (lf 7822194185559232315408) (lf 10671562903) (lf 10671562903)) (node (lf 16174686381) (lf 837765196658720814) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 9002947931467330224136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195149) (lf 882802288551755824) (lf 3195149) (lf 3195149))) (node (node (lf 10805780625) (lf 7822176175558769311768) (lf 10805780625) (lf 10805780625)) (node (lf 34638710399027) (lf 8855337977568157040698) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826975) (lf 6567707501054132387854) (lf 1826975) (lf 1826975)) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 94569275629700) (lf 918817891967991832) (lf 94569275629700) (lf 94569275629700)) (node (lf 1423171021246464044) (lf 1080973870188331080) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1990887) (lf 7674638246268285353998) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 878296495940796446) (lf 9597722763) (lf 9597722763)) (node (lf 32438747504683) (lf 8855355976573503766558) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 1004393987374891044) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925323) (lf 936842191719497770) (lf 1925323) (lf 1925323))) (node (node (lf 97316511015053) (lf 113262784921678) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221931) (lf 954857684640104492) (lf 131403519221931) (lf 131403519221931)) (node (lf 62127843434573) (lf 87970057486344) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662549) (lf 6567833615037838524454) (lf 16443662549) (lf 16443662549))) (node (node (lf 972861642219094152) (lf 79173293342736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638579237) (lf 1008906378532012084) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826967) (lf 738667308461096972) (lf 1826967) (lf 1826967)) (node (lf 3490079) (lf 127550328635448) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 8265060162915189489688) (lf 127005875314855) (lf 127005875314855)) (node (lf 11732696719070832541742) (lf 950349690455752712) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 2007269) (lf 738678309751390228) (lf 2007269) (lf 2007269))) (node (node (lf 13758472331) (lf 1080971124227833896) (lf 13758472331) (lf 13758472331)) (node (lf 1053937981860438154) (lf 7527055300772736909352) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262142083443769540) (lf 1004399485067329574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992568731861164) (lf 1071961175657136190) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 6493974569610265067656) (lf 8264825971336519286800) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 131404458745999) (lf 8265042159511796252716) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843385361) (lf 6494019600652427411464) (lf 62127843385361) (lf 62127843385361)) (node (lf 16376463576) (lf 8560226090190170095654) (lf 16376463576) (lf 16376463576))) (node (node (lf 10403094669) (lf 7600977371862391160848) (lf 10403094669) (lf 10403094669)) (node (lf 64325524299813) (lf 112158642372660) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777865) (lf 7010528436916257636364) (lf 1777865) (lf 1777865)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 8264898036627138740254) (lf 26940786663433) (lf 26940786663433)) (node (lf 12752126112) (lf 116007872462860) (lf 12752126112) (lf 12752126112)) (node (lf 16040911015) (lf 792714902036152340) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 107214866432052) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611234469) (lf 8264961092519480180776) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 1071979318270083114) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080995317913796782) (lf 8781415881189735350308) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268876947) (lf 6715371526736136437776) (lf 10268876947) (lf 10268876947)) (node (lf 11216124826914795126824) (lf 918829986595897390) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 696403) (lf 1044909887320424456) (lf 696403) (lf 696403)) (node (lf 25770721376) (lf 936842186350624810) (lf 25770721376) (lf 25770721376))) (node (node (lf 105014031999119) (lf 7379409281792660979736) (lf 105014031999119) (lf 105014031999119)) (node (lf 1107989974220161174) (lf 7822338321638029361206) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 76969840934924) (lf 1663131) (lf 1663131)) (lf 3211577))) (node (node (node (lf 92919001325703) (lf 927848735286345744) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 837756396002246686) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 950352989795991572) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608430249) (lf 90170691354660) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854093) (lf 1008913531397734458) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 8855364989270316662824) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 130856044576828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145169) (lf 1071946878650089508) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159251) (lf 783705503489703952) (lf 12282159251) (lf 12282159251)) (node (lf 16174686353) (lf 7600977388355065577518) (lf 16174686353) (lf 16174686353)) (node (lf 729159) (lf 6051198665889813790732) (lf 729159) (lf 729159)) (node (lf 3408145) (lf 1098975073886765104) (lf 3408145) (lf 3408145))) (node (node (lf 1843361) (lf 6420241640352802766872) (lf 1843361) (lf 1843361)) (node (lf 34638576115755) (lf 8855364999165921312826) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709958062288) (lf 801728704132038670) (lf 123709958062288) (lf 123709958062288)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3539273) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 105015911276715) (lf 1008908579568877626) (lf 105015911276715) (lf 105015911276715)) (node (lf 942181) (lf 1071944681774759950) (lf 942181) (lf 942181))) (node (node (lf 110512261243017) (lf 878297595049787416) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 1008893184392462366) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 122606553661476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 765703206855852070) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 954873085252239432) (lf 26939175837705) (lf 26939175837705)) (node (lf 61027123585067) (lf 1008898683964227624) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 6051162634893771505672) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 1044925280483246116) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 8264925050528321617936) (lf 1253401) (lf 1253401)) (node (lf 92487031319406406334308386) (lf 7822347324439237607470) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038938879508502) (lf 7231790286609372577804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3227925) (lf 1098976173398360114) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8855256894083166552088) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 954875279644983372) (lf 1564735) (lf 1564735)) (node (lf 1089999768121016514) (lf 936826793187803150) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 774711498374479912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 116009483042852) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1974507) (lf 1071953479075741744) (lf 1974507) (lf 1974507))) (node (node (lf 97317584773263) (lf 123158389571680) (lf 97317584773263) (lf 97317584773263)) (node (lf 131404458762415) (lf 7822239236948668891180) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 6493992579054663139336) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 9002803832771928522790) (lf 2023655) (lf 2023655))) (node (node (lf 1302683) (lf 819734305474789392) (lf 1302683) (lf 1302683)) (node (lf 64325524299827) (lf 1008908577555300404) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777753) (lf 8560027917512914272268) (lf 1777753) (lf 1777753)) (node (lf 3260709) (lf 936853181466918972) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 819750800968704134) (lf 927825094578389016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292319) (lf 116007604027400) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 6272631656766815633428) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472325) (lf 1008900880973979692) (lf 13758472325) (lf 13758472325)) (node (lf 33538393350187) (lf 783718702595293224) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443753096) (lf 1004399485335765034) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 747687702123823140) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 6420178585559972954128) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 8265069181109560524844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 792708304966385672) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056379) (lf 7231916403891613597738) (lf 2056379) (lf 2056379))) (node (node (lf 10335977612) (lf 8855364976076177129488) (lf 10335977612) (lf 10335977612)) (node (lf 31339772796967) (lf 1080980466318344244) (lf 31339772796967) (lf 31339772796967)) (node (lf 679963) (lf 9002776796880513089548) (lf 679963) (lf 679963)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 6862963501421172195358) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 1004392886386851854) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 9002812830075578630164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 13087260724) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611185293) (lf 837761898123837480) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 950373882396278832) (lf 13758980237) (lf 13758980237)) (node (lf 7584211049) (lf 8560081973902582349860) (lf 7584211049) (lf 7584211049))) (node (node (lf 954846693886673028) (lf 8264898028930557345808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702697) (lf 95665967759406) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1044909887320457224) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 8560145027595900534826) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140077751713934) (lf 6346436649659320827928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339772715033) (lf 8855392018564662329398) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820749) (lf 936825693676208140) (lf 6241820749) (lf 6241820749)) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 783709901536215064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 138001260109995) (lf 8265060189303468556360) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 8781388847497343172622) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 927848735823216664) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 8264961087021922041886) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503794375) (lf 122607358967856) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 1044926383753330726) (lf 15638012073) (lf 15638012073))) (node (node (lf 10035389073414974177288) (lf 954875284275494988) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61026049777679) (lf 7822203208151649861676) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 7010393326728413020168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 8781505953182282924068) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 837748699420852240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 133603213631667) (lf 8855392014166615818286) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 792721504743063564) (lf 2023641) (lf 2023641)) (node (lf 3473689) (lf 1071954575231516722) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 837753102030815256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 8855446074954330406990) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 936826793187835918) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 1008913529518686238) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 7822194198753371848744) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035271) (lf 950363985986175012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1974501) (lf 10737909816) (lf 1974501) (lf 1974501))) (node (node (lf 97317584773261) (lf 6346364587667236257808) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403384971431) (lf 7379535393577343860780) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 7674584199774221926408) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577896681) (lf 1044926379994841126) (lf 16577896681) (lf 16577896681))) (node (node (lf 10671579283) (lf 837748703984304144) (lf 10671579283) (lf 10671579283)) (node (lf 33538930286629) (lf 927851479636181044) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288969) (lf 747674507715854348) (lf 6510288969) (lf 6510288969)) (node (lf 3211559) (lf 1044942872669356092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3228021) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 8855446045267516456984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 105015911243935) (lf 1004380791624548364) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449927719) (lf 7231862348601457147924) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 878304193596047406) (lf 17043571204107) (lf 17043571204107)) (node (lf 33538124898317) (lf 918826688061014056) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893214411) (lf 122606955495466) (lf 13893214411) (lf 13893214411)) (node (lf 110621361578709332299202606) (lf 6494019616045590200356) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013707411) (lf 7822131135164449013776) (lf 12013707411) (lf 12013707411)) (node (lf 26941189333009) (lf 954857687458938924) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178579145) (lf 8560081958509419560968) (lf 132505178579145) (lf 132505178579145)) (node (lf 2048244) (lf 9002803834970951778346) (lf 2048244) (lf 2048244))) (node (node (lf 10551960982613777399830) (lf 8855446040869469945872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 93696104730989123407855638) (lf 131949851967540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 7010555458514021908492) (lf 1827019) (lf 1827019)) (lf 3227955))) (node (node (node (lf 40134926016521) (lf 878288798419763216) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 8855211861385427648542) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 1004399483456716814) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960348811304) (lf 1098959680723943444) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600770206283894702214) (lf 1008913531129298998) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994347) (lf 8855337967672552390696) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758931085) (lf 14160461880) (lf 13758931085) (lf 13758931085)) (node (lf 7584161873) (lf 7674647265562168016932) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080563219) (lf 6715389541134645952528) (lf 2080563219) (lf 2080563219)) (node (lf 11879686313) (lf 819750798149206062) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 7674728314962298044424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178761) (lf 936845484885475376) (lf 3178761) (lf 3178761))) (node (node (lf 15100813471) (lf 6862945483724127797272) (lf 15100813471) (lf 15100813471)) (node (lf 1405154423445192728) (lf 1080963974583681078) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778271) (lf 8560145011103226118156) (lf 778271) (lf 778271)) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 8855220865286147522584) (lf 95119098552453) (lf 95119098552453)) (node (lf 1126004372998013082) (lf 8855392028460266979400) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990885) (lf 765690006005432334) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 1080947480969371672) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 837756400565698590) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 14966587452) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 93469226237994) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605734408) (lf 954876383787122766) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524510375) (lf 837764092583641132) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 7674485120582419595272) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 765703200144965670) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119307817394313) (lf 954842291477315600) (lf 119307817394313) (lf 119307817394313)) (node (lf 133053390676114) (lf 1080959576537169966) (lf 133053390676114) (lf 133053390676114)) (node (lf 1728663) (lf 6272631652368769122316) (lf 1728663) (lf 1728663)) (node (lf 3408159) (lf 8560226096787239862322) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 8855337958876459368472) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216672815) (lf 1080980467258097748) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908965) (lf 8781505941087655018510) (lf 1908965) (lf 1908965))) (node (node (lf 9887797121270128132100) (lf 878297596123529256) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 129204361715851) (lf 783718697629237288) (lf 129204361715851) (lf 129204361715851)) (node (lf 128107668906181) (lf 1071972720797663268) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876173) (lf 127554087092284) (lf 1876173) (lf 1876173))) (node (node (lf 114909770817673) (lf 7526956208386795044880) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015105872015) (lf 837764097147093036) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 747672308961034248) (lf 62127843418129) (lf 62127843418129)) (node (lf 16510779608) (lf 1044926379994873894) (lf 16510779608) (lf 16510779608))) (node (node (lf 12550627467) (lf 8265042144118633463824) (lf 12550627467) (lf 12550627467)) (node (lf 64325255864357) (lf 954875276826345524) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777877) (lf 6567806579146423091212) (lf 1777877) (lf 1777877)) (node (lf 3457321) (lf 1071984262045827132) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 756691602306826270) (lf 22542605918217) (lf 22542605918217)) (node (lf 12752126112) (lf 1004396184787566604) (lf 12752126112) (lf 12752126112)) (node (lf 15638257831) (lf 765693304540315668) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 1008913530592428078) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538124849165) (lf 1080956277062271016) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 1004417077522071594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191861423) (lf 7010528450110397169700) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1220629) (lf 6346436645261274316816) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 819750793317351470) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966672) (lf 74770817679368) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523751521) (lf 855777391849963562) (lf 8523751521) (lf 8523751521))) (node (node (lf 88521357615247) (lf 6346391613663047041048) (lf 88521357615247) (lf 88521357615247)) (node (lf 100617327796375) (lf 8855274924974350483510) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 8781442889593360089100) (lf 2056403) (lf 2056403)) (lf 3424567))) (node (node (node (lf 79791760605869320014209030) (lf 878301992559493136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 6862972508620426952734) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 1071979316391034894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404841) (lf 765702107344224292) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842271574514024582) (lf 918841538850160698) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060967) (lf 8855355982071061905448) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 116011227922492) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194345) (lf 855774093315080228) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268893319) (lf 8264916043329066860560) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833297) (lf 7822320302841473335342) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 639588116927201292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293453) (lf 936845484885508144) (lf 3293453) (lf 3293453))) (node (node (lf 1319065) (lf 8264898033328603856920) (lf 1319065) (lf 1319065)) (node (lf 34638710399019) (lf 900822188511789114) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 666610814203101198) (lf 1843297) (lf 1843297)) (lf 3547567)))) (node (node (node (node (lf 873778601320824964) (lf 3424599) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 125355869667493) (lf 954846689523826712) (lf 125355869667493) (lf 125355869667493)) (node (lf 1423171021246464044) (lf 8265069198701746569292) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892547) (lf 8781442890692871716878) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 878297595452440606) (lf 10403029131) (lf 10403029131)) (node (lf 58827831894059) (lf 918821193858514974) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120437257) (lf 950352990869733412) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925291) (lf 1044928582776586282) (lf 1925291) (lf 1925291))) (node (node (lf 114908697059469) (lf 1008922877850550356) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015240155303) (lf 1008900880973856812) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 87970057519112) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007269) (lf 792724797640802342) (lf 2007269) (lf 2007269))) (node (node (lf 972865490711134344) (lf 6863008529720864587792) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339638579221) (lf 1080963973643681844) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023623) (lf 738667308729532428) (lf 2023623) (lf 2023623)) (node (lf 3522847) (lf 130849266171960) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 8855355973274968883224) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819325111) (lf 1004392885984198664) (lf 12819325111) (lf 12819325111)) (node (lf 1876165) (lf 801728704534691860) (lf 1876165) (lf 1876165))) (node (node (lf 9731940485) (lf 107213659029544) (lf 9731940485) (lf 9731940485)) (node (lf 1053944578930204810) (lf 7600842277067709333544) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7969930299079227113608) (lf 122606687027238) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 936856485370658884) (lf 1957999) (lf 1957999))) (node (node (lf 7674638247921714299016) (lf 8855121781696298680336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7010555477762724118670) (lf 8855337969871575646252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 765686707470549000) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056315) (lf 6567833617236861780010) (lf 2056315) (lf 2056315))) (node (node (lf 10805747853) (lf 7822338300747308433424) (lf 10805747853) (lf 10805747853)) (node (lf 64325524299797) (lf 1008919572671742004) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777817) (lf 7231889365801174908940) (lf 1777817) (lf 1777817)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 8855193846986918133790) (lf 57727649128487) (lf 57727649128487)) (node (lf 12752126112) (lf 122604942229516) (lf 12752126112) (lf 12752126112)) (node (lf 16577781927) (lf 792714902304587796) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 113262784528436) (lf 113809185431691) (lf 113809185431691)) (node (lf 11611234445) (lf 8855256902879259574312) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094493409292) (lf 1098994318964588586) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1080995317913600174) (lf 792723698129174564) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295408787) (lf 7379454313390888255504) (lf 14295408787) (lf 14295408787)) (node (lf 91882494582086001678942224) (lf 927837185984856110) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1745107) (lf 1098953083654176776) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 1044928579018129450) (lf 3162371) (lf 3162371))) (node (node (lf 8191075032088930599054) (lf 7526983234382605828120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1107986125593821334) (lf 8855355989767643299894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 855760899175546892) (lf 2056347) (lf 2056347)) (lf 3277113))) (node (node (node (lf 110511187370119) (lf 1008913528579162128) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 900806791724957726) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 122605479067668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145189) (lf 90170691387428) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898509) (lf 1080971125435793466) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770743847) (lf 927833890671411240) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 130856849883196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145137) (lf 1098968476816965668) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671546503) (lf 6715398548333900709904) (lf 10671546503) (lf 10671546503)) (node (lf 8855234388183685070992) (lf 7822338317239982850094) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 729111) (lf 6272559594774731063308) (lf 729111) (lf 729111)) (node (lf 3457297) (lf 7674701315354766327856) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 774702702281457688) (lf 303139) (lf 303139)) (node (lf 32439015923739) (lf 927843786276061242) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958062240) (lf 87970460139534) (lf 123709958062240) (lf 123709958062240)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p28016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18243188d6f203a0b746a2904d01320a9c3dc87610fca359415784248e33190438c8222909f119c24347199aca212c6ba82af009201146b78d190ad210943f38767109e1c62842c84310a1420e02082e70439212e42582dd20ad420602e824a8eeb1dd483fc8590f8d41f66b98d1720f7029c370506f8cae35c282bc645043d212e322821f1a8a19146b2884b07e60fe46aa9021001e088a826cd4508ee35347fa82f1209a017468b484b85ce34446b28d450406191415782230016212c826cd4508ee35341758ff505e6092c32e8d72855f0abc82683f320ae356c8378d55202a35d41dc8d19008a053c1128617072d415e6ad90571aaa0abc82683f31aca0ec41d98d191aea417e0a79020a0af0abc16e904d1a8a414e1fc8d648563215c3d642af840608146a28d5520f6356c82982191aca0ec41d98d191aea053c810870b055e0ac4203840f081a415a829cd5b040a35541018d4520a6346402282250c8a417a83dc2031a8a41e632082dd043d41de161901ea0eb01243238222a0e71d9c3d85071801a40b2837c39f074234648358d74a09b41346aa906d9ab60e6c6b2506b808a1266322822480bf11a402f850b0cb61262826d04d1a3201148168d5b209a34648358fb90e16417e82f8d74a0d70b746a282c308ee417481887b90ec21f942118d64a0d31a6c34e85e0a06311dc8188d4ca0cf1f1c1ae86e50dd235cc832c6990db941766a2905d1a99418e8268d19029e40846ba90619ab6417e1d98d64a0bb3fd417783d31ad5416e3d688570f89415e7dc814f008a312c626905720b311ac2f050578c4e007c1228627003e1cb482ac18307c1414e82a864520a54156112800d001e41541cb8621057d4156112804102ae10340e350539aea0ee46ad50518c8a1c2c112800f072940c6818904f85ce3442826d04d1ab540c604c82c9054511de6ad90311a3211dc826c3b11ac9412e3d7904990b21eea23bc477208b09f44265013862e0aea426c2e3203d11de23b8d648ee70bfc8098d4488ef406c6b584771aea1914171884d07e60fd43b98d54909b0b8c69c901b1ad621346a290131ab60f2c1009045207e0c7418d8d731a2e193c02887f184661ec43b387f1208f1d4c21e504585c611dc6ba864520830034112503f8d3e0af281bc1ad0829404e175830d0616404a552c2bd0d4235ca426c2e3203635ac69c84771aea191410082ff07ee1da4425c099059e1fee20e82a320661f923b4cd110082089238bc36d06f62a9223bcd3920623464171903708ee35c4145863b203a08846b78021008215a468886ff109511de6ad862b20623464131864d109a19b424d90410e3221443b487fb109e1d9c3f386690e2e35543898477207d410e23380490c8e120a81fc2e30dca190435e86990dce35ca23bd0311a32136481f8d6f08c600cc23b503f85c640fc387874ea083159c2b48d6f2077119c024864709092136171862b2062346441c8765109a40ec38c503f9aca0f0c2778d11084210941f982cf0732351400c903d8d3e0afa81bd0311a320b8c81b903b8ad240ea81bd0371a7140ee6b790398092191c1125037a06e0a2c6b8862b04a240e43ee8765109a1c6281cc3ed1ab540de8188d1905c6356c80e8d6f0c6215a481b8d710e32098c42687650fba0fb281bc2e3206b18ec10f503390ae1ee2425cd650c62118c38c884f10a21d9c3b487e70ff6109423b82cf09b2351434f86bc8e2f08048188d1905c6356c0a48709078e0e243e58761109640cc80e8d6f0c6215a438b50339ab60f1c1008709206234640a483890f961d843ed825107d940c6171902f808a40b63208224a0571ebc42c87cca05304bc6905027800e0e22812cfe9038d1dde4148776a04716d42bc50218e160e5a80fc641043d407602486470441406e22a8d20a033214c3d250178d4a02b415f50158c8a1dce3858397001e089205bc773016d404e68b8d73014e1a8415e501187220e4c00786170449403e1018051060208ba806c77b2017217c3ca5007835a03d63a3841681e703cc00980f4a00b34bc6b283bb1a3126ce4d99007200a14bc28c89c69367402c80289b90a3a26ca805d00b1822147c60a500b8a6e14ac6055009835206b41cb50078a7a14c42928c20a00b26f44e185231361400e027864d045d40062c5858903563ffe05685e09ffb162c2c480a5015217827fdc0a71ff31a7c1604ff793fa2c2c0ac8b0e900b21244024ff59a7235341768d4481c303847f74d3184be094c6984ff38be23fc62dd85fe9fdf069c0ef4fdf8be63f7a25bc20103fe080c76044ad896e12b42d24fed8832131e3a587490c4d1306263858d09813fae23385730c86121a7f4c1a90356007a7f3c82d0ce3216c40b466f8ce2180c33744db8996136a7f2c4d50a293f8e2f9848d099e15042874fe18e8e0ab420b4fdf891a144a7eecd331a8e098c6a746e18d420b0236fc6e10c361b7a7edc1911fb31e5442f87889faf16fc0cf4fd58e5a189a0d0c2b9057a06b435186a50bc106660d085910331104e05582be8823104c2ef84109fa705ec0d781e69fa30cec1274fcf8c36184c7e6c0c301821af27e5c6ab0d6e189a7e4c6ad0d72189a7e3c1b303c13f160b68159031d3f0e0d381e09f8305cc0e74fbf813e028c2f04fbd808a08927ddc203060e0fdc1524fb9829e0e52108c1ff0421) (q (ReplayFast.packedGroup 6 0x422c20f8d45040602a41408d71053e0a846b282191ad60fdc81887b90f761d843b287c506ba0d6c3748d730cba0b9c68880fd1a2e0cec8334219853e413c23b8d4d0c1202a415082811ae2107c6a2908b04a202643b482a1053e02a420f8d450406422c10c9031054e35541f9869707a60e441c98d73002a187419c824e8543107c6a28477212641746aa905308ee107c849905d1aaa35141e1820321160abc150860f070e1f2c3b087e51ac90a8620f829f1a8a080c84582af05ce35946888099214a0aa214fc0a9083e351484582af08ee353415086971ae6190432e82250016010484d833b1fa22c2c14f82ef162e10fc6b547358e6a163c39e47698f721d843e2876885430a846b2509f8f9220ee429883aa12702a420f8d4508ee424c6a65099836e06d400f42a188ee3534054841f1a8a422c15782a11aaa0fe458b8411087e11048498b0a854311dc6a6841f1a8a080c84582af054235ac17783f7214a0a92150c0a9083e351484582af08ee353415083d321270bcc1788d731a2e41c632e805d1fa11da6378835c8153107c23b8ff51a723514101860904a2356c14c863b20e202a46aa83c7045a1ebc3b287bb0f9a086420f8d450406422c1578fbd1a3205241c4860f054e02643b440a98c1209446ad8d39015235ac1e582af08ee107c6a282031fea41c41168775a1261eb2054c60908ee0a6431d841f1fea422c15780a90eea2c2c112833d0082426a3bacd7308ee353420f8ff50c12422c1288d451a7241c434b90910ec21f143ba509184061eb43dc822f201f001415342a1961611142209010815341c420f84771fea34e46a282032116182412880a91ae61a5c150822f000a0a9c3dc87610f8a107c6b9860908ee3fd484582511a9a1dd6376835c8543107c6a28d730d2e080c84587af0eca1eec85340a98c1241c423b8299083e3fd469c8d450406094432880a9078608b43d687af0ec21d943e287bb20620fcc15082e7088a4242150c3c30c12107c23b8ff5211609446a6833d213200541ae83970dca4272054c477083e3fd46a28203201e40c405482a1215502a6304841f08ee3fd46a28203201e40c41f98391029e346414c8651211609446a682e70dee344401580a906b61dd405940a9815211dc6a680f901fa427c68b500f8c1211dc14c865120e202a420f8ff51a72351484582511a9a1ee43dd87610eca1f143d7900f1a2e0d741ad80f90dca427a838c477083e3fd4305907121561ee43b087c5214142ae20f8d450406422c853d0a7054d42866ad8d3921420f2c6b583c71aaa0f0c30490710c9e35cc32480a9083e11dc7fa908b04a235341ae835b0dca03e484f8d1701fa413a84fc33d213e005407684430dba18841c950a1a0e2107c6a290a1214f026482750a18c12182c6ad841f08ee3fd46a282032116094415782a721261ee284cc0a9083e11dc7fa908b0c1209441578d4d067a2d5c1ad80f9088e03b2838cd390c9e35cc305860908ee356c20f8ff51a8a080c8458251055e41c40208d1121362c2c04c833d054e35ac3dc83cb21271d843ed83eca0e3182423b82990c760892813cd73067a345a054d071083e11dc7fa8d391a8a080c3048251055e02a46aa82190f761ef43b287670f5e1f3c849860d1ab60f1c813822aa127107c23b8ff50152355410c87bb0eca1ebc69c8d4504061824128822d078e356a10cc41f1a8a080c8299030815342646b286090432025400c841f08ee3fd469c8d45040609446258c4d05ce3444849822d201e0f0c68b8391072a02a405287490bc1424e304841f1a8a080c845825108ee35343d687af0ec21d943e287bb20620a9c1fb86971ad635cc19e90931a2d426610c8095083e11dc7fa8d391a8a080c845860904a2353430586490c9e0a9c6b987b90ec21f141ae835b0dca0b9c34c8d1101fa345c07486da843308646ad44c78e8e106210cc41f08ee3fd469c8d45055e08646aa83c716ae35941fc8b59087e104210cc6092132086404a8019083e11dc7fa8d391a8a080c84582512142429c1c883970786187411687ad0f5e1d843b287c50f76131c15390a98d2e35ca853cd65012a107c23b8ff51a8a080c84582af07e61fea852c7b921471d843f2c7e50839428630490990432025420f84771fea34e46a282032116182c324864f054e35cc3dc87610f8a131e00c841f2116182412884771a9a0d7437284c7213a0e5a263c01b003206dc2638417087e427e1ca909d8c421b7284cc41f08ee3fd484c475f8ebe002284cd08b055e2c2a849c0fd06b5107e16e8d5b0c12094484c9093050218ec69c82250082426c1988d6b210e1eb43b0869f0fca425484582af07e6107c6b2509b9a22422c15784771a9a345c09f80fd12d9424e84c82dd2116182415784771a9a35c414c832f1ae61ba4849509985ba40fc84bc2dd20e14226175908700a235ac844822e8ec71d8c0045095801a0afa849c7051641424668882af08ee353468b813f01fa0bd44be508f83b234820eec1dd01d9423610082eb045a08bc1e680511ad60cc468b508b8c820b0c23b8d4d1aca0b543b450898c9e0ccc6b9508785d608041e5822d0456193c0288d73066a345a82dd05b06c14136233848789de121a304d0770c111e4e42b87ca8edb06443b68792909719041114719867235aa304c84b1aea420c68887190c0a) (ReplayFast.packedGroup 6 0xaa634f82a381420af2010c7670546429468880a91a5e312c62681ad1aca0b2c6a2840f212640a415190a51a220aa46ad80a91a5e07fc0508d6501960ebc01080431ade1a7c31a82bd062e42d469c87ad04aa42c2151cd5b015234bc8628769078635ac1548d5b015234bc1518aa706ce2c2c3b98d39050a43046b842a38ece1da41e183f31ad60aa46ad80a91a5e07fc12a826f1a7235c48378d1706220bac18b83231a8a35cc04d904705461fcc42187be8623356c0548d2f04aa34e43fd8b0b00260c141888aa51a891f6e1758317215e35123b4c767211609441f987db0fba1e9442987691ac91f6e6ad80a90fb634ba845c2a92116356c0548d2f0fb62a9a845cd5b015234bc6258c4d04aa09bc69c8d710cae0924126836d002a018c03083950c2e1c343488fd18b7a169268ccd5b0152431469747dda06235923edc3b5076e346410c8d748ecf35ac3ee8d6520c6094484590310f42215c3dc8d5b01521f6c14b8d71055234bc1b390131a8a0fdc3b38b0d1ae60c1432e8d1700ba423c7e850138d3e404a3edc25120c60aa46ad80a91a5e0a1469c83cb0ee61f6c1f647dd8fba35ac1548d5b015234bc0ff909104aa09bc85c8d391ae235148378d17060a026c6b2908b07ee280c1518b0d07ce1eec19188591ae61fbc82350919ad60aa48488d451aca422c1fb8aaaa123418483182a9154d1f768318d6b1aca422c3ee90911a8a42ec85cc2a91ab602a4697825504de34e46b88657217142468458d5b055202a469781ff189631341fb8aab04aa09bc69c8d710cae41bc68b830501362c3415183230f7635cc42c87ef21220f0c8235091849a00540318061073216fc38685a48fbb35948458d5b1ad6061c83182a904a20d9c81887a10f46215c42c87ad0f721f741f5909107860f2c6a28d3907ee1d9c5868d73060a197468b90bd80ba093a85dd0310f421e8c42b88590f5a1f74848508b8152422c69747db83fe1f6c3ef885710861eb43d3822d0456180c0008212a1730c5c15c8013049542460c390630552356c85a82b905760064310839907860faa833c69721213eee6b98d1707af1a5c184809b054d0aa68338d3907ae41bc6b8805d06421fec16d8d450586356c0548d2f1aca0ebc7dd83710552093c847c3c321810aa602e8fbb0ff6356c0548d2f075e40c43d088570f72187411e865d1ae61a5c3b38d6b0552006484742a9815234bc0ff839907e60aa404a908e9f771fec6ad80a91a5e0ebc81887a110ae1ee412582470cba0f4c7dd506f8642195c14290808ff7356c0548d2f04a209bc837824a87af419c69c82db1a8a345c1eb8305061242e46b543d785b6351404d90671a720b0c6ad80a91a5e07fc6b283af0ff60f5c81887a110ae1ee41538697217335cc32e836f217140c60548d2f03fe40c21ebc2c3015234bc0ff8d6b07ee0a8c3dc885707ae42f23fdcd5b015234bc6b283af20ce34e416d8d45058607fc128826f1ae2195c85c8d6b07ee1fea833c2db1a8a356c80d9066a157014418081ff218e08bc301860b041e42ac85d50c783fe1eb43d7885710b21e843dd820f0c0a42ea833c0a91a5e095416181ff1ad60f2c6b283af20ce215c3d09031a06208342438d74a18b0ebc6b247e990861fa2861c6510db943060ff862f041e42fe1f687a310b21f7285ec2e51a2142ee04d8301054d4246181864f212142e618f83d3049142de031824aa16b02a46978317063234e46b58255210d428605390a0a16718f43a750b190ae1e8410950678f5a1ee483350af815234bc16581ff0ece0a8c6b9809b0652345a856c60b0465423e84780eca15740cc3d050a78e160e523fec8290ff942960548d2f05ae3592850c31b0579426e15887a0a127139c2f050619aca02a469782d720c23442845c2d7059634446a2906181421a7c830506d80a208ca833c2ff07ee0a94151860b000a08ca830c2d9057d1246248801ea0bb118c2b48474a0a7186c310824f002a0e6238cc09b0e313eee6b98d6b0ecf1a5c7dd4719815234bc16881ff054e1d9c34b83f70e3235ca3b2c2eb0eca413e0098019049e18741cc476585d6413c127801500ba0e6468b862105e21d92827c2eb0c3619741608d7305e63512243c63d015234bc0108035006200b46b78d191a22119c2b98486a06307fc31983bd041d3fae19a82b88f971e9442987698fce10723b3c1ff058a0a8a3b2c2c11a890f5e04c80a91a5e35ac0ff83d705460fdc6b247619a9a099c6ad43d78f4202a4697802d03fe1ef43b387cf07ae34e43b0841f04191d863de87670f9e0f5c69c87bb0eca1ebc3d080a91a5e00b46b580a91a5e07fc8308d750ec20844301822d07860f346aa870b1f7240123b0c0a91a5e107e12a8d5a87af1e840548d2f005a35ac20f8d710cae1d846aa83d70f9608443b48feb04a21c2c35986370d221cc425f84691f911da632b80a91a5e1da47f5cd75076e356a3f2c6f70d211f2e0548d2f0c6618d46ba8d6f0ed31c2c2338fc887af195c0548d2f03fe312c6268215041a18a4319863504a235d46b7870b08ce189c35486910e5e12b41eb806104991d863d080a91a5e00b40ff83fd20da0854303873d870e18261e28d5a88ef0e8c6b2441f8f4202a4697802d0c5e08441378d5a855f018c12642a18cc2169214fc0471fd508663858fb8815311dc6a6860904a2))) (q (q (ReplayFast.packedGroup 6 0x6cc2fa8fc7082a05ec0c083948f7306441d8818a8f6311340c08fc68bff07f42ff415d82c2057400f47a58bc61e923d6c5f10bfd1e967f98ab08f3b123426247918ade205c42d87970f1620b40e6818b020617ea3b2c4ab0ec3205c42d88008e7b0e0c20047098ade0634314c81710b61e2a307c81710b61e5a304c1790335181638d871f0c4d11de419879c887b16dc39b441f8b6217ea17dc4790aed0be603987ad10ae1dba157c661055d0bbe2d28661216d0a8639382a082a718840a98396854b186c10ac0570495000e0548d2f0006353417c8214846720cc3c842159a32000c6a682ef1ad600846aa80a91a5e356c1e28267217e1f72105c6370d79000e1778d6b05d600846aa80a91a5e07fc1058d75075618cc38482a507e60ff46a2831b062e0c7468b8d391ae601441e6864f04661eb43d7885710b21e843e683890006418410a42a5804235541058d750e1202a469783ab05de35ac17581ff054a351417d8d390642107c68b809b05561ef442987cf0e790bee1528d45004235541058d750e1202a469783ab05de35ac17581ff079a0e1c3e888430f661efc21e8d17065235cc34b864f05f510f604d8051215a0aaa152c0211aaa082c6ba8709015234bc1d582ef1ad60bac0ff831b062e0c7468b8d391ae60f34028864f070e40ac119420b85de35ac17580211aaa02a469781ff08ee0a9431486030c6a18bc6b78d710dfe082c18d831705b61a7c68b8d390d7a0f3402884ef046634446b287ad05ae0fd41d190a2841711dc15282ef1ad60bac0108d55015234bc6a283fd087a345c1908d390c0a0f343de8853041518161778d6b004235541fe82eb0c09082e303860303fe1ec43e7822d04160e1a21ec2ef1ad600846aa8d4507fa18246b980a91a5e11dc17581ff01360aac3de87bb10a621646ad87b10fde1d4c21e460988ee0a9430182ef1ad60bac0108d55015234bc0ff831d06460ca46a28d391a2e0ff41e68051013608cc82582aa88ef0bbc6b582eb004235540548d2f03fe182c20f8d39079a11dc6b9831d0652351468b83fd00a208cc3d788590f7618168578d6488ef00846aa82ef1ad611dc1fa8d6488ef0bac0548d2f03fe107c69c860b004235541778d6b079a1a5c6a2831b1a2e014411987af10b21f343078476883f0c5c19190a91a890a961778d6b00423554152860905de35ac17580211aaa02a469781ff0c0a35cc18e83230652351469c8d1707fa014404d82ab0f7a214c3d8841f0455181630682ef1ad60bac0108d55015234bc0ff864f1a720c5c1908d451a2e0ff404d82ab0f7a214c3e7847788ee0e1a21ec2ef1ad60bac0108d55078a42d46a283fd0879121e3a986e70d910a9624382ef1ad60bac0108d55015234bc0ff8d6507ea0a941658d4506360c5c18e8d171a7235cc02883cd0fe10a960108d55015234bc1d182ef1ad60fd417581ff042a1e8442b87ad0f720a943ed8d451a720c6c1e6906d1a2d0bee119800505550bbe17780a91a5e0bec18f841f1a710bee17780a90ec234ba177c0211aaa02a469781ff05f634e418f832b06720cdc6a68d451ae6345c16283d70f7a214c3d282ee85f7359417d8d45004235540548d2f07460b2c17d8d45015234bc3ee90ab0f42345c42b833d20ce35ca17dc0211aaa02a46978319066635346b9864f211a1eb442b87a105f200846aa80a91a5e0bbe23b87dc804302a469781ff1ab600846a682670f96418c6258aa50f42215c3d682ef1a720bec3028d6b0eca351419890891a2d1d963028d6b05f60bbc69c87cb20c6312c55287a110ae356c0548d2f0042353413390672156409a302c2fb05d60bbc69c87cb20c6312c55287a110ae1ee43d68d5b015234bc0108d4d04ce07fc1e59087045a08ac6a2860b201d0bee6ad80a91a5e00846a6826705de0a4417d8ff50f96418c55b42fb85f61fec68b42fb85de34e43e5906318962a943d088570f5a356c0548d2f0042353413381ff05ea42ac0288d45045e193c6b986e101420bec68842ef8f96418c6258aa50f4e210c42887a110ae1ee40108d4d015234bc0ff82ef1ad60f4c3b28fbb20a6413c7fc82c11a2e351404d83d7054e35cc302860f0cba093c00a83990e161c546ba4fbb85de35ac3e5906318962a943d088570f7202a469781ff06560ce419b8fbb1a893fe602e8b0b0536091a625c0211a9a02a469782f985a23592177c7cb05de0bac17c8d45065a345c17d87191a210bee3e590631ab602a469780211a9a099c17d47198d3e028416f82be85f30bbc1758d5b004235343e59063015234bc13382c5154a1e843d1885710b21ee43e3835d05f20cec68b87191ac90be67fc8d4c85df356c0108d4d0f96418c0548d2f04ce0be46a282c505de2a943d188590f8e0d746258ff98dda35ca625c65d0042353417c8d4505de356c0548d2f058a099c3e59063154a1e8c42c87c706ba1b9483242f99ab600846a687cb20c602a4697826705f21fec68b8c4b0142344417dc2d301fa2a9417d835a98971f2c7fc47fb8f963fea17dd07f0f450be63e580211a9a0bec17c907c8f97356c0548d2f004235341f98d65075e0b443e587fa9617195c85e4aa59ab602a469780211a9a099c3ee47fb9ab602a469780211a9a099c1d790308fe71b9c33447738cba1b723b4c0ab0bc11d9e18c83118d3e0aea010d01b0041) (ReplayFast.packedGroup 6 0x1c4c2c1885ca007133c2864fc58b9213f2698c1ad038518a6314818a847708ec82a4aab93ce071a27dc4cb09f52a962cf873a90d7133c287485f846a0f6242ed0af0951216e27185e090b31a3c26048578e421efa42ac48d0979214e1f3885c909300e401e8576908b18f431f87330b3e12f2421c17d003d21063398aaa907f17ac852407b83ea01ea3fdc5e30ff520de0f590a890671c8c81447bb8b621eea243c64b090d20a60549004904f16b47e2481d877e421a2b8c5e915490e2e12e8d308713099480141d18bde0742115c201045508161028388870f08141c34385840a0e2a153c205070908be100822e845b0804116420384060a9a155c203055511ce231847288eb118c23a420f8aba15c20ffc1ff041d13f62f584fc8adf15742b7456b8aba15aa0eac5ef03a907362f781cc83a717bc0e947558bda1d52281c5eb0a0514062f5850089f717ac27d44ff8bd613fa109c1ff042508360ff820c8f0720cc3c1478790a61e1a308c8590c211d8e42c87628ff321643fc47a390b21e8a406c84910191dfe424877e8f6f21243db480990aa2022405c85b10391fd642d880a8b9b217c2e6414b90be052a266c7f5099920963fa886a90471fd442248218fea20fa3bcc8290ef11dc641487708fbf210c3ef475f90ae1d7a40fc8571081184641b86108b9b20942e6481d904e17322c3c8210b0d202640f85868f07208c2c3476b903a161a266c8090999052e3c1814a80131dac00450b98c9a08c61008230a16f05cc0e7c5ef039d42d62d885fb8bd217ea830c4070576188415c8019072d15d62da857483c3069c0f4817503c13fc62df906087af080c1eb40e18bea03827f7c5f51fdd3f962f98fe488ff119c23f448588ce1212388c5630e2105562b281548c0317c430045fd8be217f22bdc55f0af515de2af857689af11ac26b448188ce1202241c4670905143e2f9850e8a2317cc288450d8be61432289c5f30a2514562f985149aab00846aa4fd782f23f5a0f2c5f503c93f0e2fa8fc283bf17d40ef41e18bea07820f1c5f503c511362268ff08c1307b43044fd38bea3f4a858c03d09e142be3328734a15b030c0e241e78bea079a855c48f0b4942a62fa80e10172046400f817b1fdd42960e685c909f9428e00a816690bb05b420fc5b10bd2064442e841ea1231ac4241480182d62002847c5bd0d121cca3c8c55d0bc61e42846c0370111422e09b8090838302fc0b281c082bf070c0e2816502be02e400f50898be612342d244ab8cca12aa843c3b907823bd283fc7e10f2d03762fa80dca0fb0f9c0b68708a0db1c4c39a50678bde05ac0e750658e8a1d0c313480390aa200a554c6af1551418e03889728f9f214c3e750618e521cea2b6c55d0ad9414e24584a8a09f203c3bd45798b6e15e2823c73b0caa1692818c6370c4d3f060b5818c8fef17bc21c8fc08f031fdc3c0480f90be203a815c06b00de2812814c437201d15e62af85788aeb157c2ba42fb8abe0bea423c849108d409e2c885a30e6d408e39386730e65406e80d87368af31c842bc4fdd9e4a09e47ee501b8d5e1a9c428500f84520f427fcc5471fbd1f0e42487c29feb1e240c64ff18bea06040d981e69fb30db422c4fc7899e17821edc0c7038d0f661ec85a307b53eee0b587088f6317d43d84d7586fa11826b7c55f2045356e1e784010faa1f8642d87e09a9b1574237856a9a7300dc06547d390be1f4a697c46f1f15206e42f881b0b0d34461d18e7c90c7218c409c8491025312e03681908c13069c3044ab58ac61782559c6570d212ac67df801e80f700e403d8fe902ba22d605c81c4855317fc55882a90e6a2ad445a8757156619cc5558aaf8e861d3a556c7290e6d2aae33f8aa98d4e189a553c46f1d7d2a962d7853b0bf51e7e3fb879e94a73abc75d83b71cfd279e2ef874e92af1e641e787d790aa1f5a42ec82f0f1b21543c648518e4e1c9431348178e8e1d3a3edc16d085620023ddc5e9034a17ec415885f02d610bc3dd47958fb61e52400c5b10bd2069404981ce8fe30c247bd47e58abe15e22bac4790ae91f462a284cf09e11efe2af85748723053c1c840939fb20632048c0910016024a3d2c6510c6e1f923c8c1590add1c5e2f1855d02d616c42f7879085532ad41548aab0fe2294c0d284330e422abc3898aa70fa21e942ae85ed116a17fc55885a90ff6279c2df84610e2e216c40b856f02ae070c0e48199033606ac0d480370f7d1c5e2f687971002255c0e880d30eae1c5c559480186fa1d5c55947fb8b5215740b58159039e183c2b747f18e422abc38982a915562a9c3e887a50aba22d42fa81a71fe2070c0e28ab102ae16a42b7881710b61f543048aa907061c8c21687dd13ce05b43f7c3e5079d1f762fa85bf02ea3fbc0cf809d00aa05723e8c7d103da294a3e8c1fd156207dc0fd89e712ae05ac3e847db90be20aa3ddc795039d18262fa8447030207820d8c5bf0c1103860bf80e081bb06c406e81de8e1316b42ae870883f317c40fc8ff085531eec52982a903ee279c0b581fb12ae1c8455785ff15621c4c55387d18bc616a42ae81590ade205c42d878b031a062c1f2806d0eae2aa45568ab30f9b1ca43e5c5bd0d121cea3dfc177003d17fe2f885bb0bfd0aa60d6845b087e11043a3871b038607147dc82a908311ef642f885c8f7707b43a3871b0886)) (q (ReplayFast.packedGroup 6 0x5ac39487cb227a2cbc7ec8459118e14ec0368b0d06920aa420f868708660fa458b456d8bc644b44b689730f2e1e6480581590ce21e34415818b0ada127c0a547fb8e5206b43a3843f041e105c22c86a70dfe0af4800873a8bd3178c2f4872912f229bc5aa816b14ce2cd487081a50866402c4158571167e16f439b8b210e261fea533c729035a1d1c21f8817082e2c84389869f02b22c4c314806d167d20060fd81ed222620045048a6d02d62d4c5948b4b22262d1c59990e10f321e3458f815912df0f940c6480183f607b44008a0b13ae283450084390e4605cc50385e3226e280c4ff81a521da1d041c187970f321f8433887d708020f3c1d983b10add20060fd81ed100229ac5a78b4d164e10e4391816b226e2cc458e90e107ca0e0c4ab480183f607b45a388012242447c533816d0e4610b45318159118b0f941c1818d079e21963e98788900307b40fd8b4710ca2004462842708a625bc3a687350d621a2c34486fd05520244815913f000525be3a786b10e2625bc83381a5164a2cdc3848b1692df178c3cb900b0ce220ac2b7896f029523160fd81ed168e219440088c50e9a2c6a88cc05721192c6e22c89718dfe1cd2462c16b0bc61d3c3898fd908b223141bd82a900d618a40ac8ff7162a10a458b496f8a6a056458d480192de44644b8896d087205641f28800a27f14d429d8b3890cb05ac2f1855d0bd225e45aa8b2b166a1c8c3a0843921c206943cb8799201611dc405880910562194264848902961d5428b85290d7e14345a44b47902e1c4c89b8b4714dd44de40b871b0e8e06b435886a721ba105420c8441057a003400c80a12267059c0e350dd9f720e540e38019001e032a5a3cb5516561c2459048c58bc605ac4628b0d02961e5c29a86710ade056459086b116352c360b58b0c962716f43e5873b119644ca462c82b105a402c33881d3118a15ba463c37b08b123160698ff68d0f2d04589853b0ae2034c41a878102291a0e21d8b46841f0db422084588297178c2fd40d1a01620ac2b840b783fa444c341868714122d2c8888b3d03da29b486e8b2916a605ac29e806d0dca02dc59990e10f321e340c58159163d02de0b5806d0aba231c46281ad0e8e10fc40b8415082e116458f87130e3e0e0434f834902b21af4314818b09b217143c4878b0f1e052c80586710efe07341078117019e034423880b6a1bb01b40f68a6d16a644dc59990e10f321e348578b1e8d0f44fc3438757169d1a1e34190dd2226178c3ab911f1682446429c806d0ae220ac417883520161e343c0816b0316055c0ac91410d0e2c8a8a0c1ad087e071c22c80af0692045a86ed11321ba44fe3ab8a0ca1bb1d5c86e911f16822d3c59b8b2d0a72178c87e90eca27b05ac2138445161b419c0e981a501a62c32597cb4121c22cba89dc46f1f5944e61c6801ea26b10d45a3c0d303a51a0e2de86828e2f10bc0e84683a2261c5c4648a09169644440f68a6d02d62d4c3418b290e521cec39b8b1f0d1e19e438981590552181403586ab0c52179c5a1468382d617bc2ae86e50e4610e489b8b3321c21d043cc879b08ee20243bf886509121d5435f86eb0dda1b045a391350e9e176c3a285150a1a03342a081150d7a019c341863f098544de40b91358e261c2458f47178eae444c89a8b4f141a446488f90dd0e522cdc39b8b23034a1c4c0ac8716a26b283488990dd169e446488f8b2d166e178c29f81a5085617ec3ca9066a1bb205c3898b4f2232178c29f85fb164620b40ac90dca26719e4302470982d605641f2818d0e1244c63c485c520161fda897c23505251a1e8708b168cfb19f43438626a25b445488c90e112e144ae31e91298d32189a893c235053144961b384588ebf003405e9024816f1d7c05b50eb81aa43ac27f51238d1e1cea087c10f039a02bc0d181c6a24307b4532511f83da29c288ec2b5082d446e06a810ea1c30694870511983f625ea88bc1fb125d25be0fd896ea22b07ec0f68944a227444c50385b11695444e2d685a9141144460fd8976a21f01ac429510d83f625d2885c63f090515ae2b5881909bd43be87781cc82c7058c2bc5109891a1432883c043090144162d1819aa03716fc80d510381aa074227dc48b09f544062df868b0e75038e071801ea1ff18fc24250d38916434a87ec7950bf543ee0ba80dd01c205721c7c38f0e211a1634286268c8f191c42750f98b46067a87bc813106143d60ba819ea1e343c42b750f38ada43c6338882d0bf543be2c184fca1db10ac0d290b6a1d717240e650e9891a155a873c6990d79439602b8292a1c71a2c39a476588de179c3b2856ca1c310cc833484990920a6a408c16b01aa062c3c68810a1bf027406550dd8ce215ba314c6290add16e62dc87aca1b708f43968662a1b31a3c3428482a1af06b43a390cea1ab015404550d381aa20fa868d0650bc1433e3a785e10c7a1a7435e50cd954a130a865c2b3082d43267df80caa18f161c40284a8a18b06cc0f350c18072022a3b0c7610ad520463cc8811107d42fe2db85790e42055c3df818b08da160c25350bd81ae38ea811d023217741943a750af82da0f940c848438306210a854c5bb0bf9429631f884ea0ab402c0e64819901a206205cc0e1023e02e405f9054a10f02fc0e450559fde40a60bd801ea00b190c241485d8ce2200c3c6856f0316) (ReplayFast.packedGroup 6 0x1af21afc2c906bd475e32e824c824b17cc2f884bb024a15628eac4bb0119090e30f8243003d338632b824c9987015c02a8342997f03546324cbd8cae015c1264cb58182071264ec05d048d31166568ce504a6330a621c657239130fe65a8c3f188a338412a826d188530fe65a8251194a32a412d8273193a474c61f4c4584a2094c1338269197e474c6224c4384a232d465e91d3188531de02b824698d731ac63b51d380ae474632b824aa39f17cc8e78ac70be6473c3628afea39f1b0c3608abea39b17cc5848ac50d8e2bf2059c0fb0165472e1b28458a137426c8e351c98496005c31351c1809e47028adc65d049533760278230997713b48ad4c7799ba0bc463b46e989761562335c62f0dd2192c33581fe98d717cc2fa82eb05e60bdc17e8cbb18d6017404e80f6a38f014418791c0a38b2ae4563843314a9470e32885f30d321bdc36d51c18c9e08ba8dfc09d01dd46f6294853f15f946ee415814b8b52052a8dcc8210f6946de02a80ee9e1b19748404cf5805a083265accb519ea33841358ca89adb16fc39d4ceb87620ed47854cb5996a33ac1378ca4996b099c13a8cb49a5b34b4137826d1ad934b678682791a5946d613582711a8d46ce2de85bf011d46c6031805d0a1d2d1e34f82db21410d7e04c835e842300b41084483a086120c01e829a86bf1a5c179835f168e080a8d7c335057946b68d68e6107763baa8d6c3a50746392a8d3c449234d46ae0fb81c8a353122c29084fc89ff1b1429384fea34f07cc8a851a3a34630442908c2082a305441ea8394981714cc60551a58a3a148c6074c0b8a4e14e460551a38a3614b460a51a18a1a1454092855a90af16dc42b44b9897218e401e8484a237147c88d456b8b5615aa3cac57d0b0617ec3ca81cea33f03240e3519d807a18e425c8482a3370c7415e4ecf81861af2699c37d22bd348e699826b04be09dc6914d339d9e09c412c8d329d9f3b3c69351999dd20b5c6ec4f4b9e963d7c78382c51ef13d2e7a582c705a23b6a7a5cee705963d2a8cbd1971e0e37a41698f78a32f465c6ea82d11b4d465e16b82d51dcd465601c808e9b37366c8ca8f5105ae36da8cac2cb059a376a6cdced11dda0b3c6cd4da59b4a3c141668de69b4b0b3c1658da49b833d746e082d71db1464e0a78398a3230474099850ea31f096412f8ee0814b075c05280ec9ee707f43d64f4589da155a771cf451dc60b2c7b94d87806200d40168d86a1e316a4878518d8f0220d259cc5a91671462e6c682cb1b152b2e4c7835515954626215842914e528fe14e8a3ea30f2d8c14e8ba69d9f09947614a3f86963b3a144c289043924de49b85350a7e28fa49bc93f0a6624da8bac1ed22e9461627f91838b8217ea8c0c1ed08b945fe02280490aed449e0d681c6905b449c416517d835a07122dac1ad21ba105226ac4d5003d0bee2da82faa2f716d4262517982aa007a8bbc2f105fa3a82748c2f51d21421e0b29086a2eb069c0e25173813a03c28a0c53b228120de05f88368cd719ac8b8c8210f5545be0f9844308b945b602081c8a2d7106c7c651698182072271ed1691c7a0ea41d28e7ea2d338fc75583bb1cf544860209120a0ff41fc200516787261c3c8b2c70b0e9d45860f69160a2c705ec7e15161834e070a8afc1fb08b945760fd8d30907b1dc441e515b8a0e155a8acc00f214d455e3a38414a2ab06d41ca515382da05ac53d502982fe40a28a8c0e503c5453e61686c51721453622480e503c9431e2f5848b218d452e31086bca29311dc3ec50a380da106c68f456b8bce11bc2b54e3d9c860e8c71e409382e6024c85b4d9fa07a36666cc90a31b3e3d0c16b8db4a1470b1416982d11b753d3e35986af0449367e16582cd1b9936666cf8ee11b320b3c7674d9f9b3e365c16a8ed49b3f0b241638d9e951b3df46ec82cf1e9d29de00590a294eb29dc53a843b08622a3253aca7508662da253bd149085a10e453b5149886a10a421b8a96a28f2d945d4829d16414516006801902cd3eee2f18fbaa28705ac0499066a28301b420f513f8caa194c2d2512da25a143a89ec5e30add1d962978764a26f16a42d685ab146944b619e850ca24f1fd426e48198bce137440c856e9a5f0e0c20d8d2ea2230e0c4d15063a0c64442886c6b10d66032a831d063074e4432890c64105ce0892888cebb22223ab288fc7470432105288bc00d057944563a3902b083144461d18e84a21b0ef473d50639d560eac73f502b85be40fa800c03f02cd3e2e73185691f152d1e82487c69683030c09f4b398f2a052a597c06b20c52c962de868909792c7632b824e963700340454b13888a1162586c367224d299e21f8458900314e45a047fb850a1a422b6c353022902de0fe80b7100207b488987290ada2d445048b4b222229b45a987cb0ff605ac59e8b33163e01b4870815912e71e6442ec78d031515b6400872903da15b450391171416275c50685e30f961fec5028a030ae20694219882b2016074406989fd0f7311147ec456d90021ca40f691130ada44345358b4f169a05ac3e587fb163a2cec598806d21c2069421987410f2e1e643f0878d0d0f062c3dc81910bd30e7c200456d8e5207ec0f685e30bd21f2c3fd856d222a29a4531853b00da15c40ac882d10ba20ba2b6c7290f96178c0b5856d0d0e402c415814b0ae214d43588b388d0f)))) (q (q (q (ReplayFast.packedGroup 6 0x33aa071c0a10195037e06f80e2a43f08f414c521d8c8a088a90dd21b086610ec5b8521b980e10bc5ca4d6f9f7e44322bdcd6f0af54866075801ea2d307ec8b450e5a1ca0a6a90bc42f23b948560fd8d7497a32f448708bdaa1cb43940455207945e481c2178a18a40f250451792071431484e4d780d517fd48461b6845c9f87069c7e181e3013a05fa874c4c321d21302907c0cd0a2948362888515091a156a905c96900da2bba2bdd0430af5482629689b8a40f069406981d0821f05ac0ab8189021d115e0fd836b08ad100e20d829d080548167dc914b8c2e452a901c00b001a03b2800c1c320020712900c1ab017607128ffc4690ac216928f3c319062e0f826eccdd90ad23602882c58f2209473e2ca8563072e0f7a8e6cf751efa15a472f484f898a12fc31c884e8ec3015401b808c8a3b14dc299851d138912962ae85e7101501e63b084a480ef01dc00080789fcb03a47f248a39146007a8dac9e7196911460c0845103c905fe0bf814d003d19ae135866a8ecb16ac3b240b9826202e287dc1eb21f5211631b8844a34b1a7c8f351a3a39e47328cdcc0b234544d629391a4a1e309bc8da4ceb8bc643c2413c3b919d513360b9913488cb1194266464387ca209a2b9c6430ae5446614191188d431a848cd428980760a227f5c0a71fd545360f9914ca0270b6c809476785b61d9a2b7c1590b62178c2b7881521e7402c833480d8b52178c87940e183d6038226ac5130a22125426a44df8a6a137c406814aa20706cc2fa91028adb01b42b65151899646a259cc1eb034e4542484c1a7234d1f4e23381fb0fa607240088327003a215c0b347d383f61f4a193c1fb1aea0c9c59c917c864f07ec6ba86230c4a187c30c85bf064e118422d836b121247fc8ba8452a3ff04b40cf817508a51f4e3e98460a3fb279c0e24fcd8b6e1efa6e0c5f323d9348e36e85149673188c30c8fcc864f188c30c832703910e2e6918b3907163b341348d3a9b4b36946e047d385ca188c30c80c306fa1af227ac37b0d160a621ffc06b083d0fee2ef81fb03850f463e985cd07a20f3c1fd83ff04ae3b5226ec4cb0bda1e243c587bd10361fd43aa84f509b947ee1bd8460881310242f051ed88d615848f251038e8e1782486c4332205241628b8b250d62240e481851b0a5a2412481c90d0a42240a8f0c46b0ac2069c2f0482d8bca146c265882d0295203640688309d9f146489d4b399a46353c77382571e492c962338469164923ce14591e0919306944b9477d919204463ab86271672044400e88e71a6207241cb91211c790c9e8b48ece8223189c3ab86e508ce004400e815711ce215c49181670b52178c2df845b08c20d248fc91fb038a02bc19386dd12120e544798ef102ea1bac7f7819f019a0474033888302221df4338856f0e261cd417291ec921316fc3948737087e05e47f88fd720be0f7c14391c891e7007400d8395222a114a193c8e708d600742348327088a0dac2208449064a0e544798883120222cc28a8383121224728fdc42708ce215c49185e30b52068c2e985df034e1d3c45987130ade20548058f8b216e23ca7c5c5bf0ac211a439481790b492ce631381ed03f607dc2338011003a239c45988831136215c0b5853f0b62248c0b3814b1672056441787130f1a205c0c683971f0b0ecc1d08f8a9673178c441889b0a7e056487849739672073a484c0d51bf9232631388c911c600740fb88931f0a23f41cb890911de0e0c1f289731cc3119c42b49739126238c008801d123e059c0ac8e609213189c4648f8511fa07dc44988e308ce215c48f89270b5a056439481ed03f622bc43f816b21c224244b94f858c4e23240fb889311c6119c008846b0ac2007442b891f02ce05647c28a6723f231ec8f251e785b61af28f2c7471f1f06b42f04f85802200740b38747072a06b40e38c83882a31fe815841898f731ec64183af18fd2426036806b121222ec77ec5bd2245232631388e308c2189c00891f91f0a00741cb801123f21b9422d88c911de111446b86dd124e1b0c778cef11f1e3bf41d18f9e9f1f0e741cd8f08919323f4008801d0036005c1c18f8f23ce232420d8f811ea20f8c14e88bb06ce235a7c7c3c3002e0dbc1b288bb049a235c1f182291e513e1622d89270dca007400b8441087e235c36e824f11de0e5436191e51de33bc47c283af1f1d47e6112836f0445479649386e50882235c36e86c323ca0e6c1d18efca3cb3e7c1e38f38a35f110422e48558a8e2152676c23508960f822b9c5730909339639088168d0b19ec3424cc7814e1a848d74c6f83ee1182635cc6b198e33b41848c6e994b32946728ccf05a23282672c2c723c932966728ca50596331a815c0a12056110438c51f78016004c065504d808618fc82646d18daa1b4431351f581aa29828f9c9af0856269a8f8c757135947be59a8757166d3d162f985f11e89317e1668c5ea3db0a3c1bf4c678cae09f431d82210016092a627cc6705ae313a64bc0a12055323e19c82988713323c64b82d1190d08061008388a23304b488c51eb80ae02228f4c61b0579479e15f8623003d47961628caca3c7028415c51e18c76010411051df85220aa262dc6570491314e8ef8c5b18be0b4462951dfa3be329416a8caca3bf0b4c16b8ce4a3bb069483351db8c760a3401d8220997b0a1c65e51d98c36) (ReplayFast.packedGroup 6 0x172c0ab85f3099e402c3de81c70bc2074c3aa80c709da159406686bf09a920461f28f108f171ac43c585f703f6205c35b86ab102242bc672871b0b7a2b7c394873b0cf218145f4c77d12512b7e2de871b0bee2b7c5f4877c95bf1c4c61b8adf1e2142be3c586b103f620443a386bb0d5606b440b875719ca42bc21f841724f21ca42de873b14ce19e48f38605226316748f650af8e2616f456f8f11124218145f4c72725292b7e38d83e507d223c456f86050d0a4a72408c7470d761aac40b8713035a2fa421f8417215e339494092790e524264533809123ce165c2ce90930bc2071c27181571022274c4e6853919d542be0d687470d562fa421f84170d76205c389875719ca49e484c87290122299c8f385970b3a178427191311022272c8578968a263305c57790af87d23c425f4c8170e2644c4672928117d2274c4e6853925492fa638985b102d614ec03692a512462fa430283e5215e4a8c8a08789185a171480584cf092649b426680cd17221b6428a52819376307460c853f254944c638985b102d61d5c3909281254e0f9438489cb00da44c2953c9a517ce14ec952c15919d54a065ec8709182d2176417815910b944c6857913122811dee2d8816b08761dea408c53b00da34623bdc6c701b24a02087c48b0a4216c40b5806d01aa43ac951881109fa1dec08752a38b6205ac036914101aa1714936483f8a5203542d78571091620ac27e880f107d4a862948c32a53f212c174529d8e4e1cea94dc01d0022059a94cc0110c4d2bae4b2806d15d54a5e11c8298a52b19e439d44ff901e402c06c81cd0b9213fa89cc1a1082d38762208729227135e66bc81071c39467e2b2856307291e2e0fd878b144a1d5c3588a228f1706b435888170e261aac35d878b11ce26745e78b2319ca181429f83571792052c675883502ae1e040e380af09ce13b485b811317860334676c4930a1d1e2e3a386bb102e06b43ab899b164233943c59279082e106421f845520a2429c6cc8ca50aca424a3c5cce5178e1d1c35581ad102e239430287270e3616c40b58441082a4a546769139233e1e2a94acb9f1f72429c21c81c70aca139c27685e10be634042948bc0a5271a3c26250eb8a52402c4078fc50ea643aa8c2c6c70a524612948c3e710654a3e7f1832921954a3620b85e106360c742c98514a0ab1dec2e29054a5033cf40e9525f80d64a328cfc67125010d660c58157038e467c057811706b20d5c1544ced8e5210fc0d688e519da2b5c035818b02ae071c89cc0bd018e210c1f083dd047e44e2676c8e50e5206b4676928f0316055c92f81c6a51f019c0368b0d0d1e2eca429c07110a54a361f38190a1f305ac41a8781105e1e34415900b21f20642945c5b102d620d43c0882f0f1a20ac805806b21f20ffa944c017003611a4076850e8cff19fc39a4fc5901e402c06a81d303a2160c7e2528782d6074a942c157224d1a0634086750c4d41662b09058a5073fa48685281a24e205c0ab8713227949fe7f485e0a4fb133c2884939899e24e428a527b8a7e14a45f150b78a5242da7e3c5f31f8d49e634f8c97057a49d68a29126a43313b4273850c81d303a490c5183a1c243b45ed4bd397a643845f448398ff220e2875c52921d543e6087818aa1df01b40014717834a1c5a865c4cf0a82442284cc44522490c56036811485f7133c2a082fb221230045c780b70d7e0c5227ec79b2016204c415918309f94016217831488f314a42f285fb1056402c40784789f7717142fd44798996035487742fb88f20bec0df84f0862b0d3414e83149e7b1e6c80588131056461238bc0d30e2d3c460ac8fba9ae335c478882571e792ac62cb81771561163e2c790f890474264865801e8fcb02bc93a4573808e15ca3dac8230f6915de2bb90050fc949de022821ca4eb04f40a280cd0a2e13f2939c2d10cd549c612e91c0a01f122c28c84a690d705cc21a900e8a8b15144354bf197e214e42908bfc97e32fc42938bf4a4df06b485650b18bba42c47f4526d82d63f6c0e6526b84123bd2934c055003d499e0138212a20f43fc27844eb89d6441a932d00d0229255e4ab81d0a4c714ec08b5261834a243292fc0bd018e210a7dfcfbf09ad497602e80ec89f7146427d4a3194ee430249cc5930bc124d649a852b0a7a28c249ac9350a4624e292dca37148a149449f52598586432292bc3b30742100292ac6a509ad42de06a8112892311a42484fff8176210a4abd00d022506867ff81a0894b132c25242f98402013c17c409382d6024c85b83a512ad494e2ef81c6a4a3010490e524f9f420eec77f51ada35a3bd47c083a91cd1493632e8514a4970a841265249a4020572691c61f08d2188c2358d22a48f116c230836d08a5491604e924380aa03b2920c3e107b21cac1cb523f93ea01bc49d523d896a12cc14d86478092191a240c48108fe410c01e8639053548ee31f847ea47307f42305237808a088a91ac63d23493fee1988ffaa46702740765231829e0e5a917cca51f7d48b6123824900c20a82641c1bd0bc1301e3a38c8297db02b41604bd597aa10cc2158bec97ab301c21c8bd49ed33db41d28f68a45716441ef5229887e3ee2282c5050bc147ce2c7859107b9267e8f984330872267a913c055011105f61ec83e102fa0e5a912c23f07c1488e2c585e09c7b408471e52218e26)) (q (ReplayFast.packedGroup 6 0x3f5c0d887291fe22ab482f828f23a60f7a270c6a5057912ae3a39138895307dc22d44a78d82381a004c1f70011122603f8fe888f7074c0e8857f1f7511c63cd8f3d102615f42804465830e002220fc5bd10890ffe2d4913c871f07ec93743598e560e3a17dc1190ec107363528bec82e3402486e41178b5a1c22087c5ad0c5101a629f853b1829002626a810f00121ac4034889b14a214fc08b85750b7a29340a5882b201643b4514872921a5045e528853f034a28e408b879720161f84415857102961aec2e18a4d141a46ec5128a29083610ac39e4117947216bc528853f034a03e42fb90ed240e28a4222909908b202444fd834900de199c0018559099e46ec526814b105620bc418880f1006211c25484890b06291c35f86f480d31ac4004810f09aa01a42ba81170f36402c3e1882b02e23f8c86586bb019a3fac35f80b7200a073429f9141172d07362a090cb1fc6052c61b8b9106ae4a3c19e8f7f1e920fdc7bb417182e214fc9504171a01620ac3cd877f0b7a16c40a58c37185a035427e8f3d09121bb408a806700d62c0c34784c509d2130a08bc57502d6069438b90ed039a033406a8fe318662f946168b8b0a7e42642f18aff17860fa41ff40698b6205ac3588009021e135460e806902e21e643cd900b0f1a1dfc415814b183230dc491806d09fe062c6168157099e1aec05b8357022a045c06680d3015e2e44929874f0d561c6c3028e1d083d05c660e806902d6069407c85f70e2e43b48ee81cd17a2109c06680d502e2133c17d84650e5211641ac84710e9e1cd455686b70e8616340be85150cba1fea238c7290e261c6c952817d12462e441208fca86b3133c2d88bcf11ce2f245b3814b213220bc41a8ad910061e343c0866709520d6424485df0a2a1d3c38d8e1c88cb16c40b58bd3174221740a5441f8926145217dcc1d17b630645bd90990bc62bc420f83e9176905c62ac8be5171642640b7c091000501a62d8816b0b6e15e43908157155a01a43cc878d03163f040368bb507ca2f6a034c85708ce16dc3908aad02d61c5c876918317a212aa004c10f034a1d5c21986b108fa00240348a4b0b52178c0678a45099e3f8c865848d0a821aec06686bf016e07443cd87c3200a05bc50b40cf8866069406a8529102901a600484d5021e1d5c358847d08661d040d2816b0b6243843cb87990f361e7c3f0878d0f86219c06784cf1fc6432c24685410d76033435f80b7200a1d5439180690f222d940b7d28f225a1162034cfe3019a1aec24685bd05f62f9c0348aac819f43843cc878d0f2e1f84067852918561e445e040cfa1c21e643c687970fc216c40b585bd08661d040d28973124230ac06a877b09fa2e3c24480690e9e1adc83287270cf21cca034c9210b7a1c7c5e3868700ce01ac580868f06ce1cec26284c3053216542cd872709c211ec11b92828013043c3ab86b108fa10cc3a081a509b217bc56f8897112a292c51b855d0b52178c29d88050ae21e544b9882b105e16140b8816f20161ef42e688030eaa074434a80cf08ca00242388069094d2b7e21987410eae06940b585b121c21e5c3cc87e10f1a2b7c29d806d12e61a1c5e34adfa1c21e643c687970fc2305c3c88bb288fb16dc39088570e9e119c23e890d8e6e1c9c8324815921a1e5427e48058b5e069427f890c8f2316c42198741034a05642b792571f811cfe2d784fe8bd3106c2f445818b021d5227fc53b01aa2b7a087c4d5021e28bc2d8873f17ee16f43588c090a7e15d460185e3029613fc5ff8fe3091a1504066912f21f11cfe26a810f145e16c40b589010a7601b42558c03029620bc3c6818b02b22eaa255c5790b6e1c8442b81570e9e11b423e818b20ca1e3c393880509561cca087c4d50eae043c3588a2c821f1d5c26a816b0b62043c2de85750d6230045fe88151056052c58690cb0d7e43ac3cf88670f222f5c21c87230eaa1cfc3a787130e122ea23c8c5b1155a1c4c3c88ba8a1d73f8c066868303a62dcc213928f08b12ff63ab900b21d61a0c5fe8b731fc6432c8a0d28f17eb0cf422c410f8b6205ac3ab84d5021e1ac45fa9141180201b40a5882f0f1a062c0ac8ba8821f1d5c26a86b111fe2fd48a085790e42215c08781bf02ca1d3c23e8bfd0d561aec81684e920ca2cd46d2849305761b6480150d3955a1cec38d86791f9515d63908574948f434c0e6920f148d2f46036806b17a22dec84c8af0983b14fc29d8c1ca37716dc8dd512fa516019c9498ae689ff20ac0b584ff16ea1e2c213853f01aa178c945912515cd2c3629f852917f908ee2228367225e2c3411d803b011546ee3908aaca28314fc29d8bf4954b163455250af8b361c9c39291ed1f953c468cf911489ab07dc26a4e1d8db23f2a676c5290f1646ea56fc48b09f91e2e2948fc489ab06b42fb878b0d62205c35b8ce50e261c6c35586bb09aa29445268a0d0efa07ec4a0853f06ae052c675883502ae1e040e380af09da139c08990b7019a33b452344d58f161ac43a386bb0d56205c38981ad19ca1d5c44c8a4b0c0a07ec39384d5087e116420b90a124f209048f3831d1c3a16742d08663038e24e433c815724b633aa26ac7570f161ac40fd893f035a1d1c3558817113218143938ce514961c4c51384d5146e20fe2de929489ab10e439181730bc6226429d883f0ae225cc6758a451056) (ReplayFast.packedGroup 6 0x69c0f68757139645840e28a29a28a00fc88649bfa1ee17ea4dac979137d26564da87cb1395152e2a590a883df16ec0f787ac921b24343a749798d62232e4e589cd0bfe1d5c4e448c98c6e1cd244bc2bd08820afa1dfc3bf1c863aec1dc8eae877f0efc72083b31c890efe1d883bf1d65218e431889595d601c403589b490c748fc519485d85861af23e0c2af049a01842d24213a136084a1e0c3c11d4e3a4470343c187820bf41878e88878337ec17b8df8875b3a941298e8c87530eb41d483c1077a0e8c73343ad8f82217478583ad1dd921761d283bf1de51f067248e4d074e39421e0c3a91cc60eac73943a987820eec1d48f908ef3004c006808883c3489c02a81e101dd036e04d83d701b61de43e048478c5e084a102c3c70409211612a8212800b08bc00282029063205c3a38d3303f6457421f8219100920562d98c4a8ff3179429a90b48f7b03248ba479580aa45ca0d7c1af03bd1e46720877b87223aa23b3c1eb1fdd056e0a4815a8ec31a94874855a8e5726ac88889988e1307dc0e746f58036004406546a58b7a16ec2ad44d389a61452351c4a31371183e00680a7253d168e8c6811289130a6c1498057049d0816158879319ba1834102447f8a4e2652239c22915a9074e385839281bb069c2fa85830572172406e8597034105de0d28173085607520b1c1e1034e07b48b0916303a50586316820108e61fe43d7409f9cfe0b1474c4085810a3fec1744085808a212a03fc07f1de63e441d78f8680ff01fc785839d1f4101fe1cd83a31dfd01ee0fb846100fe01ea041c1f708c201fe1ba85a280f707dc230845b0336109c2df816301060214389871b0e9a05dc31186ad0d561a6434e81cf00f605c4402809f0d4601fc0b08757133a2eac5d08bc9151614fc0fcc173119105860fb846108b60c942df81cf00f6027c0b181f9178a2a1c4cc8bb9163e2f3405885370ad62ec42448d6d097612c48968bbf0d82035471d409f83ee45840ba81610d2901ee03d812d235501fe0fb8461010a1c7c2df874d02ee188c34e81cf0b9a1a6435586ad0c361c6c041845b033607e40b8809f100a3bc40e291ab0dd61b9c0d5815d00fe1e442ad8fb31f2e0e6c7d2419b888a10fc27e409f83ee05dc35586ad0b7e02143a686230d3a073c01b80cb013e070c00984610e3e173434c808308b648144028ef10d461bac1b3808d091235b425d881482ef02143a6871f0e361c4c04181f708b611842df816303f21df430f87271ada1994328867b0caa19e43b082e522423f3c35e837f018e13b427384450892110489681cf0726019c04681770336055c0de847f1de21bac40a459f870645aa23fc47f178a2a1c5ce8999179a2ec45df855d02e61c8c2d5853d218d11fe3ab877a810b020c2df81f90e9e1cdc39a87430e8a1c9c31b877c810707dc22d84610b7e020c40b874f0e6e1cd42ef87430e8a1c9c2c786370f221a3c0e287bd010a0b941bf844920ca1e54472408383ee116c2df871b010605440cd922920bd020e3a6871f0e2607dc22d846102c607e4402860f0c36188c35686ab0d321a74041847f0f22167c7f88b511852306c61a8c05179634bc5f5408383ee11842df81cf0512116c0b181f9091202140438d6d06fe020c222872a839f06640cf81610b2e16740bb927e8107109c1a481f7010612ec03f8085096214347f4837f03860714222844902ae02bc37a81cf0e121a940b98be717be20b45f141cf966a2cac4bc8173039d12260fb85950b3644142c790cf02c212222cfc74d03ee118422d87670e3e1c4c0b181f90f2235b42ca859b0b3e44142c790cf02ae40bc8d0807b037a154c8cd8da519d62d323c8c5bf0d220d9c14790f50d45183e0fb845b0e9a201438f871308c216fc0b181f90f221c9c6b6867b0cf21d8417291211f9e1af41bf8325088a1124307872a8ec3187c0fb81c5235617642e981ab02ba05dc89f460f8ca2187c06384ed09ce144430785d90ba606a4558913e8c1f1bd40e181570c1d1cae3b08b508deb2a5437a8a6e8c1f20545f880690c1e25e43958968902b326464d85e080d314a40344805835a31fc8be47918e3e1c6c0fb84610f7a1e423fdc51712e51ef694c91f88f231e443a6860503ee116c00d87bd0f2a06b48be844122291ef62fa91e08f2b23fc22d84610d460d941b388cb0e5622f23c8c8e50c091dee4ce8bc90a7e33aa3b0cc05160a2f2c5f5873d88360e0c1048eec8deb1bd452f460f973e2f1c876860f07fd1cae104841b1cfd1c265d48bd715ca08241f18e7c8d4b1a9452f81cf12d11a9637a81cf13361a944d246f595122a44352c20908360f8c77a41cf834a073c3cb879b0ce21dfc1ff90b718551a8e27e84528b4707dc230897106da35d422d874d0d621bfc6b68ff10b4616542cd910502c2432434a917d08a51a560d3917521be077a33fc7270e4a189c302867e8c771a7c34d84168c5316fc39b45cd807647e2017c03b0c76088a015cd87005635f40198da2805700ac0178e4e8b973b7c77d825f1d89172635182ba8b0b07b474c4583834e07ac65a456d8a7a15b218ac53b0629140e29a90fd0999074e800917502ca3f0a0e8c1d303a2160c2c285c90b96140c431875488f720ac23d45c387760ef41d18e531e4e086478e457f894211ca2bec2dd205913fe7348e6f077a392a27ec5bf02f2))) (q (q (ReplayFast.packedGroup 6 0x1d2528d2370391291e81781c88af715ec4dfc2c3205d027e04f89bf148e0b541648e98948f36441638d8c948b0b0c81649bf813e26fc7494839907219ba4dfcd8f059e3a9204fd121148a26fc163809e948b44847498e7705a23a62513d0fb22c126a6190925c8fcb16f486644518b7a1ca489140e581ca114226dc48b09961f9426d49a58e261d3a478cfb90829200e3478a32836b06d485347bd8e2e14d487e458380da498a2bac15922850fee2c18be701c62a442ba89a503f6066c5eb81a500f6289c2ff8beb173e0fec389856f084e116a1fdc1fb236a1d3c2e885db0bbe0fec81789a920c5160e2ba89a503f6066c42b8721210e15e45cf863f236a0e4411290628aeb15d42ff8bea8aeb2fbc2c1842701c62a4403d8a2702d61ef45eb8453034a43843cc900b10061e3441587f917be29145ec857511e22f9c93d8972948b16c429d806d029642fc5f348f1a1960cf47f147bd80f6289c2d88bef0b06038c548816b035a11043a38b6d01a61a0c3cd900b102620ac8c287f917c62f7c2328fc7038620142b18fb88b0b161418a458381c62a4403d8a270bfe2fac2c1846508b5160e2ff8beb17de038c548807b144e05ac5ef87f91056402c870868317ae2db40d68fe1102e18f431d86bc81c7038c089c1ed08b5038e2ff8beb00f6289c3de8bdf0b0626943fc88350f0214d40f688f122c245d4057803f01c62cac05d90291fde0334089858586921182071d16122ea00fc2c187bd08922db42218bd705860a740718a450b09160e2248b6d08862f5c0f6858301ba2cac5cf829d083616123dec44916da110c5eb87bd16560a740f69175017a0ae474c8a4588362e7a51bc4310d8e1d043aa4a338b7a1312283c5070dbd285650a842f0862298250aca5908762b9a322c645246d15fe316857e939b183411840058c9e1a5c1818004896316642c685a10b2644fc14784b10d21272e4e58ecb04ca35c24e5c20704e235c20f4c1e91fdd272611791b90cd126fe7498ea5059639e249cc5f3127126d6296814a9353467c7dc870f0bc126868cf85e0932f405c34f8769057d265653f846f150926162b1839692f33efc2f043fd8c66499a1e6c3fd05fe0f345b4450583b6141244ac5ff162106860d6840b034117a627d85af0bca26fa256c653227e12b42db8484887b1a443948fd083bf04bc08e81de880316dc486419983322dc421f8455033722546984199887a1154213897916d6111c0cd8a79172a28540d28741130a0dbc58885e91d5e47743cb87e108022d8c0cc839d20d639fa4c2c45512f22dac0cd8a15087a261458885e916222b0c38f8b63043e0fa49354985958625e45b5844714f211540cd8a1502d62e543a081a5087a109c1b9898700d647743cb87990e421f843c68b63171a16b4343497987e610f41e184530e421c6c5b18393070625e456183e31f02106c588807b22c20dcc50a8a7722ea261c062806b011235424bcc43d16c60e0c1f983c30e360e4c1b78b1108363e041f2807b142925d603585ad1fb647724a7c15722c124ee05e81c49197110c2238398903b09b41308ec68e1b194434c877c8c533cd412a8f0489ff13fc40e924e8b1f0ef4775443d96c6115439a870d16220dbc1b98ac3130e232c21e894f142a066c3148b6b0b1e0f8c033802f127625961d3807e929f0fa4035893b074e357c017807e92773e1c6a883bd005e3baa21ecb6308aa10f41df48cb96c6232c38682e316211c3639a8b6305861c343f188cb919624ec4a7843d07570eac1d083b71dd90eae77a83ab1f01253e0cc8e6892772d8c4658e7300fe10f621e81b09197209c40e8fa08fc70a2c81a470d8836205c5b845e988362d8a21ecb630e161c3439b85bd16f218a450a87350c3a185c2f4843d0516087c1ba86908bd311541f483e515862dac1bc836f051e10fc4c38b1121462dc221ec70d0e1610f45c68629142a056439b85bd16f21cd430e861709fe053c0b380390bd22b0c1bc898700da357c69483bd1aad17a612887370b7a1bfc34841b1829e3ee421f8396833311542f48a15033206c48828b6b1ada0f8c1478ac28bd3115421383e907ca2b0c5b5836f088e10fc5888a79172a2dc420d8741034a438472187970fc217a223ac0250c5612842b48475107219b2201c2f70d9508ee4cb85ff1392273411d893b0eae020c4e5423b830e100c3f19145047522560d68747102e1c6c7dc8805082908ee11d81ad0bfe27244e6875713961d1c40b86a70d661c6c7dc87f7882a225c20c47e3880608ec4e685ff13921d5c4e586b1035a205c89386b30e3605c460344038fc608ec21f840302ae06b43a38a6712f2205c89384170e3e325c3dc91a48807100c417878d02d617fc4e485b1030e08ec0c683e912ca10fc3a38a6721320dbc0d69279082d100e4da85ff13921ca44e685e5216a1d5c2968994847f1124908423b91961fdc4cb89a90f9a100c222836d139a117c11f893b0476259444a809103da0fa44a784331ab108fe39481790b7e18a488083e107ba408482f823f001e02340ce423b8f9a1ca4345823a88071fdc20187e38c12253a201c985132e26a44ba89cd0e8210bc0d284030fc611dc8ee8083127525d635989748fef01ec4d48a33129e27344d0842b034a24ec0b6899707ca0e0c39183cf0fb211dc3fb4a33939a28cc2ff89c89467) (ReplayFast.packedGroup 6 0x1d5c2ff8449031d0e2e1c589e900da2aea1c5c06b00de284a0e0c07b01c245840af8a2922e906663588b5c82bf39845da40e181c207cc224815f031f0664230417f8a32122c2ae85e708de1dac40d85870fea1ffc40984da82bf07cc7f940e183e611840af837906e603820afc1f3088e11245b787571aea0fea0a6cd2b04ba3b1a070c0e10892034430c8011116e08842248443119e007431288cb0e7a2332070ca27034e07cc070800f03824002070c3c30892038412381a7088607cc2fa817f15724584856815f043a45d4800886b106e05340ef838b20d218dc6ba86bc82ff45840d380e103e6057c856821d0ef61d0439185ed07861124221842701a2055c8a2839102fe0ae4073877f156e283c5b08b5d16be0f9c0b6855d0bce16b42659175015e063c1e88ff4831f109c26e818e8eff106c1c18eed1ea2366c16281df1ed51dee221844901a20f0c5638b7522c22d9c8ba839108360e0c104803f043a3bb23b3c291163a0a6a0f1c1b30e8e110c0f18417168e45ba39fc7210e9d1c5e12a8f708adb05b41c187ee81cf039c3b341e982ea07a226dd00f00ce136a200c721080107560b580d30ada075203cc5ab08de1464245807881a317fc06846438976156a068c07b01a1037e06f85108c733a3c1378e7488bf111422f447b81aa1cfc3c5847a8a431c9c339873a899b111410a43ff87fe3dbc79682531df10ffe1ff8ee504b63b2a1ffc25504ce3c8a1f1d12b0e090f3e0fd846084f705b4948409387ca024a068c0d1016e08ce42b87210e6a119c31c840081a303441e1846108b609ec119871707c60f3c3ab8b2107ca0ffc8f7845307061dec8b043ff8786066a1e7c3c316462cac0cd8b2307ca0f0c1e791ee87c71c5c06883c308920d9c22082a923de0f9c3ed85b10eae29bc0498b20846709ec22d80d107862d4c5048b1f16a20f9459a8233112a110459983cf87061e42119ca09166a0f940b68723084e0f0c3618233079e0e0c0cd8b328467282421387d90fae08cc43087550e822ccc672844322263f04536427b88b611840688d7506f60db44b882a9203e1c8413d8b5314122c7c4bb8895169605b41f3806b0a4220ca13dc71305520f0c13d8a0d13fa27fc497872304520f8c26689d70886074c50191ad070629dc1238f2884f70aa413d8b0f1fee178c83e427b82da0aa413d806b12f608ec4b6929102b20ffc3ea427b855208a41f383c304f51486432864284f7347463b8e8a81a31484460827b165a1d5c1fd8bb5016e28040688a65162a118422d91fb12e2110c154901f03a60fa43b2cea91a223aba290c27b01a2182453889d70eae29bc8dd87cd242a298c05b8a6b14d225145e885210a7648822c2c61d0e5a0e5c1ee427b81a22db459440d181a22d4c5048b2902d61ca48dd8b4b016e2f6c599845b08c211140cc8b1f0a421c7c38d876516a21b0c13d877f08a20de42c28b3c8eff2d445a58a09163e056415483e91f3e39a453b877f0b7a1c3439d477f8552282459e919500e2355a3b2cb53086605ac8fd8d75055225dc1f4897484f746ec05b8a0916962d4c5ed845b088a148438d871f163e056423081990e521b0c13d85bd08a21cec154821f07d21c34778905f1cd909ee504816b167a09ec2c2c97701a61a0c2b6d00d0ad909ee59e8b4b14122c7c0ac8349016e444c1bc82a907d201c4333818f0eca1e3c5a187b7018642b413d81c920120e8c53b91951aa11486230897108c22f6c3948aad0e6a409c3a785bd0c6e19b42ef874307be48c40e140d1964e034429091bb169d1486068852123761f3405b8a0716762f6c59890e10f361dfc3dc8d75161e08ec06985848a4346ec5a78757169903462b380b701a2148438bca0d0eae282a290c45b088a109c5ed91ef034a05ac4b985170e2e1c4c55687350b1a16f44008757167e14b42908b4516921aac8619002900320045aa47178ade2c843ab8b2281a31f342b380b717b6178c3dc84611aea47ec4b882a90e262c5c4fe8a03140a24bc0688716962f178c2b3816b165e043c7fb8159162e25b458c853b0f752f6e21f845a964f2cb4460875707f62ed405b8b2703362f6a5dac5b717692f6e59681cb0eae0fec2b380b7248d140e2f285028aff00a42bf4bd9802e00740c291fe822b01b424580d70a4a0454827850097af3cbc1358f1e8ce3207469b43ff8ce20ffa59bcf211c360c047a1486b8aca157c2ec900082cb16dc42b87210af21ccc31c908f02ca42423edca7116462cac3ed886b166d024e21c872302da1d041c1809297a711046994bd182ae05642bc8a6a979316c45e1c16d24bd2ed642b87210c7e408a435cce5016e066a266c86b229213325cfcd3122c2114a5c6c36d235d1a560d391750d2a00fc0e14b8b8a6a443a5bdcd310386177c0d48e3d0e9d2dc60b4914c96db182453645b58e8e1ac441885b4812706940494b698bca17ea59ac15702b215e45a54b2b82ae05642bc8b4e8127024c6ad4b11893648ec7674b0d809a1284039883d0cdd2bae34c86fb0d790bee191915a83c300dc096809d05f60ca40f090cb01952b7e019905c95670b0c81c42058292081238ac2c30511078619281e08cdb0a1455946338c66128413883fd0f4e1eac84288210e2a1834336420b8dfe082a558c64d13912a465488e7705ae3a62548c2cf059a39fa52cc66d107a)) (q (ReplayFast.packedGroup 6 0x189430f86190ed6035c35887b681af1cf428080d709aa17dc3ed86230c4a187c30c86b10f1d035e3ed817901ae035408886b11161035e00b876b00361f6c07785f70c46189430f861918ca3e2c06b877d0d620fea06bc3c9002e1dac00d87db01de035c39e86b10bee188c312861f0c321df449484390882380a1e4c0170ed6006c3ed80ef18ca3e2c0088625003a228c2538dff07920e546fe44a7802e1dac00d80ef18c605e42f588b30e46129c2a788a7091616bc2c3881b102620ac8d485c10ae1129e45981790c46187c45886db094d035e0bc87db002e1dac00d80ef0e7a035c63291ec81af035406b47db831a1cf2280c5010e7a1dac0bc846b0ac2006c00b910323da03bc44284d5197d140639e846b0ac2440c28047918d1641b2280c0170ed6006c07781790e7a00443c8808b0fb61404453806d187647b23edc76b0022005c045873d02f214a42fb84d5114e01b435888b302f2188c30f86db0ab222c43608d728f231cf42fb86230c4a187c30c854f0f2213543c747918e7a153c00b876b003603bc0bc85010ef717dc3c8454f8a9e2c92333c0cf0bee188c312861f0c32199a3b5c38f0e7b033c31286190bee188c30f86b10ccf1df447f45bb8cce414a280ccbf23d9044631186250c3e1864088447b82d625d223ccf5d1e920b4476c40d781ae227a22fc16722c1038e30480e2875303e40bc86230036187c00b80470892035c36386e301e2093c3ee40cf803a0fcc312839702f217fc03d845f0b76004406788e30ade159c0b3807b0bfe224c0ac85ad08be03e40bc801b002e458407788af034a10cc06a85751bea0e6c6fb40cf82f217fc03d845f0b7605e422f807b08ce004400e885702ce0ea444885a90bc6033c8b08884875316c422f807b003a0044233885702ce05e429487410752458445681a5086649840b580d508f23f14280882b08f50ea62d885290bc6033c39e92a50752269239ed16111410ea629492a50e2600741f98625072e494c89083a88b770fcc23380110c4a007444d89270a520e5c47385bb10ae4a940b3871307521d3c890925288bf117c3e9888289f320ac2f6445f8fde117c3e9886f008e21cc27c836d230113e63e985ff0fb5117e3b585ff02f2188c312861f0c32117c39e87f509f21fec48886b10ef51fee2f3856e89f31c8c0b58433034a1d042f5856f0aba16b487087970f321e7c405880910ce13e43aa473d8bfe1fd4477445f8e7a1dac3f785ff0fea21fc46b836b08bd1fd60b58433034a072c2ff81790c46189430f86190b62419c805882b0bda1df423d473d8ed605ac21981a50bfe188c312861f0c3207ec43f877d0e791dae3f7807b10da221c1b58909110a1dac3fa888a8ed710b403d85ff112606940b984670ed6215c4b988908feb11148af40e583e603923f7c7ef0c3e188c17586e3003605e403d80170fea03dc0fd86c70fea188c1f9801b05d60b047508e07053a03648bb889d06e63a9a3fac1f3034e119c00e885720011fbe3fa87ef10dd1fd62ff887f00f621b421881a50eae05ac39e47ef8c1201ec436843102f221dc3918a3710c21f5c2b688748fbb388c71483c71c291f6e31186250c3e18643dbc77d11011e4631186250c3e18643c7c77d11611e2e3be88e48b1f01fc3c5858f07551e2e03f83b307551dfe00d801703e205d411f80f103c916062338857115914063cf88670f36204c36084330b0214023bdc77d12491dae0bc8527120a2262305c46710ae248223dc46710ae11ec489860b121d11ee233885708d611ec39e86b1018624843fd84f08e7b119c42b88810476182e482897288f705e400d801701f214a406a847b001203bc0a58e05120e153c49045ed8a362da22a8c551164916ee2338857124515be2338857123d06363a385f5036641620bcce61122e237c0c688ed123a1dec45585bb02f2409c44787130c1623e40d284330ade17b2305d1310b771dec305876b031a23b439485bb12321e2c47c843f14ce0f8439e877e8f170634476878b0b162ab43898e61122e1ca42dd89190ef622ac305891d11be0694219856f03ee223a3c5ce61122e063447687290b7624642d4877b11561dac48e88df08ce189400e8f8b111e05648f688f9072e069421991431f0a15ba2ddc5f10b7647fa3bfc87d1156002489382e50de91cf630f801706d61cf23bdc18d0c1223b2305cff312322474305875712351dae730807b253500be146802e831b06342f6c5ff1231063648e8e6111be063403d888e831b245c2d485f702b205b41f2818d0f1a20bc2f68757120a246a39ec3790495078e0f981e28d9f189430c86230d9b187c3be460b88ce004400e861910ae020c8fd816711be088c5bd45ed922e052c48c45a38b4617ea26ed18d0629136e366860b0d9d132e1838b74895b389c706826d1a2d0ff6190908087a30edc1fe41c18e16074c810817d003a3f520c7c45908c204840ec83312485011e0f6804681c31d5c5b7404781c2157c2fa85b70e4215e442b8467008e1d3c31f85df20ca1c9c39984ad0cf240a449d910a81c317fc0e0844901c22e4c5c785a9089207045cb844707f61c8c46c844316e6109c0d39161038a055c3ee8b65142e05b446240e18892063c5c884490bfe2e54070898b0a7e2d9c2f185a90892111c5b785fb105e1e3403d91611432055c0b6896e831f) (ReplayFast.packedGroup 6 0x1b14584837d0e021bfc4b58cd50bfa1314292852915d9009e018800119720944141828518823364013862f0c96211c3d588210fe500b63a9802d19a1079e0008cb90bb2175c2ea85930b2e0c8c190831f19b614546348cd103ce105c1b582a7070e08ac54b43878ea6484a153c5d90bae000465c831f082e334466685630aca0fd41cb8cc88457000465c832319b60c7c3a98cd080e7126c25084a319a613ac66a404d804e00c4133820d0f521dc40008cb90cd6013466d81b318d10136026810100e5089e0df8c7c832b00f42af90fe80030004018c3af199900b622a8c88800332240168031078e33242b183c30aca0e6466683f30f4e1fa40008cc505a21072000c455000100c6644819518aa00b43d387df0f420ac4000825507d606fc63e81891882163c634805104560bd40184195844e02bc2ec855f0aca071c0e28039032a059a03ec0390ac2157c2b2816715922c540ca807d2491089e0008255044e32240578207199a0b5c22a82e923bd00c622a8cc4805b00b412a855f070d000612a82270abe16542cb83e1054e00043d787a300620e1e31a8cd3209a315467a82d7199900c600087af0f4616542cb822707c20a9c016c845000f00c40168c7d18aa06fc64440018b2a165c11383e1054e33441e582550abe001c3c987a1000242e41188cd90c06211401a802719a612e4620400184aa157c000804f108a211c620863519b212e466942a7873a467c6644007999a33441e585950b2e089c1f082550bb2175c2b18565075e105c1cc8cc907ea0a9c1c380071399163e01b85610aca027493445879902062462345818b12488a2b7c64f238e159e3da86ca8aa3184c30a86dc8a9f14ec29f8c108a97157c2f04501802e006c07644ff8b56353227cc4f90a6e14cc4db44f9936214fc60743ab89fe080c4138e4d076e39ca03fc4f9075601fa27dc015003203b227cc9650b1d102e17281c6840713fc41383af0766394204cc697060602648e0904b04051026205840883a30a0c0e844e19bb2374226fc0cf09be13e42a6846b08d2006c00b84e101da1be428a44e189c2235c27c851708ce215c46a84df019e151c468854311a611bc4a7880c89f313ec27c84df08ce1ac44698857164a2354468846f03f63afa27dc4df09c2235c35888d30a5a2c9446844f990e613e426f84e111ae119c3588857164a234c46a88d10a6a2a9a27cc1ed06b1138626f854b019d137e2ff86cf11b107ae5e582091609036e18480da81bb07ac06e416180520582266c09d0c1d01e62f38078898717945c543778aca0dda253c01b0ebd0f4613683d08917046492244818c622b7a1acc46b06b111c669180ce85c30b84479445f815a495222bc0ad09c1113e2f284de878324d492d43a9a47a12021bbc597239d0d6694480ce864f195c14384cd19790bee39386571ad907be12083e083c71d241ac4075831201d20e8c05705f5010e021904d09de45ec88541b386763c320c6c18d03663f7413a82731a7506ce0c68d351e3e09dc797418d831a06cc12e825f1ab906ce0c68d4704ca3dc20c6c25b04c609846a7417f831a05fc2e5825b04c63b9a0c6c18d17ae099c1378f24831b3b1476182751d9905fe12982590e2d05e628d89c6829724dc49e8a4f0a6e28f2088c21f043a185484a40ef866a41ea06cc1812481035e2df81f121e9033e2ff80d701b222bc2b78567019e23f40bc801b002e47b4471807b11264a6c0ac915d01de21fc06a8c6081b307bc06780d70bea47b447e40d782f2188c30f80d702960364088817f031a07440d986e303c607ac3d841e38366187c00b824f03d6179428d8551121616bc0d988db0c46006c2f485fb1056203c8a880cd06120c3c1e08e8706ee0af20e8c5f70c46189430f861917d10636067890082ff05e406b814b01b2044406781d10bee17ac23386230c4a187c30c877d11fe15441be81f310ae23d447d85af031a1b1c3a888cf16e205fa0e8c14b03c603620d9c44f1671044648a80cf11ee06cc0bc86230c3e469c37188d30d8e06cc0f98443234e1ec475e88d3086e23aa06cc0d70bee188c312861f0c32074406c877d122503660a581d102f21dec067811111fe24a428d80d911b2110422b41d18296035c067817903a20c9c45288b30d8e083c44f432782f2033c06b814b0aa2240c2a8832711ea242c06c8bd311a10c9e2f5848b0b5e20c447b89010bda036441588cf20160c9c446816b1a66109c222906711d2171c391881a83a3154441888f711ea06362d784fb101e13e20a5c0d7031a0ea400b801b01de07442fb80cf02f2119c234845f0aa616f434484c300ce117c0a584711149052e2338857029611c6008801b0c3247b43598225221a1c0462980d0829714a447b88fb029620d43c0911b01621acc461445f88ce215c2948b2508be035471c8c7523da23dc47d846f11e9117e23388a9114a1604453846f1a0647b21d4c17903a217dc31186250c3e18641d480d50f1d0ea62fb8557002e006c077817903a214a406786230c4a187c30c8c750efa47b447f418d81ae063423388570022007422f80cf1202199c2fa81d10c4a00747c5839911d217d47c583a90efd0f262de84c283a321ec08883c91101036606c86c7087611c40e843c982f2033c43c851b08ce215c11d80110036205c389910d250a33aa06bc5f70c46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3a23cc4790ebe0b2c3a8475f8ebe3c120a1c1fb02851e4e09584608f1f35241658d3c83ff18ac0ff42fd9ec20bf470b477f9b02342c0c48dca8a431484313402980522c323bdcf751ba20b3c7a34771a13e0d823b7cd3f1ec21dae0168f168ecb34346f5802d1b611d7e23c82c71dc91d467ae82c51eed1d2639e874905960b4474947499cf20b1c73b473d9cfe3a641628ea48e7311a4235850d019d01e65248a3d148601e451a471d97aa2a3c549842d15451c5e05082be809b28cc02684bc8e2302ac0e247099bc6373c1688da08bcf028444b44ff8bce13fa368c6d11dea3d541628f6c8da31b447a082d11da51b4616582c71dbd1b3e3a1871d0e9d199e36b80cf0da117ae333921b14f210c455144a58bd61292365ca8d0d9637b41648f628d970b541638dc68d7f19dc832466b8d7e19ac72e46bf9ed219ae33583b1073e3daa335ce5f0736396a17ac2f51e2d0aee15c82bb0026006430d862104960e5c1ec4667a4362a4a31cc5810f59126601d91db09321cd2318c2bb0572185482046178e52409c1f0460f8dda1d52301c6990dee430a2fec43316cd17a63a081a5086641fc87045cb8eae2ea2150c2a1227e05fa2e3c52915a1170633986048b5f0a0481a45ab869204340808d7889d713ac31c8e8a89d713ac75882551d0513ae12c82631cf90f0e0368a5a877f25a44b5875712cd0e9e3ab896a83cb17fc22d81e5087e0dd41b783bd07420e9c2759159077d0ef656b8ad90eae2b521d3c3a10362086430b9237077907961ba836f03ca0f0a189c3c7062507961d081e5077a417c5bd41e583ca0e861d383a11d5616ac1d783b31cf6191475643a1873a0e841cd839f1d7639fc3228e42874f3abc7548765074a0e9c72086451d6516ae7548eab076238fa2c2c75707f513ae1df921d16f50f0e27583c28ac3187484e44eb95ae1d5c56c43bd94a613ac1de83b31cf913ae75983af1d090ede1db89690a6625821dbc53f0a6a2bda0f2c1e5077e4084007921c83cb01149188617044506067cc8f0103020edc1da8fab20be39c20c0cf991e020e747c440d9a2c606040f280d90b0a4202240ca15238911d6562842995861d5c563441d883a10c42148ae0883b2b6c21b8ae687e3482c4fc43eb834e0b940e243c39fe62b521ccc9f308de27d20f3c1e715a906de15e8457057606dc2f043958d0a1cd21c3c2cd059e32aa19dc61323b10be6132830305110ac62f986de854f1c6c388428980460be20eec6050e6d016e02d81dc84cf16f425f422da31208b453d4231875648c403f422d885610bc5ab40b7816e34da115c2711cfd089e11e83e0840f003c04641d5885e07520ffc0510c9a0bd44e441e795ba0e0c57140b7816e3cda0cec30106123ce20cac2e91b3203420b0cd4904ca3de205bc2711d8d02d62b28984812b3704067407585ee01d203ec5630ac21a7c818407584b60f1c327822c80e7048491340018bb2175c2b185650002105c20c843f072900062b18565072e01cc03e8c550002327c2ca859707be01d4620803b04fe212a039c07318aa01f60009121193d01ce2b18565072e33246668001193e01d4620803b109609fc65c8ccb078e0e6c0008c9f00e602bc01d884b04a2331466682d50bb201f40e3407580ce02bc0008c9f0bb2071c2eb85d50ac2157c2b28589008a1c240b340738002327c1718001193e025482b80731882000464f809520d631f4012825104fa0a2c65c8ccb19b2013c32680b519a6128403a876f056208c41e183c720a2332205ac0012072327a04ac001193e16542c48cdf012a02d41458738816b000493b8c9e812b332c0398c4118fa00940008c9f0abe165c2c48189033a0254128827d051632e466c804f0c9a18ac23a8cd32076126c52c409580e631040c48001193e17542af8593203a334c2b489f504c209e465c8cd918ce41bc19186ff19b614545268a4b0d822902039c001193e0a2400082e3193d00060008cca809b00f485240318c6e1bf4348402d85ee49c2013c6510129001e25081608003081c0008cb9006233340138cc505a2099c0168657000e1e9c3d187df0f8e01341ad82eb00e631a417e8cdb012b158c2b08637225101ce32b855f161642041e1828707d631040c3818918fa32240df82e9016d01366448cc500e631a402e804d05d60cec1ae86ed19b501ce07c80fd0202041462a8c4119aa00dc02b828723a9013632b824b049e0a1c1e18c4107d6041c0c4822718a9001e0138cc504ce33341688031000e0832016c0071912000465c802d1882015c0138cc504ce00c466682d119b218bc0ff87a90eee15842af8565009a00f40ca84b5214a413400f8cd509b2315404a810b016901360168c41004e331466682d119b2081c669804d05d20342026c0011972015c0138cc504ce00c466682d10c5e07fc3d387df006e04ac0df8c7d009a126c045818707e101360138cc504ce00c466682d10c5e07fc3d487fd000232e42b1856124e6120466d8cdf0cba44aa016ccd9004e33141338ccd05a2081c2af806705360aa4026807305d1009e01880011972158c2b0802719b619740e88c410d32189c31b863d0c7e336466f863319a5009e35f8001197217542c985950b12009c28a906f0e75009e016802703ce000465c85950b1208ac10a86570e7508ae0f385930b1231041368aff158e) (ReplayFast.packedGroup 6 0x18bc3349171042102de13280b68aa71f3455285150aa5232e1238249002647a2132c8cb04b2099469548d18902060455b48cf90a21cea466cd3f1ad20c2468a48cb9e0e359c12b8f36906f20dc74648c39196230c79c82ff1ec1232e7ac8fa906063cc2462cf371d8e09bc79548c3861a0c1c78b43c98a2a0f242a948c19e6a34dc0818e10833b067479c8f17061238420cec8c1033a0c0c71948c19ec20c3c70b48b796fa260c2948b8091673ed41878e2e915b0bac1978f21231e22b2457c0291a91151e77e8547019e2142456c051156122ae12b8d48906320c46e648a98206386a0cbc19703261692446c10d1119182e30588e511322044458426b84d6094c12f8f0684d73b1c1358f36827b07ec09e48a7a0523fba452cfbf0f690bc61788e1705da384217acc8f08b10bc617882f4821b04340838de690ff21fc6b281051a291226149865d0911221e4438e0091473b1c7048f0703fe3c2a424c8490535227e01d91ea913b12847ba489b90860f7a364c64f0d91225602381d905e5224e53b8088912337ac17b8db0865b029c196488f83f62942198c0a70662016a446cd0d021602a2080c1011a1a03f468a458d8b1a1452080c101020e35da445c60510a21cec2c6866284ef09dc12e8f3686bb163439940059a7e35a469b82ed06ba1f243e2907320660012443c1011a3d09d613a8d6704e63e7213ac27704ea355a442c1891bed0bf652a895915862afc6768ac085e70bf417982f11c6509a61348d2b04ee3c1a134c26b04d2359a0a6c14d04d2094c69b415d82ba0222441c9890a6a2e4a064c0c901a10ab623482ac865b0cb492e487f821a040471745678c9e159c8e047b583761782381c18902b5111e223845885b30c443a381b683c7195c14286370d3e404c18b91c918b618140f142a385b20a8a259c4b32085190e37e86428b9b1c0c25d887e816702cc2a7c5350a9d05e60bc89c2880700b43da84028a6719042e640b3816614cc904487f8272156a059c9c30a7226c204bc097016508fe0f6823e90fb0b0c065487980d621e2297d135182614bc60f46c58a5e2702361c6a521111b0636286c30d811b1661886c517290f0e1e189dd00de275243dc98100e225623d5c0d307150f0e03583c28aef16dc3d5857690f301b45764877927a01bc51a4873888a116a437c69f039a1da4160415382a61782436c9df13c611bc4ee485585a639fa429cddd1dea0b347aa4849806e4392360c6c117110bbe61f82ee908f1b0452141ef8e5a07ba422cf091bd60b347b040e586a60d3c58240d9888e07cc07280d890830fa41f28adc907b3db41698ef4844f1cb411348379d720c0c74c412182420d12419cd491eee127c7ba48319a9203ec70d46c9845e1ed4364482780da01bc4fd47bd8bca1ef2201c64f080508161cf8204854f1c9415344a78026129a410c5f32519206e26c8b108d2b07b434a44ab835a12aa0c7c0a7031d15d62d685748a0b17cc282470d8c6e1c32402c747100908161308204902b019c4e5456f89ee0c3c2b7457782ae15da409c46908d60ab2407c53b21dd202e067854d0e7120262db8732900f1cdc39a87270d2120062089155082d1ffe29688528ffb143c06747fb8ce61c12344c0fb1bb901de337883d00ed131634485bd10a90f8e34485bd211e1314382871b0cb60f8a3fac6c71c3d1fce29e8bb08fe3265454047ef8dbe03cc3638e368fd31a440bf47dd9c361fc47a1447388e62e723b6cbf1180a2fc45f98bf10a462fea371c2531e0916ee2dd80710eda201a247c48f0dc51f6e3ee87db18561b0c5c347dda29e30da3edc6c70d822e3a3e3d20d0aad1ede2ed874e8f632f0c432827a8f2f1aec06846878ca21cea341c365162514860d883de855b145406741e980ba02920bac8410e69035e2908a9b03da148454d82ad147607a40ba890f22c2289c34a920102ba015406b42ad8a422a6c3048bdd22c2055c1568bb6885b0b941bf42ad82da309c1568bf9085a1c8c2ff8c230b622312290c07b055a2fe46138433034a1d042ff8c23147616c4870816b0f2e1e643f0878d0fae14840fd823b0d0e2f74341806b00da2bcc2288c0c8d0f0ab45fc8c270e4615b45db45218bfe308c1568bf9034a309c2198a3b21c21e643c687970fc205ac2d887410a42309490a91fb04762bcc03586838d0e2eda290c5ff18461d5c61342ad921e1a0c61385ff18461ec4290823b0bfe308c5db82ad184e47ec5c68af316fe10ec06987b7010628ea3dbc5b102d60fa40358fdb250d1a0e54d84438886058a290c5ff1846309c90a87b0855b2edc0d682ad03ee10fc51d852107d22bcc3a38417102e116446392348a4317fc61181ed1536309c290843b16fe083c3d84521855a10fc6798cf1035a1d1c20b881708b21c7c16d91a51fb212aa156c1ed15360ab45bf8bdd184e17fc611890f02e607dc0fd8a3b04762edc40b868307ca1c6c38f87570f3230943c686a70a4220542de8c0c855b11040d68fe10e8e06b40fd8817082a1c6c0b841b5855a110420887470e9e06d47f047b18eae30921ccc39913e11eb622f84088f5745fc42440d98f6203622ddc5b300e216ea174c45f0bc10aa66cc82e905511ea601d884a8f4f096479547a1819e17cc82c475f8ebe1e8416882d31bd91e868cc8f7c8ebf3c2c77482d51b551d4656a8acd0a5a)) (q (ReplayFast.packedGroup 6 0x3eda1dbc0071f650d761ae866286a700041c38c5c86871f1c09585db21650d061b3803084a700c41288eb91d1a3a641298eb483c31c6c557412b8d7a1a743e340e58e021ce437f80310d4e1abc44590e280b70a5c55292190f2900c6018812b032a016c07281e1106e11d20f0c05b025606541a1811b08c1039690a805b8256065401881e1068211d413088c3120a027402d860f077e0d34072835301a222f435d86ad0d720edc428881d0aae1b0c2ad460f99820bdc67e434183c204ac0ca80af00620d0c1a080cd088a110422483bf0c2a1aec35c83bf084e194c0b98b0715ba2bd452e8ae30e4614dc8768741034a1e7c4ab88670c1d05ce1db8757117e2b845738a61080205cc0d289731605194e58288bd07f62b9452f83b7080205cc0d28973160118560ca80d1194a0fb430a809f0c530f442c34615832a13b423c8615160a0d5c3758f7a8c2b14fc29d91bd21962bba2c3c6bd085306ec83443ed9956338c162800083c31acc09581e103290f4631e88c883c31ac435386af0dea1704092412b806204ac1be836b04ca11d2095c03102560f440f083ed06fe07943a8845508510786172837f03c20d1c1d38455075a13b475a43d1806204ac1e883ed06fe1d4443d8429918610a21f6c36501a22114018812b074e12ec22a8347019a12343a98b09160e0fb4373856f9e0e37a41668f5e87db25ac22a83ed001245d4530448d9e023d641668de287db18dc06883490416188c20083ed0eae25ac57c8b0307df02c445543ed92d22c2457b87530162378a1e8c3ed0e6a0fb4095863d0e420f4482684ed0ec10fb6018812b05ca0dfc31b83d11e8a13b435e85570ab601ec34e869b091a3f9426980cb064a00fc22d87b519fa33dc2c3875313f50f4609582e506fe1ce4018812b05d615bc22a83a71aca3e9c7cd8f351e0a3ed48e0875307961ebc3d98b070f461f7c20083d107de0fb49528b02874f0e9c58289670a5614dc29e8afb15ea4a3c57643a78c2a14fc1d34615876e25a48de853b251e2bba2b7c45b1d1a3a6475a8eb9064a094e34b86eb0ade3802095c7010e721bfc092c7350c7a1a9c4454031806206540a6812b006206540a6826b120e19d4230845911ea094c44a86ed091609844c4835501a21aec32188830dc500c6092803089b704b425dca911b21049612b81350c2900c6018864c807300e444940318cea095c30a84551186243c37488f50ea600c431486eb09b630e2018c6370962173425d81250fba00c4329819689b71d4c26d46e9998232ac12a8cee89b7274c3ac8869103e136c27985290dd218a2487cf991e620954780490d8c0a2432485c07b01210eb617291f700f64232095c12b075a39fa483c037068623f663792268ceb1ac435386b3242a1abc47e8195188a053413586f523ee00dc7f4808d221a19d434080a320ca2ad2129cf2104a63b8241bc261023620da482cf211e860c0c7bd49038c6e1a9c2e048ab8bca16a42d145c18ce6170485d46e39eee1b8c79a426b84d63c848c78f78829b22ac0a68f209203181485d45cd8c6e12c42e648f59e723c2412a8f9e8b9b173425d84e311e922a64548d1e91fb1bfc32647dd8976422a13ac11b04e90bce17987dc91f7195c32f82fb1dfa212213ac05d03b248ca138c2751ef23db413c8d4884d309a47708d4904e23de2443c1d9065900a66a48e1b1eea00a47bc487f9eea12847bc449d90fe221c6a4430d861a347a178c2f10939018632b91d100c6018247cc2790d131a24712422b8456347a454ce0102063ad2448cff105f6093a115c22b1d6d20c64c489c70d8e274a080c101106100b6448905b1a1a00b46f5488791523dda41cc8871d4915fe25088390afd1b264c3875713150c366c880fb1c010bc61788de701f638ba178c109020635da130c2f1166d097e01d921c84bb0c34364416182c2097c12e8d6684b7098412e825b1aad09866a482611ed9094e12a82531ed922ae0a688ab1dc123de3be88bc91eb14542ac48f38b9e44fa30ace7f1d1a0954757421d843e087430a91168f3b16dc2de903a891f0bfc23a443d8b7a28cc3ce848e80c3018421e41f583ea4512477c2fb11db1cec2de809091d701b40c48b7719d62de22c3c58719dd23a657e896901aa297a46fc71f08e2222a46dc4710d09236664e86091351220e4418b828c5318a47cd43cd9a7e34dc6b083cd1aa51d461b781e50ea22b12462c55b0cf21d8243dc45510f522ce22a864d03c921ee12b81e4903b3cd47ae83031f6919c66b690d5052d13e629e84f884af095c3388f2a84af21ec12b881d1de921ee69582551aad200e26791b08ea311544614305954a200a180c30506011936462864d1f3a0954783449f92c22ba403689f2893b359468680ff1a2910764598f3487170e2c43d893087af3edc1eb8e3086170c147d783018946358a17fc2ff06010c1624e849f1acd0bfe1828e1105fe385a182c30b060a3c5a1dac1c11dda0e7c72641c1873a0ed4731418183820f6420e8fa703021d42180ce2b1e620c047ac464d8c9a231246bd1f7013a48cc065803f22c11afe31b86be91ab23547838d2b04f23bd246ac8d504da09bc6b348d59f3a09c46ab48d39f6e3d7c1848e308c9b098c12c8ef48c270924123861300160882317cdeb1b620c0c6dd42659186115441b415d80aa00e40ae42118c9a) (ReplayFast.packedGroup 6 0xc416e863705160b84110800d008a0156893903c806300c431b80050d3e023c02a818f102619ec4804055815a1aec04783cf00a9041e09b846081cb07ec0a04055806218dc02a80050d3e023c32182130e7221440c7846101ca16f433c81dc81cb1a44048865503e2144c4d986e311d238ba056c0050062023c09d86370d3e0344629814501ca063c22c8813112e02b4055867b21a1039602a8637000a1a7c35e808f006204ec068814518a6039408381210026003405680ab0bc243443a691b30cf2201a083c63700aa001434f86bd011e00c409d810681cb187c06790cb0d21023e01880050d3e0b6c5a3820b1026023c072836b02720c4422b881709e21c8425c40e5800a00c402a8b471026023c31b869f05b6082c14785cd06fe0c640f086270cf202442df840108b612e40c984f10baa23ca047c69f0c6e0a3c38c902b025a1d1c40b81ad082a1c2c313867912150156359805480e7042c07e8e2e80ab1bfc018800500aa1a341e7869f0dfe116444b800d0026099202ac0730dfa001437f80e500621ce402a808e82431a7c44b903f0242117202ac1fb00a901ce04786ff006200140398107a2ea31bc34f87790122225c81f90cb236e0d12039c719192e40ac01b8b8d068a07dc039408f81a21bfc0188005242a041c6298145242a1bf439c86ff0d3e04340fb8779011e225c81f912702ba0d12086c1c522fa104a02ac141215a0154858408f8d661a7c15f8997002600343a18681011d041e0508d3880630434148812b021a0534002813b020e0f3c01841459956338c1698c5c806304ec31b869f077e040401886bb0ab6155c3528679095e17cc03e80990b4a0cc422c403180621162083c09b020e0efa09dd02b08b104ae002869f0dfa1ce431b85c0821b18dc002869f0dfe0b6c5a3820b1026078431386850cf2195408684e30a2a15641b5813b0622095c22d8475025610246608c71061e33f2095d1a319fd0436002869f05b604341b582a30622115c81f8ce509e20034242410d968e49f416d837f04ae0c641d383bf19f23ed47178fa705e21d4c38c84e715fe440c8fa410783f6051204dc09b020e3ddc0868d64820f04240858d4881cb1c6464b902b171a046c1a2409b9b9a043468640318d3e40ac44b80a7020100be6b68efd011500b601682ec800b00c40028533007619047a7802f109640b435d86ad08b21cd455287130e9a1c6c44587a10c3e11ac06782ad03b61df48d0892508a2021c024c60b07f500be018802f000b0d840188641000a026c8908735154a0a648fc871b06f20d9c005800d0022012402d87e50d561a742ad850d136603c47d98fb505e21b9c418409b800a00c414583cf000a1a3c018828b06c2026c17386bb2086156c42b82ab0426273c11d89b9138602cc89d409b800a19ec3478031051609441b0864101a20784890819d04a6156c2ac812b0d56026c27980e51626041c17b42538c821ce4155821308023f2c4dc82730c8e20ca002c3610062420c129901f20ea0b0c17186bb02c20d0407c8005005a0be46e643418ec20aac1df42538062420c320888f068200c41b082530d761ab4841864104b60efc15584b30d4a231404c87371096004430240998e4a23dc4284005800a05847908f431ef6352404c8dcc86c300c413bc4f500a105860b082771e410d0601882e30fc50bb67bd86e71ef100b637686f11f6d001613b8005005909de0b0827684e709cc3768f61059237aa083c10707f636c46ee8341078e13cc6ed80cf0ab24144557867c84031904100427784ee34da100d083111d00161b180050f9241cc1b08f391ec23edc176820085f33c847a18f7b1a923de443f82f887db360c6f285691bd90d861af876a84e706741b087c920e61d94164876e84b7096c69b8f2b04e63c82083c2c9020e34fa1a0cdeb1b6236ec686869708050bde7908f431ef6352434b8566855722346a48dcd02123dda129d01f00610676482862f05920672016cdcd005a36c2028c6b3203d00d60f681c8806300c40288195006a1e4c148419d9e2e0bdc7b0403580a206540188251033a0aac148829308b20d04023848b01364674321803504a6220a1a0c905118609841488461112a122a155c051032a00c41488293006e330c347826598de022a109c21304a71bac3798f7a84273ddc3768fb4833b01440ca80310d621acc357819d01a247dc37a800d194a0fb4864874d0d7e419480d82950e4e423c045419d80a20654018910d006e1a2c14a405180620de4028414788aa12ea028c34100620144132809a82570f440f086ab0d9a016a072c88100b5026e1e884df03c21aac02dc3950d0a222a028c03101ca0d0402d836f01a2211402883d1019a0d2435e8623080204ac132809a82571b9c3758da50ab61a3c2b7409b910626245c18b9307de2e3a028c0d1108a06741e8809b00a200c204dc0d102563694375888280b700c41a0836f0136235c02d84ed0cf60dbc46b873903c23f2a04dc03101ca0dbc1e8809b09da04aa04dc03101ca0d04129805183c21aac46d88df0e6900d60ce84b71e6a3c147ae8fb51c5e3eb47cd864f0d2e471c028809b08c600d431a87af042641243088763073a0aac38381471f1a0fcc1cb425380620f440ce836f0682039435e869d241a094c30a88b70a3a220a30accfb19f2161a307c6ef0dd6))) (q (q (ReplayFast.packedGroup 6 0x3ec4758e111c560f2c50840c180e6001405682b10d321b7432c8603000e1cec2c4836f08e215841ca874d036e0de40d7800700e60014056869906de1b742388561072a1964301874d0e7616441588589036e013419d86df0cb6133c28784ed08aa291a026c6990dba0dbc19d86df0cb6133c28784ed01a21584429804d028e089c24688010726366c1e283fb01c22daa056c367000d026681c84f121cd017e7c7899680b31d342c0404d828e0bfa003c04d0c8203fc0028073000e016402680ad210619040b0821f109641d435d804522d20d02026c059000e01cc00280ad04d6017c0ca8cc7066a03bc16186bb0dbe141c672850b020a02642de804c81332bdc5808aef247611bc0ae405f80be00dc08c88fc80bf030408f811b020a3adc04c805f15de010c1808eb481830efc65d8105160a026402f8aef008614ec7d98d6509423eb204cc6990b7a107c519865b013102b65fa860280b301641008059000e02b4060810701c9030602c80070f2502b603980ad00b203e40038005018218fc35c863d0aa203441758127232e042c3788124824f03440a181310339030602c8007027a049c0608058824f01cc02c8007000a439c5a084ed02790496092889d1a91041608286f30dde3de2082cf770de23eca05bcc0b0a5d02b602c8073000a1a6431b86510f4a1b6c2a4810480b3001c03980ad210601641df87a902010166056864100b2001c09c40ad80b2001c03980050d3209ac1df809b016e049c35c86bb0aae1a942ad84b510ae05cc0ca80ad01321b6432c86e11ada00e4893409981321ccc38d88f70c0905ce0398059000e09ac05b8005077e026c09386bb0aae1ae434c82df04c211d4589833f0db206d421384490e6a194c38d877c824f1a64093819502e6154405682bc82e70ccc22c4127806e13b48fb807b011102de039800700b20efc04d8005006202dc16f826108ea001c03983bf0062001402c809b016e0b7c35d86b916260cfc0da842708920efc39a865302e6074c57a81e70a6e3e3205bc90b083e439c27781928137040441c849d09da1d8482681bf0af101660038073000a1a6432887a50db63f8c02c825b000a1a64003865100e61b6c3d28fe30c6e016430190e70d0616f41df810105be0cfc21384490882194c0b988bb0132077202cc6370c860412003c007168e0164093811d109a0dcc25d80d080b300140398699000e0ca436e86590dbe142424985070aa2063c1bf884d1ada22cc02c80b7087a079435d87350e761d342c081d7035a060446840598122489c2de803d0979001e03980050d32001c1b9836b0dbe1b7424985450675001e039818f109a193400382db11660d942474007800a063c34c8073109a19341df805901a20dfc175831d074e369400383d115d6242c2de928f03e21cea003c3d115d6136427481db013607d407d8e11000e38b20facd3f059a34aa0edcdb11bd234340038de480b301cc0c780050d32213432683bf05ca0dfc1d381db121601641d6928f1ada07c639386da83b70014172837f05d6076c1e88aea83b7136427784ed1f5a35941db88c0835f0bfc364898880b31de41728037019613bc2768058831f01cc00286990c6e180c32887a50db64a3c1b28aea820b04ac480409b9ace03ec71840738d66026a018c10500e600c209cc26b02c203fe01d82228137026c24c80fe8217465c6cc826b02161d7c09c862b115a386a07fc0050df603440c7814518a6366435786f9198e04ac34c80ff011d067622e902b0e79064e6378059812242342de80590979063e04d8037000a1bdc37d86990d5e48548868293015905ee7af82c91bd104960b08f211b9a3de41448d48813709dc00286f70df60a540b080d10df21a6435786b1242a04948cb809b10e225840af885104760f8c91d895f060244ea092d2150d62001437b86fb052a058406886f90dea049446b8c9704c211e45618abd0a6a25620aecde51e663c0c1088fae829b1904480410b84d6042c8cb414182f606ba09dc2c51eb504ae234846b0ff904160828d76824b1abc34c80ff8daa2402018ce1b01fe3dda002c005006241e416e869f024a029c44b903f207a42643a3881720a240da092c125000901561c185e8806304ac018829300a9023e34f82d880ab00c4095826b006204ac0168055000a1a7c45e808e82730b4c451405b8e321a7c02d4137835a23c2082cdcd020a379a085c10b0ebd04ae0028b47024b204c018869f011f0f44047405b8d7a18f440b4055800a016c16e8641224215f47de800d00a9016e358805a8243004c58d410b9b9a36c40ff8d76815b006c3bc88511ad9016e018805b0e0a1acc06880050d3e057c056854d08be042c629814523ca043415f80ab03ea071a085c69f0d5e202c42887050a9a1c6464b811f0e8e0d1420382a71552198c2c985990f5902b6018805b000a1acc06880ad014e40f40858c53028a025400280310d6602b4053903d102e1a7c35788510e8e181433181ad09260ba2085c6b30dea0492056c8130249016e35986af000a1a7c380873902be214402d836922020a8c81f92750621023e445873480b71c0439c80050d3e1abc0188851168e1acc90a836d1ada0a8c22b903f0ef2144405b82f112c2259c4ac89630a361072018c0050d3e18dc01882dd011e41e422c88970036078402d408f800a) (ReplayFast.packedGroup 6 0x1aac27784ed10a213046b28fb31ada047c1f840e18686038467c8cfb0c5221ca077c8d5077d038619d91f704990306014836501a20d9c1b6800506460c5c18f802700c2407c085856f091a21143738753161223e44e9409987a221443e54029800a018401380290132015c060908d1fe20bec12640c1800a0184013802901321ea40608813032a1a7c02ac3d100aa214447740c180ae0cbc8eb8ff1211a227c0ca40a381fe3d2c25080ee8133009c01480e1210609a404c80c10e0a13b4057800516260abc28b80610d661a9c0af80d123ee413411f807b079217542e784c90bb6028c26b87b721923fe4389800f030a492c2d38459065603fc07786d1093e218c1cc8189103103860808027013203043828517005a204c01482eb00c21abc35986a700a2057c068885104d208ec4ad91971ada259c070892d02b22032060c029004e049c080908304d20302093c099004e00b40148061015b09c44b4409980520184002865d065e02b404c41078d322402056c005162609340058013109644340ca4099800a19740148099002e2c4c12640998052009c0308099210609a405640c18052009c03080ad81360efa04cc005065e197434c814d032900be88087cb109100a6013800500520f4413f823700c2118422c83390656204c0ca8037005e16542cd842910a100a60028239046a009c17582f508b20a6c1958441020e4484016829b04a2040401480d120720392014c1010e0a00b414d83d104a20b0c35486b5042e151c8858029015a0d6c3e487c5107640cc0608098820f00b41fd8813154a1cd41e880611202026c4cd81d30d561ab426989cf135a0d0c06881790b3d009e01386f71026240a013c02706ca034400283231026049c32b8317063e18dc03081e1203e3f2c1a18107096232f41d6872910e636942468845027a0d4c4298197074e052c3a986eb07d22f3a083c005004e0c8c32b81270c6e1a441b28061102607847e583431fbe407c0688317020e47dc67091bb10e6413413385930b32161a083c2f11b4a2114375804d82f2273a013c127000a195c31b869116260abc6708cbd002e041c1339065009a009a083c005024e01845898ce1002e009c276810723ed009e09d8ce1002e195c31b86910b7a1a6401391c310a21f02093c005050a116419c832b0d16049a07fc0ff1a91049e00282850502065408d8460824b13b42ad411b8d1e204c00282850c6e195c03089010d561a74356855b241a1854109803c80c348540028125079e049c03082e5027204cc096812b0262325c097908302363fc439491bb0e6a1cec46a87130b7a11d4469811f027d046e64b9083055e0924021833b09b208ac23a88d3119a046c09ac11f0afd04c632b863723a21bfc348806304ce1004826412786d60f3a083c6ad0d7204c2070c26901c2041a030d21500c101de32b86910b7a2432030c3cf06d60dcc0938813000a018402cc69f03c60162030c005024a0f3c1b9836b203e049c40983d10802034403b872906a6211409e80610e6a3fc439d856f0e2616f4373813f026a136a09fc8d508ea2bbc58289f915ae2c0446684a3254904f66568c5f199d01de1e7837301a20dac093812501f200141248c5b18ee184c32f833b11aa1cec23a85bd00ed04ee1e888130cae1a442de890d0d5a1a7c2d781948263195c4804127824a001432e81270df61be409f8215065e1ea40ca4127800a197434c8131024d04e632e869902630c8c36e4127800a1a648af865d06721b72092c379079d047e30786e71f69046e08d8fb080b30af422b80ab07a21cd442880590e7501de26c88cd10a621142b786e70afe046c27484e51b4a14442518c150e6a01dc27b85731109046e71683091eb5046634c8772821707d46864107915e386a07fcd3f058a34aa077cf0302763dd2072c02905e605ec05680e18ee20306316866f0cd212843258d68815b37947d8835f1eb502661eb8f5e810f1a6432e85510ac2189a039c1e10c0a0e5202ac6050e69013639f904c807b466c60d8c290a3230ba003c1a90bc10016002803d079d001601e800700e6001434c80550c061b7432c804d05320a4c39d8d6d007616f486a404d800a0154301803d000e0a64149803b00e61a6436e86591dfa013424c857d0d7609842ad8031020a2622026c00500aa180c01e804d000d015601e800700e6001422c833d066602640ca80ad0532116419e82eb008e0ccc0ca80ad0e6a11041e890990d321c6c39084990d7603042ad8557010e3bf436c88510efa23fc45888e511320fec02a89288183116421383d1025600c408288510476273c4d6895307f63bf405981f8815b0f4434c8651051a040448086250e1a220204cc007007a0134003803d013202b42768642815b001434c8651007a116419e812b07a2240204cd121052101368908292807b001c03980050d32013419486030dbe1b7432c803d06e2048c08e833b0fa21cec3ce8296807b00140398699009a0ca436e86590c3e1b7c28485070ac21544301800706de0e5477e833b0e4202b42788099220e00f414b40ada2420a5c01b8670809b001c03980050d3202b415886030dbe1b742b084710cb619641b783951dfa35b439d833b0e261d3439085890b2213642678fc7036e143c28b84ed09d2013429980c1061a11540d682ff044e0e4c0ed83cd0d12)) (q (ReplayFast.packedGroup 6 0x153c052416fa4ca4a1a09dc091125604ec4ea4161830e0944035816e82bb10fc02840a5814a306c2988c28829b061c43c816e828f03147ff4143834a2ec40ea8b62827f0054007808b0ecd01fe03f83910755047e33d929c822b047c4a38437022904f64d38955086a262a09dc9d910da0f0c1a78d4a82731cd40c6825f02fd03962de80e4826b1c9c41f412983ca118208fc4390229036e4cc89a3023e0012065c9ef073227ac4f683831f2903062f285e301ad014e2f7823b133e157406089c11356274449e89a3133206943a0816b0b5a1c8c094856d0faa1f643eb84a508ee1e0c430817700a6036a060c99f0196069409a8575018104d64a08757127d047e4e78987023e259a098cab70f7a2b3a094c74107061c8c094856c820314d408041298faa1f84202411f84520d4408f412784322012091c0c11331048626680ec823f170c761411b88da131208ac97f0876252a085c50108e104265c2843517c1036e06d8754820f30fc17782a10fd1041600a8206820314fc54e40ff8eae2a5a07dc441239503de5448757151503c64da8fe709fd03be30f86230dba1ce2072c727215503862e58baa81b316145d040cba3e226ba060c99b016f1d5c4ce40ad8b7a19b2039c53500e500f605b803c814b03e427c40078aca001a04bc3af0381008e011809681471d0c153409d8b6616ea04dc727208d021e3a5911c80fb1b1c08a40778cba1c12039c5e50162168a033c29d069628fc7a082551e29018e1f3807104f621940c84025804a1c0a030c0cb219202742cb8fee80b301b453f405594462a248708ba880630a746a0402f904e2bc2013c0271af6042471d4027820603ec6f94005800a009c017803102460c84141802c806300c4013802f168e0014190906f00b20df4380837b06ea1ac464e80d100aa042c2b78da509461f347f888d515da127c29a895e80b30014017802700b20ff432f8661064206cc64e906f00ba1cec39a874d1ffa236409480d906e603dc801833a80b300c4013802f000a0dbc0688061064204641b78379168e41bc228872907a22a9402c855b11ae1af46d2869d0a1a26ca030c02f06de0014013832100ba41c412786610cbe0cec02cc379064241bc02e873b0e6a16243a68ffd135203c47e390030a0a07a422d4031800a4114017c02f079e0014013803100ba420464e91d10cbe1cd4223873b0e9a3ff407640578bca1ffa02ac6b311ad00c60028027005e0f3c02e845908c2221c13a81d9014a0654280920309f60a0444883d1080244ca017c005004e0cdc22c402d842a197c02b91d1112223b2014c0bb1fd206fc8bc4027800a00a40168283004e0744409805723a20a940308054805b00140148057004e01840168215054a474430f8054805b00140148057004e0184143827f11220164409802d0d661a9c33f8099005e0484031402d800a00a402b8027050e224413f8061005a23ec4248451049d00b6014800500ae009c14388910e6a1c4c390806100b200b4033881307a209fc0ca80310d3e01f44288efc80cf00a40338061139e24fc11d899b0bc6056423081ed021e05ac4a9405980ae0a1c448873504fe1a6432e84890c0a1144008808a80a306b420b4029804e018400280290d5e1ac435986a702be034402c8051192e420c8fb86f5209a4744125824710a2197433080770e02144c39a873b00e61d342c4858b114a22a203bc0a305e609a43e68aba80a3016401486b302be1a9c358806100a21bfc37d8701203e0bc4039c23b10262354552809912c2257c289881b12c5014602c80290d62009c030800500e6474412582470cba1c140288553032a299c0e640738d66002c0098f4f00c740fc0ca40598052009c002868b04a21acc06886a70d5e1b941bd829b22423d3c81c8101001a004481f89010cba0392014c02700c200a4031842d000a0184013802900c60164039908304d2026c082896880e713b47a287610d4a41342af91bb2459018e014802700c20014128912107a2018c39a8aa505361c841b7904d010e216408c851300e61364056860f061601dc0348c1a815b3eb46b281351f6501de307830b137101ce4d986151d69018e1e88061000a195c142868f08c204940958107023500a60148061004e001402c806300e60dfc17182f101dd01ce17881050159018e0028061004e00a402c806306fe1aec35c86ad0ec21a9423388ce80c7001403080270052016408080870d761d8483a8269077d016632b863723a2316c348800b002e018c8dd85bd00ee180c35586ad0686213a014c02700c20014014807306de09f4068808702560bc418280590ade369408586ef0d45021e03e87e508e213a4043834280fb2a942ad85590d56138c3b9851480e70014030802700521cd4390871302020a6c11d8073020a0c144e789b9133640ec18592a500f624fa039c29b0e6a1c84552807d0d561aec27184e9205a1f940088559249a01ca03ec3a90ec100a632b828505021a3c0ca869f00fa00a409580728053156c2ac86bb0be6023a013c00500520c7c0608027000a12a488c4027800a00a41918367018214cc1b280d106da0c5c18f802705d615bc24688450dce1d4c58487530dce1d645e788690412207c76a8697090d030601483670182420c01388d5018200a41b3836506da00141918813004e01841d380e10d6e) (ReplayFast.packedGroup 6 0x49441c583c32406034c6bc402b8e3e042c38d8fc90c361ca43a6802b1886198408c82450e7604842c4858b0a2621bc452819480570ddc1ef83ff0b3a051c43782a8802b0e041cb83d3002a003c0458d550056218c1e1921d226e0ffc098406f8d7617fc005802302461a0c085872901b601ec39a90270e9e2ab408286370d5a1d0c2d385bd0d4a0e5462181170122012c1ef802107fe038409883c28047002c341810b0e5246ec06d807b0bfe008c1b7817b05c61c6c38f806f14ee451401c905f01da3f2430d813505821aec2ad80751a320e2c03c8c430e7647cc22a83a080f31ca41ec83df08aa16440948191095a3bc418783091e3501d605280b3136e1b144e7406f81b6008c0bd871b05c617fc00280972012102a011c00b0d06042c8dd80db00f617fc2308459004645140df80490e363f2430d8135058228c40ca864500a719ec90f40498e521a0c39a90270e9e18dc3568743072a310c2904023800a1aec011871b009219ac7e481350ab603ec05280b30de6273a024c0230e3e1c6c38986bb084e1ca405a83d507a640848048fc9002a006400784fb038e186c09a80af0582156c045802b243a041c3a685a70e62160409c84c900920084431849f103215ac0ac89f0809302940598966805719ec14c4023820a0eaa005c0db00f617fc8b380a300160d941b7802300a601bc3908a77048e012409a86bb022e156c015812280df008c005836f06ca036c8b3807b0bfe1cd4813874f0216048c31b813d18b61aec2de86a5022e00ae015804a80a7008c005836f06ca036c8b380a300f617fc35d8029009204d408b855b01220b940e484550246012c070802b045a03dc64e8d6b0f5638d2025ca21174e2a1c0a18bca8057114c06c80e1045a3e4c7d183c71e7500a61728aaa8047002c1b782e306ca036c8b380a30bfe001403d82c302f61c4c390809702ae00e494d8a77228a03b41238fc9026a1aec2ad8023005200ac68c838b10c60f0c40a80d319d6060456e402b88a6199430186551de2144c3ed8ceb00f217ac4208fa28053114c08a823b1f2633ac39540238296029405989511082014a005c0db22ce028c2ff800500f60b0c23084590202002c21287eb0eee048c0148157037e008c3898721009229dc09a90c10d76045c2ad813b000600ac4318ceb031d008e1618735204e1d3c31b86bb0d5a175c2e8807f227e04d433d85b70d4a28c408b8085000616ac6bc80231ba500a62ff81010016048c1618005084a1f9c839901905d6116423080db22ce028c03d86bb0136012430f8649026a045c2ad802905ce071c03782510cf608e410b82991fd24354025822f1e4636cc07e8e1280df097c001802b02c201bc50d402b93d62b544ad880f159900a635d81350ab6045c2bc923b0146026c161874d00520654015832b06660ffc1068074805304d4393861f0c36031405d81bb01262a9439d90e50b12162c2c88091114a055401480e90486019203acef91dca3b2c77780751e25012638f87130091026e35d87350e9e2aac08286370d5a01fc049c1350cf6195c092811701220ffc00189eb12b601b4566407f8f164192005c10108c2116406d9167014601ec2ff800b02ae06fc03f87130e424a6c53b8fc9026a1aec91d90c10ab604ec32281950656024c431823b014a000a049c55b226e026c89b83ff19d6032c0a68092827719ec94b407f88c206fc8b380a300f61cd403f86bb0d5a0b74022929f072a43647e6929a8017459c0518005012e1aec00585a70b7a1a9407d809b8296029405980928017041438f871305ce071c2ec85d30352012408f809b243a002c0c240498d5a3f243be8049124904161738aaa8203116406d845281f703ec1d883a51f0503ee732839b1cd5025e8d6809707620e6c72440db80f617fc0b98ce50d761d1c07d81ad102e02540bb87130e363f2422c8a67026a156c06d8101224e055c7dc8a772182106416e8767048e045c1ff810515a5045e05280b3133104161ff8ceb15a90406213871b012a3f2409a871f0d5a214405d82e705be44540a8919f214e005427d813f020a041c1238731031a0ef206dc5ff0d76205c38d8747012a3f2409a855b02e601ec0d6817714ce03ec67280db047602940808fb914ee430420c82dd0ece218c68c4101a24e02ec1739115214e04fc08288631051036e67286bb102e1c6c3a380951f9204d491d82c30bfe00141f984230fda209438f86ad10a205cc03d81ad02ee299c38980fb226e064c0ab8fb914ee4514860841901da0b743b38247032e1cc40c6813b01b62974080894281b7036c0528ceb0eb6045c56e4197826a156c0c8873b1de2195428989b319d61b043ae41938bfe205c38d8747012a3f2409a807b226e339435d923b0ab605cc0d6817708b2109c38f86ad10a2299c38980fb224e02ec17382df222a05448cf90a7002a13ec09f8105048e041c398818d0276064c06d89428327029441492a510f1036e06d881112b904ee4f4813b13ee24b44f9850313d9041e09a81910136041c2f98c6b05f906463938686831f238c0378bb1026a3f220c0ce271c420f1c709417f8c0216e42aa409393a226644a889a3012626aa0bdc74f05c61d0c118417785b6115420b40ad8e6a185c5568637015904f62eb85d1227e4192080c101254a03da08ac115027905ce5ed819a814b)))) (q (q (q (ReplayFast.packedGroup 6 0x449c2638051229606c202fc01b0016034402f80a681ab0b241628de322423c02053c0151809017e3a3814301aa017c22a874f024e34c202fc38f139e01bc55080d508822e4c069800b01a20d340a18c390e8e06b402f84c7233e3f1c61786df01e61fd202fc69f0882002c22b90610e8e06b406880630152129c053902f1c36313c636805e81ab30e40378aa102860fec21c838f139e1d1c0d6841500a2467c7e38c2f027e035415a814b08b1050e1c789cf187201bc5508747035a002c068843f00a2050c15982b5028e299c1b390a10d4202ec0f58939185e03543a98e0e828f1d1c21f805102860ad41c789cf00de2a840a38c2f01aa299c0a5c00b01a20d9c85080bb03d6382a0a3c143087e1d1c0d684cf1042299a0a1c747087e01441c789cf187201bc55081ad172610ec069813f1f8e165c2ca8c73065a0f8209fc9cf15422e4c0698c3908761fbc617413d972630bc36f86c7139e30bc2ab804d2179038e22580e30277112c9124139800204e416382c5195504e667182cb194504c608c83a51caa0b3c6c0412b8e121c647714129805e3a9473c8719024b0b2c7494123807e06f484990c88243002c06880bb015e366434f8459112e004c006846107a2039c0fb9145019d046608c8dc9058e36da08cc2d5059e3cfa08bc1170223044416a82c71a11045e08c82d5059e045a08cc77f058e36e40c48d7e822f3d040c48e548223342c1678d3c82170d5c3bf40638e8e002c3fb40538d96014c8e683ed0592395c2b48f5a80a7014c03184e08023004409e409980220262083c0111135041600888a6820300440ba40fd8022214207dc011072903de0088aa881df00440b240e9802240a2073c0110801038e008882281bf00440e740dd8022210a06dc01120c903660088604819f004481240cb80223fb2062c0111f9503060088626803f004400f40bb8016407a05cc2631b2902d613782591b5d02ce059826f0f4d02ce76382631de902a600585e6814b3f4c22690a6813716542cd9092812b02d40a940939dba0b5c6e2408980160222045ccb119661782044c63106ce0442026c08b0112013428f852918510136026808b8a3a022c293852b1381022e28e89bd0a7e307a044cc2f02f214d461040559ee607f42c6817e803b025c1da401b803617fc5e5401b80f601540fd801b06d6118200dc05500362a2400e800b01a22ea40fd8a2316ca451c90b87990f1a21ac18880890bba06a44f3863d0116072481780288117004400e8ba9242e402c41585b1017e030c5dd90e70bca17b43dd8bc10a2e037a044cc8b02d616c40e290ad038641a489081570d7a39dc0c586370c7e18f474f8e9b0c663a8a00dc01100aa002c06881f3121218240d3817302262e7c00d81c501ba00fc8569029017240b45dd80e703be2f0428d847880ab288c02a8a8903da266c2d881730022038c0d3860903da17d4511800b02c60714023916710d62f3c3d880a315ae41a41ca808587a21d3484986bc80ab288c02a899b003a2ea41fd90ed201620ac3fc8bbb0f321e345e48ad708ca2ea41fd90ed0f361f0c215800b22ce11841a4836716ca0c448a380d31d2e0c4c74a4055803a072c4cd8a2300162f3c02a87292376402c5e3882b0bc61fe42b88bbb1766002477e887306fe118200ec01d133601e60fd8172803b002c07c801d03c206b40b9881700121c7c0b886bd0d3e131a00ec1ad087e1d1c5338bdb082e02b40049234803706ac45a401785ae3b6a00ac41b000900463e985ff00f6119c42b8011002a002c37a84ed019e1ac423586230c4a11a430f8619253645841ac877d225a226449288b11102119422e40158016004437a86b1002a0d9c27680ee802b002c00886f50d620dfc067846909da4864194812a8023025423388570bfe002c068807b0022189400e801b0c32005c8ba808525360e5c1128aab1b3e115403c808b0112001404b801511ce21d447088dd111222e42198d2d08f5022e1b3837b021501e6005807b019e17cc233846b0c46187c30c87310e5e082c37f8bd909e2150403c90990d21021623388572536072203fcf991dee0b2c7ab4079819e042c2a1835880df02542214063858e35fc2b48dbe80a70b541678e550ad23d1a025cd971b7209bc6e140499e96478c8cb403986360dfa017cd8f1b220b446c5402b88ae10342c040299522462c25d4023805e25aa005c00b06e60f3a010c16d00c50056450801e80171acc005801503da0faa00ac00b03da1182005c5ff000a01ec06d800b0d0646ec08580230246005453b914501da00841b782e3007200a438d871f20be3f2430d813505821aec08b855b009603840158455025212b40248d4507f23552024c7ab078500ae39491f302fa310c39d4029809202b2010c0150bfe002c01181230d06042c8dd80db00f6118422c80490e36417c7e481350d7628c408b855b00a600aa00ac5ff0016008c091868302161ca48dd80db00f61aec00a834906de00a438d871f1f92186c09a81170ab6012c060802100de310c39d91f308aa0b940e4406f87b20f7c22a81470391008604890090042071c1c58863078602bc06991370b45005635d85ff0016008c091868302161ca48dd80db00f6118422c806f0e363f2409a81170ab6012c0708015005608f4915811e8057042c38d8fc9026a024401580a9243a) (ReplayFast.packedGroup 6 0xc422981e3014603da023c00b008e231c83b40478092011c0024049806200847ec8048808f010c00580731dc60dec021800b00e63b8c1b680470df6008403382d700b101ce06a82d11dad019e02180210016015c023834d02561c0437d86ff00b20b2c7b28f6700ce3c6423982590a6a1ac4567406798ee32746a081031c31016676b8f0f06120c0c7058c9d1d910126023822d14fa10d45cc4043809207dc021404980b2002c024836d06f606dc01081b302ea2d1c1bd800b00ae1c0437d86ff0a2213ac0ed85c715a90166024836d192d0126637804380860084024871908821d1c0f2817e8093010c010800b0092066c009800d0032033c0af8166809306b42208817223e449a021c00b192e05940ac912702be4512018c1ed047e002c02b8047069a01ec07c886b0bea002c8b0806f22ea00fc0578a4502520dec38086ff0d62048c88681810e9a45143bc85910b42010c3df402f8e8e26848ab40218c121ac401080570bfe1ee402380d300160d343e691bb010600bc0188bcd144210ec5d8806d03d500c60058057039a01ca017c00b00ae2eb45dc80ef1439008601085ff150d0086017836d0062008421f845509fa276a018c0210952276a017c057001600bc52b835508b2295c005843f088a29f483b8047053a05947a08a3f00ce09b4137878f064e0122017c02f150e00844ed81f723f500be1bd92388043015c3e680590c12015c00587cd0f7229fc023834d151601f402b85b1093614ec018802106da08fc8a9802f023647ec34590e308b2083c0048713084e04943fc80f1105620bc805878d23ba062c2bb8ba4824b2e8c0d28973032d046e1b680570a76126c0c3800b01f202440018125023611942a18d1b06aa2b42092c36d00ae002c07c87f9016220ac41a900b0f0211641078583084e4774565411b97362b3c5de8bc9221e10e43c485c521e500be1b680570a76126c0c380f914f62a0c36b802f0122295c00184c30a862a02017c49b0d16438c382871307a2150c540848301e2215c542402180ae14ec2fb800b008e0d34077811b000a00848fd90e303da057c3898a850d6203c45404021808e002c01081ed005d046e023849b030e015c07c837b012200840f68124804329ec545802114ad00c602b853b0936061c00580f90c121ee402380ef15162a0c2f9811b06f602440a0803123761ac40b8923b0fe23122018c04714fa06bc218803082831154092c7011a41046e00580570f72011c07c8459087e29f414e91bb03320594358923b0fe202446a140ef82d60d3406981cf20aa0c5203bc0ef03e219cc36a8077030503be38d871f01ee199c3fd4057a42a015a017d077005e39e464b812480af015c4a4800b03da03bc007814122ea1ac40e040ef80ae25240f681a700f6057c800405780ae17fc4cc405781de26343588993010624cc0af823b00ae2644357811b01fa1f2a02bc05701e21e444ad411b8c36046a077c0ef0d62264a077c0ef010624ca077c99d01de1f344c840ef8bfe26642d885e50a5a17ec415900b21c2263c3a381ad087e205c31d84150d5e1c4c0fa80f10e5a03bc11d41f183e21d3a0f2d1650145074656780f115a5066687181e503e5065e0af80d68237188407b402f8392065c01740478bfe011a089d1210271011e5b1811b14e6011c089411b83f248540af897d16c2020c507816b02362d640d281d112e614d40cc411b83f2057c5b0921512fa002c358881716ba1c4c05880f1105a113c5ad811b16bd07e600d875716cd060e393835c81ab0b1c06a402b881e00aa010c5b3004104ee0c1813a804b0e7c012417982f2002a0fac70b018105fe0bf800a813b148c04e41f38e3603da0f2c6d303c907c63a180f683d714c40b741e993c214944ee41e7937e3662032c065003d01de32b8076805f079c01782d510a9079e0178ea505ae39e20f2c4930cee436a0f1c677252d077e1fd83e5002905860aa81610efd0776372863d10ba063c6e6869f1bae366437381551baa058408b41db9d6a364c16b8e8083b3321c649839d1921075e0eb853f0a762a620ebc94d0a72254a0eac7570035074621785fc839f13742b841cd8b5216c450f40cb8cc6030200ac0cb145a03cc2fb80148197002c0d681cd02e607ec40b81e10e3e21740d0869f0c76032c0a9c43f02a5073603789e501e613540b9405b8586016a091c2c30245072e161871680c30b0c03040858586021201cc2c3007103461618d9e80570b0c015404985860122005c00b01a1070616190de836f0b0c10e41b5858647da047c2c3011d06ce16188ca821b0b0c08641af85860aea0d0c2c306750676161899683370b0c81e4197858649da0c9c2c30415063e16190e6831b0b0c575418185861a520bfc2c30b6905ee16181a082f30b0c44b4177858617220bac2c308ad05c616184aa82cb0b0c18841638586452a0b0c2c323b50566161903e82ab0b0c8354153858605c20a8c2c321ad0536161901482970b0c8284147858640420a1c2c3044904fe161837e827b0b0c15c412785860afa079c5ff00bf002c068800500be301420d801a80bf002c02f80f300b630e43a381ad102e131c028863d088210fc35e90e704321a748ae88d7241a04f2079c12700be002c34f86bd0c7a205c079412780be029c079cc05002b002c06880150035029e0058747035a)) (q (ReplayFast.packedGroup 6 0xb540988020809f005c00781950096002c0aa81c903fa0012019c017001e0654025800b02aa07240fe8033058e0012019c04f002e003c0ca804b0016055492980531b9a36040988dc902920fe405d8ab3084209443bd87e700661f3c41d8787070a056c303860d02c20774334805680a7002c0a6815d0295013e007800b002e06540258155039207f416780048097002c00b800f03ce003c00b800b0d9606542bd864700a6035c0e481fb047602c402591ab0c8200840a18a1f003600ec085404b801601641d983b91b05005e007800b002e0724025815523f9012e007801701d5011e0708ba6805b12341678092802f026400b800f03fa001422a81ed03ee002c803802d0d261a7434d86990d4e01cc3a78251008e14cc0aa814d04fa0a2c1ec804f009637c46ef8d0f1b0a37bc0c486e70029012e53a83f7009628bc6898d890312020a027cdbd1b8a34246d6805b14ea013c12e4047a00e002c023809300aa1d4c04a804b87ee132a016c455200e026400b800f03fa00140f6800b005a024c02583f7015e1bec02a83070ea62dd2025c00b0326003c025848106f602ba04cc01703fa001422a81f700160db41b380af00e7002c00780bb0126011c05380730d361a6402a8753012a0fdc5178ae707d22eaa04acc571b2e02541d78d9b07ea2eaa00bc00f03fa001422a800b05ae0b3c000801706da0d9c03980bb014e328404c8ed701aa1a6c34c90690e9e001c02a81b90ea6037c1d88bab20420fd476840d5801602be1e8885c802f002c00b874f0e8a064c39a402d8016190405d837b10b9005e22a90070016003c0fe800503f607b406a813f0dfe02ec00582cf05ae115476b8017090203bc01680ae81ab002c22a800f03fa00140fd81ed06f6058c06a905f2012071a06ac2cf05ae035404c8ed71da217ac1fa839b01c10356299815504fa0f64012811514ea02c40848a9e804b035472c8f571a823d4c10287850049037e06f82cd059e393206fce5705ae391a069c00b05aa0b3c06f81191e9a3c5432780d281bf0b541678f4081a7002c088839b078e1dd466e40bf817e371202bcdc300ae37a205fcdd7058e37aa049c48d1b7a0b2c6d0408d9952329c2f0408b98b20b44628407d80fa20f416b82d51dbd01f66e58ddd05a23672033c0551089016e6e286e71b85015604982cf059636a201ec4790dde3d2a007c00f001600f40d0874f07a2036a01ec00f102e1d3c3a1912104620082007c00b0c7a1d3401e83cf247211840f681bb08b240ac02d86a7037e044c0339259001e0104002807d03ea131c02a407d807a1164815800b08c207b40dd83cf0c7a1d3491c805b0226019c92c8041000a003c0df861d00aa054c20c4067a242329202dc1b5031e2174039805b237e07042f980410272178202dc0730f8e034c002805b20d233a41638cd680b700041638ce6807b1d3431e800b031a00f40fe8455025e07dc0dd81bf00ce217402d863b224201cc04585e1000a00041658c79196e329c06f8caf0ea600dc1fb8a2f031230f2033c00b007a04bc0df845503fa1a9c1bd836d054602ec803800500ce21f400c805480cf11541b682a3200e0dec05d81bf001e01560109021012d00f631e800b007a015442e91fb01762dec0104055807a070c2ee85d922c2023422d902b0c7a002c0c6874d0d4e01f40da925900ce028c02a87c701a602ca03ec6a7007a070c0d481ab0bba116c815863d001606341bc812d0266047405f85ff0176144407b85bd092208cc427403d811a116c815863d001606343a6803f037a055414f807d0d3a1a9c83486390b02164c00280010596037c0968133232212fc01e8cb081bf070406987c7196101f60058155007e023422d902b0e9a18f442e92150e024964300807d0009023622d874d0c7a002c2c585990b9e174c0e189bf007e0a7c07c819310ba48548fd8701004206d488684bd011a037c8a286cf0362076207cc5f30b3217c42c5845b2056002c353808b025a04cc25f80f7807a02ca045c5f30ba6173c2f8804d1e8a33ec04582cb19ad03c626a815081df03bc13782cb013103be07782cf008e09e468340ef813209e469240eb8052002a023c0471bb9035679882cf1e31034e28b804d1fbe01d205cc49501d6143a05ac0b50a4614e45df40b59762149c5d740b39d3a3ad41658e80815f02cc05782d7059e02641318ec0815f011c05a80b8814701148b640658b2e164c2b2806480fb00041658c84802f15bc00b82cf00f902667698db905ae3d52041cf9f059e378203ec2cb1b4d01ce34e87b70c7a2172033c3252465010e0ba8409008501666dc8dcb058e377202bc2c71ba9011e6dc82cb1b39010e0ba81770ed204f200bc0171b8500862ff802080631a7c0bc4021808e002c0218059027232940ca803100ae03e401087471add00860188021001e003435381ad102e429c0314059806201260059121137e449a023c0310086011c20880490e1e0142024c0210062010c02387471001011e22a81730063012402180310042011c229836d032a002c0898ca500ae03e48b380590d161abc1b68293053608e401b80db1add0166021836d00161b440ca805701f21ac404f81f7036a1a9c846809900ee057c05181010dfa1c4c7a5805915aa0744566405986aa43c413c8d268093002c83b837b148a00ec0108147008e) (ReplayFast.packedGroup 6 0x33c02c8021228a1d3c58985b701fa06140088808806f1c64388819a803f005454a8465135900762f5885f0e39001e00d800700aa2efc94787f31331001e00d853f0a722644947808080031e5c003809f0f2e17fc0008007032a13b40028743018a1d342ef806b037e080c0f684790bfe006c0388031007a002429e86791761001e35880010e9a177c03587430e8e1d142ff87970462006c003845503ee07b40388031001203ec0568bd514422b545ce83e700fd001e00087470e9a1d0c118801b0bbe001c276806b0bfe1e5c05980710a7e14f40268bb0800f1ac400b40018d6200041c780c3002d00063588001000e06b400b4007832a1d3c3588007002d000635586b10bfe1e5c27680010b1617d42cd85d30be632943a78007000a078406c807b0e42007c01b81bf026a01cc32b817d00fa0074027803100e201740048bd51a0100de64582cb190d007e65285f30bfe115402b80b3026a076402e400780a2131c220843f08aa08645cf4001818e02f42738797000e000402881ad23ca110421f8f10800f001c0f681a701d200dc2a58581033e4002000c7970d6e13b427380070e9e408406380bd003e1aac2ff823301fa036409a8497008e007400087b508b600fc40180b9020e114a01fc5ff007d000609a84ed0b12000400281910596486402e8cb0808f01ec53b403f80ba02ca010c155004206546298047011e1d340ce82b30d3e05e422c40218c7a008401f808510b900fe3a6815509ce06fc037402180420554041402180421a7c06c402182aa008401f813900ee325a01fc0210e9a05543fd86b10c361b543698c97194a06f44bc40218d621d3401f81550c7a1be437e802101160284917408b8dfa1be430e861b007e21f40de854d12f2166c2cc8ca50cc6072c64b8241065604da010c61b0b2a159409c80210142090c64b40858d56003a041c1bf0e9101863a98022806f00dc2fa8061017a424c2c78104805b05940164081803611fc4cc405380a6003a012c2cf004901f6385817d03a501d608f80d880e71cec0f08727018901c6015899c80df0e246418c85191a0b4464a406b83f642b2033c3c309aa2bb2032c96709aa250a02fc05f00d601c44db84d51299017e0198877001207a202ec0b50035016e1c680dd01c501660fb81c480af40240e1814f200100862c985630195006e010801a80ab145c293852b21522662029c0c9001e02f406381ad06da17fc220845b010e06fc00e83ab00a61594002808518f60ec41dd8ca880a7007c85387290275013e00e801a809b04d42de87370e4a0312016c02d0919008e011804d137601ac51c404d8046209c0388032803b00748d6404b806605ac0b6894a808f013c0a282d505ae328a019c9410057013422c802b017617fc002807b0016003c35886ab0096011c5338053006601f2029c1df0eae210449e404d801e01340f080c4808f012c20d8046809b00ac03d81350122186c119823b017617fc002800b001e1ac4025813f0836011c0d681730e8e205c220806f082a401c18e831b05660c5c49c804d224e139c0638065010a31ec1d883bb011901362ac881702ae06fc2b9821909e207bc2ea85cf02d2013449e805f138a26dc4b383e90139013640b871301e2075c675402b8bfe0014005804d06ce0dec0f0804b0836011c0d681730e8e11540078415200e0314015811e809b014c33d86370bfe0014014800b0096036c20d804d0e9d014e2ff80050052002c39a804b083601360238459088206b400581e1001e1aac062811f0b12162c0bd808503ce449a025c1d51331011e4d68757135500ce05486d080531ac400740178bfe078400b874d001e1aac35b800b018200cc02581270052002c002804d08aa00b402981b92012025c6cd83f5008d014e0058053001e071c82f8d9b07ea04d47e3885b0eda3692029c001070e0b2c628404da2ea002c2ce859b0b9e174c0e281c708aa417c0168d9b07ba1c741fa80e107360e8c046404b801e06ac25381c503ee11f48a240338016314c0688461001a00640d584d1094e07dc2a58166805b00b476b82d70125005e00786ab0016005c0b28195155e279c0e281fb01f604fa00bc00f0d56005c55780fa802f003c355800b002e314c0688195006604340fb804a802f002c00789e7038a07f400b845503ee1d3c2e885d7155e08c40628aab06d60d248ba80ad204e1cd407291930f4a195c6cd801b068e019c06686eb006201343958a210e3a21e40b7404d801202da018ca8b0eae2a1a00bc9e7038a07dc0058aab0096066a007c00b002e1a7c0188193001e48d439a400f8062005c34f800f0016013422a810c809b057c018836d0016005c0b2845b03ee056400792748063005c0268459212e00c2027c08b02890136005800f002e314c019869f021a07dc22c8031009708cc8a24033a4a6449c0e385d90339005e0078017032a012c005815524a6014c0278119006601346bf83a50042005c005804d001e0654025815524a6014c0278119006635fc1d28db50c82063c05f86ed003501360278033002e003c0ca804b001605549298053039207ec0fe80350c820b5402a885d031e048434e81c704a211640d5804d0f8e015c07680cf066e00ec069404d9e9201d4884804c80af09442ad87c70102017406940558016005c0078195009605549298053009e))) (q (q (ReplayFast.packedGroup 4 0x244003800d000633ac03888791441006e014800b027e002400280170882116c0d680f5063a0acc04381bf0e8e07840318053001e139c276809b018a0f6c003805b026a00bc0488d05189a01846804019a18a02948134017805200140058c6f027e1104254401580161104021401180da019a004c5ff001100365e284d5150900260248005801a0024002400d802600a438c80168013002c0048041148900260058009002211840fb8015148a00340228a45033600ec08b40159442106c51540118012002c00887150112001405d8a4506ce09f40208045014600d45558455029a00740128dbd1bbe36141d8918680230044005800f0d56129c093800080230044005800f006e0002008c009001607b422a81bf00220db42f5802c802306fc00b40098016004400481650e3202241b680168013004c008800b156602ec522837906ce09f402080450146086c8ba91ab1556071c22a800f029a068c2ee84f107b2145c00a8009009604544b980e704750056008800b148a028c05d8041008a003c8d5917506f60de400280150062006a00ac00b083603fc00f4011801600140088013148a11841e78041008a00ec0fb8aab022e05340198029002a0d5c3ab81311449004e000800e8023002c0b2819b0e32004c006801901560adc8ba800f0d6e) (ReplayFast.packedGroup 2 0x116c0d680f5063a0acc01c80870e8e078411980630032003c0628939215e04d40e388170ab2055c7dc871323ce05a40018005035a071c0ab87471272001c1e0800d002208ec015810f0bf22742008c06901e614ac29e8c12801b017c0088064800f15640488d190046218c0158ceb004e03cc43c88468007)) (q (ReplayFast.packedGroup 1 0x24005800f0d56000440b80750b12162c00a9125011d000e00280090016000c22c84410026205c64b8021224d000e00d8029001604fc00280170882) (ReplayFast.packedGroup 0 0x42ff8079000900062ff8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28016 : (runProg 6 (evenMask 217) (s28016,get4 s28016 0) p28016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h90 h92 h94 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4954,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,Z5739,Z1489,Z1489⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7059 u16 16) u94 94),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z177,Z4036,Z177,Z177⟩,⟨Z1019,(R Z5239 u90 90),Z1019,Z1019⟩,⟨Z1779,(R Z6198 u94 94),Z1779,Z1779⟩,⟨Z2666,(R Z7301 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z359,(R Z4552 u127 127),Z359,Z359⟩,⟨Z1160,Z5404,Z1160,Z1160⟩,⟨Z2021,Z6608,Z2021,Z2021⟩,⟨(R u118 Z2882 118),(R Z7453 u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u107 Z557 107),Z4817,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1254,Z5561,Z1254,Z1254⟩,⟨(R u43 Z2222 43),Z6905,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3399,(R (R Z7688 u92 92) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R Z932 u81 81),(R Z4986 u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1542 u14 14) u32 32) u62 62),Z5819,(R (R (R Z1542 u14 14) u32 32) u62 62),(R (R (R Z1542 u14 14) u32 32) u62 62)⟩,⟨(R u113 Z2515 113),Z7122,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4204 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1062,Z5303,Z1062,Z1062⟩,⟨Z1853,Z6300,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7329 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z384,Z4680,Z384,Z384⟩,⟨Z1180,(R Z5439 u90 90),Z1180,Z1180⟩,⟨Z2054,(R Z6773 u16 16),Z2054,Z2054⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7503 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z617 u92 92),Z4843,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1311,(R (R Z5597 u90 90) u127 127),Z1311,Z1311⟩,⟨(R u107 Z2239 107),Z6938,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3488,(R (R Z7739 u92 92) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5036,Z980,Z980⟩,⟨(R u96 Z1600 96),Z5978,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7178 u16 16) u92 92),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u78 Z287 78),Z4324,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1094 u81 81),Z5334,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1886,(R Z6366 u94 94),Z1886,Z1886⟩,⟨Z2795,Z7398,Z2795,Z2795⟩⟩,⟨⟨Z403,(R Z4750 u127 127),Z403,Z403⟩,⟨Z1196,(R Z5480 u127 127),Z1196,Z1196⟩,⟨Z2076,Z6810,Z2076,Z2076⟩,⟨(R u45 Z3121 45),(R Z7568 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4878,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1327,(R Z5634 u90 90),Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6965,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,(R Z5207 u127 127),Z997,Z997⟩,⟨(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),Z6104,(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128)⟩,⟨(R u113 Z2617 113),(R Z7238 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,(R Z4448 u90 90),Z331,Z331⟩,⟨Z1133,(R Z5362 u127 127),Z1133,Z1133⟩,⟨Z1970,(R Z6456 u92 92),Z1970,Z1970⟩,⟨(R Z2838 u127 127),(R Z7425 u94 94),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4791,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1226 u32 32),(R Z5515 u90 90),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6848 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3318,(R Z7602 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z773,Z4930,Z773,Z773⟩,⟨(R Z1411 u92 92),(R Z5686 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6998 u92 92),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,Z4961,Z894,Z894⟩,⟨Z1506,(R Z5749 u127 127),Z1506,Z1506⟩,⟨(R u49 Z2494 49),(R Z7073 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z188,(R Z4072 u90 90),Z188,Z188⟩,⟨Z1027,(R Z5243 u90 90),Z1027,Z1027⟩,⟨Z1784,(R Z6242 u16 16),Z1784,Z1784⟩,⟨(R u124 Z2671 124),(R Z7308 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z366,Z4604,Z366,Z366⟩,⟨Z1164,(R Z5414 u127 127),Z1164,Z1164⟩,⟨Z2038,Z6718,Z2038,Z2038⟩,⟨(R u49 Z2902 49),(R Z7458 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,Z4822,Z579,Z579⟩,⟨Z1278,Z5567,Z1278,Z1278⟩,⟨(R u107 Z2226 107),Z6914,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3432,(R Z7697 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z5001 u127 127),Z941,Z941⟩,⟨Z1583,Z5828,Z1583,Z1583⟩,⟨Z2522,(R Z7134 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z4224,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1067,Z5315,Z1067,Z1067⟩,⟨Z1862,(R Z6312 u92 92),Z1862,Z1862⟩,⟨(R u118 Z2764 118),(R (R Z7343 u16 16) u92 92),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z389,(R Z4720 u127 127),Z389,Z389⟩,⟨Z1184,Z5449,Z1184,Z1184⟩,⟨Z2058,(R Z6783 u92 92),Z2058,Z2058⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7512 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4853,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1315,(R Z5604 u90 90),Z1315,Z1315⟩,⟨(R u43 Z2243 43),Z6943,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3495,(R Z7773 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z984 u81 81),Z5042,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1606 96),Z6002,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2575,Z7191,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z293 78),Z4352,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1098,(R Z5340 u90 90),Z1098,Z1098⟩,⟨Z1890,Z6406,Z1890,Z1890⟩,⟨Z2809,Z7403,Z2809,Z2809⟩⟩,⟨⟨(R u1 Z414 1),(R Z4771 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1201,Z5490,Z1201,Z1201⟩,⟨Z2082,(R Z6820 u94 94),Z2082,Z2082⟩,⟨(R u109 Z3150 109),Z7572,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4889,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1363,(R (R Z5642 u90 90) u127 127),Z1363,Z1363⟩,⟨(R u45 Z2310 45),Z6971,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3547⟩⟩,⟨⟨⟨Z154,Z3887,Z154,Z154⟩,⟨Z1001,Z5213,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6118,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2650 u60 60),(R (R Z7248 u92 92) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z342,Z4472,Z342,Z342⟩,⟨(R Z1142 u94 94),Z5382,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u118 Z1981 118),Z6472,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2847,Z7432,Z2847,Z2847⟩⟩,⟨⟨Z512,Z4795,Z512,Z512⟩,⟨Z1234,Z5521,Z1234,Z1234⟩,⟨Z2175,(R Z6853 u94 94),Z2175,Z2175⟩,⟨Z3324,(R Z7633 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z804 78),Z4938,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1427,(R Z5697 u127 127),Z1427,Z1427⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7004 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z4967,Z906,Z906⟩,⟨(R Z1513 u94 94),Z5792,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2505 49),(R Z7086 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z4100,Z192,Z192⟩,⟨(R Z1036 u92 92),Z5254,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1819 107),(R Z6252 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,(R Z7317 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z376,Z4632,Z376,Z376⟩,⟨Z1168,Z5426,Z1168,Z1168⟩,⟨Z2046,Z6725,Z2046,Z2046⟩,⟨Z2942,Z7474,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R Z4829 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5576 u127 127),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2230 107),(R (R Z6923 u16 16) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3437,(R Z7703 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,Z5022,Z960,Z960⟩,⟨Z1587,(R Z5846 u127 127),Z1587,Z1587⟩,⟨(R u49 Z2530 49),(R Z7140 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z4240,Z263,Z263⟩,⟨Z1077,Z5322,Z1077,Z1077⟩,⟨Z1873,Z6326,Z1873,Z1873⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (R Z7357 u16 16) u92 92),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z394,Z4737,Z394,Z394⟩,⟨Z1188,Z5458,Z1188,Z1188⟩,⟨Z2062,Z6788,Z2062,Z2062⟩,⟨(R u124 Z3092 124),(R Z7531 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1319,(R Z5620 u90 90),Z1319,Z1319⟩,⟨(R u43 Z2249 43),(R Z6950 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3501,(R Z7779 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z5053 u127 127),Z989,Z989⟩,⟨Z1615,Z6042,Z1615,Z1615⟩,⟨(R u113 Z2602 113),Z7200,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z305,Z4388,Z305,Z305⟩,⟨Z1106,(R Z5345 u90 90),Z1106,Z1106⟩,⟨(R u109 Z1925 109),Z6418,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2817,Z7412,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z4779,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1208,Z5499,Z1208,Z1208⟩,⟨Z2094,(R Z6829 u92 92),Z2094,Z2094⟩,⟨(R u64 Z3216 64),(R Z7579 u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4897 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1385,Z5654,Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z6975,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3559⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,⟨Z1005,(R Z5221 u127 127),Z1005,Z1005⟩,⟨Z1746,(R Z6134 u94 94),Z1746,Z1746⟩,⟨(R Z2654 u60 60),(R Z7257 u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z349,Z4500,Z349,Z349⟩,⟨Z1151,(R Z5389 u127 127),Z1151,Z1151⟩,⟨(R Z1991 u110 110),(R Z6538 u92 92),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u64 Z2858 64),Z7441,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4802,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1239,Z5537,Z1239,Z1239⟩,⟨Z2179,Z6869,Z2179,Z2179⟩,⟨Z3357,(R Z7647 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z809 96),Z4943,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5718,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7013,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z4978 u127 127),Z922,Z922⟩,⟨(R Z1517 u94 94),(R Z5806 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2509 113),Z7099,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1040 u92 92),Z5281,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,(R Z6270 u16 16),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7323 u16 16) u94 94),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z380,Z4656,Z380,Z380⟩,⟨Z1176,(R Z5434 u90 90),Z1176,Z1176⟩,⟨Z2050,Z6758,Z2050,Z2050⟩,⟨(R (R Z2972 u60 60) u62 62),Z7493,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4833 u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1306 u81 81),(R Z5587 u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u107 Z2235 107),Z6934,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3463,(R (R Z7733 u92 92) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5028 u127 127),Z969,Z969⟩,⟨Z1591,(R Z5865 u127 127),Z1591,Z1591⟩,⟨(R u113 Z2551 113),Z7152,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4264 u90 90),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1089 u81 81),Z5329,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1879,Z6350,Z1879,Z1879⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (R Z7367 u16 16) u94 94),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z398,Z4744,Z398,Z398⟩,⟨Z1192,Z5473,Z1192,Z1192⟩,⟨Z2066,Z6800,Z2066,Z2066⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7536 u94 94),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4872,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1323,(R Z5627 u90 90),Z1323,Z1323⟩,⟨(R u107 Z2273 107),(R Z6961 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5197,Z993,Z993⟩,⟨(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),Z6054,(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128)⟩,⟨(R u113 Z2612 113),Z7219,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z4408,Z320,Z320⟩,⟨Z1124,(R (R Z5351 u90 90) u127 127),Z1124,Z1124⟩,⟨Z1943,Z6430,Z1943,Z1943⟩,⟨Z2832,Z7417,Z2832,Z2832⟩⟩,⟨⟨Z475,Z4785,Z475,Z475⟩,⟨Z1220,(R Z5510 u90 90),Z1220,Z1220⟩,⟨Z2100,(R Z6840 u92 92),Z2100,Z2100⟩,⟨(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64),(R Z7597 u94 94),(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64)⟩⟩,⟨⟨Z758,Z4923,Z758,Z758⟩,⟨(R Z1407 u92 92),Z5676,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),Z6980,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3578⟩⟩,⟨⟨⟨Z167,Z4008,Z167,Z167⟩,⟨Z1009,Z5230,Z1009,Z1009⟩,⟨Z1768,Z6174,Z1768,Z1768⟩,⟨(R u124 Z2662 124),(R Z7295 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z4528,Z353,Z353⟩,⟨Z1156,(R Z5396 u127 127),Z1156,Z1156⟩,⟨Z2008,(R Z6578 u94 94),Z2008,Z2008⟩,⟨(R u118 Z2869 118),(R Z7447 u92 92),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u107 Z548 107),Z4809,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1244 96),Z5554,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2204 u110 110),Z6895,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3388,(R Z7655 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z816 78),Z4948,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1471,Z5726,Z1471,Z1471⟩,⟨(R u64 Z2449 64),(R Z7054 u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4955,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,(R Z5742 u127 127),Z1490,Z1490⟩,⟨(R u49 Z2490 49),(R Z7060 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,(R Z4048 u127 127),Z182,Z182⟩,⟨Z1021,(R Z5240 u90 90),Z1021,Z1021⟩,⟨Z1780,(R Z6200 u94 94),Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R Z7302 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,Z4592,Z360,Z360⟩,⟨Z1161,(R Z5407 u127 127),Z1161,Z1161⟩,⟨Z2022,Z6632,Z2022,Z2022⟩,⟨Z2885,(R Z7454 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z558 107),Z4818,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1255,Z5562,Z1255,Z1255⟩,⟨(R u43 Z2223 43),(R Z6908 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3401,(R Z7691 u92 92),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z933 u81 81) u90 90),(R Z4987 u90 90),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R (R Z1543 u14 14) u32 32) u62 62),Z5823,(R (R (R Z1543 u14 14) u32 32) u62 62),(R (R (R Z1543 u14 14) u32 32) u62 62)⟩,⟨(R u113 Z2516 113),Z7125,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4208,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,(R Z5306 u127 127),Z1063,Z1063⟩,⟨Z1856,Z6302,Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R Z7330 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z385,(R Z4692 u127 127),Z385,Z385⟩,⟨Z1181,(R (R Z5442 u90 90) u127 127),Z1181,Z1181⟩,⟨Z2055,Z6779,Z2055,Z2055⟩,⟨(R u43 Z3018 43),Z7506,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨Z1312,(R Z5600 u90 90),Z1312,Z1312⟩,⟨(R u107 Z2240 107),Z6939,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3489,(R Z7742 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,Z5037,Z981,Z981⟩,⟨(R u96 Z1601 96),Z5984,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2556 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4328,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨Z1887,(R Z6368 u94 94),Z1887,Z1887⟩,⟨Z2796,Z7399,Z2796,Z2796⟩⟩,⟨⟨Z404,Z4768,Z404,Z404⟩,⟨Z1197,Z5483,Z1197,Z1197⟩,⟨Z2078,Z6811,Z2078,Z2078⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7569 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4879,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1360,(R (R Z5637 u90 90) u127 127),Z1360,Z1360⟩,⟨(R u45 Z2300 45),Z6966,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R Z5209 u90 90),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6105 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R Z7239 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z333,(R Z4452 u90 90),Z333,Z333⟩,⟨(R u118 Z1134 118),Z5368,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1972 118),(R Z6458 u94 94),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R Z2839 u127 127),Z7426,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u78 Z498 78),Z4792,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1227 u32 32),(R Z5516 u90 90),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3319,(R Z7603 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨Z1415,Z5689,Z1415,Z1415⟩,⟨(R u45 Z2330 45),(R Z7001 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4962,Z898,Z898⟩,⟨Z1507,Z5789,Z1507,Z1507⟩,⟨(R u49 Z2495 49),Z7074,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z4076,Z189,Z189⟩,⟨Z1028,(R (R Z5246 u90 90) u127 127),Z1028,Z1028⟩,⟨(R u43 Z1789 43),(R Z6244 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2672 124),(R (R Z7310 u16 16) u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z369,(R Z4620 u127 127),Z369,Z369⟩,⟨Z1165,(R Z5418 u90 90),Z1165,Z1165⟩,⟨Z2041,Z6719,Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R Z7459 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4825 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1279,(R Z5571 u127 127),Z1279,Z1279⟩,⟨(R u107 Z2227 107),(R Z6917 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3433,(R Z7698 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z957,Z5007,Z957,Z957⟩,⟨Z1584,Z5839,Z1584,Z1584⟩,⟨(R u49 Z2524 49),(R Z7137 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4228,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1068,Z5316,Z1068,Z1068⟩,⟨Z1863,(R Z6314 u94 94),Z1863,Z1863⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R Z7344 u16 16) u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z390,Z4734,Z390,Z390⟩,⟨Z1185,Z5450,Z1185,Z1185⟩,⟨Z2059,(R Z6784 u94 94),Z2059,Z2059⟩,⟨(R u107 Z3041 107),(R (R Z7522 u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4854,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1316,(R (R Z5607 u90 90) u127 127),Z1316,Z1316⟩,⟨(R u43 Z2244 43),Z6944,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3496,(R Z7774 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨(R Z985 u81 81),Z5043,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1609,Z6006,Z1609,Z1609⟩,⟨(R u49 Z2576 49),(R Z7192 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z4356,Z296,Z296⟩,⟨Z1100,(R Z5341 u90 90),Z1100,Z1100⟩,⟨(R u45 Z1892 45),(R Z6410 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2810,Z7405,Z2810,Z2810⟩⟩,⟨⟨Z429,Z4772,Z429,Z429⟩,⟨Z1202,Z5494,Z1202,Z1202⟩,⟨Z2083,Z6822,Z2083,Z2083⟩,⟨(R u109 Z3151 109),Z7573,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z724,Z4890,Z724,Z724⟩,⟨Z1365,(R Z5643 u90 90),Z1365,Z1365⟩,⟨(R u45 Z2311 45),(R Z6972 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3553⟩⟩,⟨⟨⟨Z158,Z3892,Z158,Z158⟩,⟨Z1002,Z5216,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6120,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2651,(R Z7251 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z345,Z4484,Z345,Z345⟩,⟨Z1148,Z5384,Z1148,Z1148⟩,⟨Z1982,Z6476,Z1982,Z1982⟩,⟨(R u64 Z2848 64),(R Z7434 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4798 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 Z1235 96),Z5527,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2176,Z6857,Z2176,Z2176⟩,⟨Z3327,(R Z7634 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z805 78),(R Z4939 u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1434 u32 32),Z5698,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7006 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,Z4970,Z907,Z907⟩,⟨(R Z1514 u94 94),Z5797,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2506 113),Z7089,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z4104,Z193,Z193⟩,⟨(R Z1037 u92 92),Z5263,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1827 107),(R (R Z6256 u16 16) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,(R Z7320 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),Z4636,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1169,(R Z5430 u127 127),Z1169,Z1169⟩,⟨Z2047,Z6728,Z2047,Z2047⟩,⟨Z2946,Z7476,Z2946,Z2946⟩⟩,⟨⟨Z596,(R Z4830 u90 90),Z596,Z596⟩,⟨(R (R Z1302 u81 81) u90 90),Z5577,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2232 107),(R Z6926 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3439,Z7706,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,Z5023,Z962,Z962⟩,⟨Z1588,(R Z5849 u127 127),Z1588,Z1588⟩,⟨(R u49 Z2531 49),(R Z7142 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4252 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1082,Z5323,Z1082,Z1082⟩,⟨Z1875,Z6328,Z1875,Z1875⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R Z7360 u16 16) u92 92),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z395,(R Z4738 u90 90),Z395,Z395⟩,⟨Z1189,Z5459,Z1189,Z1189⟩,⟨Z2063,Z6794,Z2063,Z2063⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7532 u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4869,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1320,(R Z5621 u90 90),Z1320,Z1320⟩,⟨(R u43 Z2251 43),Z6953,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3503,(R Z7782 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,Z5193,Z990,Z990⟩,⟨(R Z1624 u127 127),Z6044,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2603 113),Z7203,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z4392,Z308,Z308⟩,⟨Z1107,(R Z5346 u90 90),Z1107,Z1107⟩,⟨(R u109 Z1930 109),Z6422,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2819,(R Z7413 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),Z4780,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1211,(R Z5502 u127 127),Z1211,Z1211⟩,⟨Z2097,(R Z6830 u94 94),Z2097,Z2097⟩,⟨(R u64 Z3220 64),Z7580,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4900 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1397,Z5657,Z1397,Z1397⟩,⟨(R u109 Z2321 109),Z6976,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3996,Z164,Z164⟩,⟨Z1006,(R Z5222 u90 90),Z1006,Z1006⟩,⟨Z1754,Z6138,Z1754,Z1754⟩,⟨(R u124 Z2659 124),(R Z7263 u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z350,(R Z4512 u127 127),Z350,Z350⟩,⟨Z1152,Z5391,Z1152,Z1152⟩,⟨Z1996,(R Z6540 u92 92),Z1996,Z1996⟩,⟨(R u64 Z2860 64),Z7442,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4804,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1241 96),Z5538,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2201,Z6871,Z2201,Z2201⟩,⟨Z3372,(R Z7652 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u96 Z811 96),Z4944,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1466,Z5720,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7024,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z925,(R Z4982 u90 90),Z925,Z925⟩,⟨Z1524,Z5807,Z1524,Z1524⟩,⟨(R u113 Z2511 113),(R Z7109 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4120 u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1041 u92 92),Z5286,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,(R Z6272 u16 16),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7325 u16 16),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z381,Z4660,Z381,Z381⟩,⟨Z1177,(R Z5435 u90 90),Z1177,Z1177⟩,⟨Z2051,(R Z6767 u16 16),Z2051,Z2051⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7495,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4834 u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1308,(R Z5590 u90 90),Z1308,Z1308⟩,⟨(R u107 Z2236 107),Z6935,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3464,(R (R Z7735 u92 92) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5030,Z970,Z970⟩,⟨Z1592,(R Z5968 u16 16),Z1592,Z1592⟩,⟨(R u113 Z2552 113),Z7160,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4296,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1090 u81 81),Z5331,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1882,Z6352,Z1882,Z1882⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (R Z7368 u16 16) u94 94),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z399,Z4745,Z399,Z399⟩,⟨Z1193,Z5475,Z1193,Z1193⟩,⟨Z2067,Z6801,Z2067,Z2067⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7540,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4875 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1324,(R Z5628 u90 90),Z1324,Z1324⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6962 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,Z5199,Z994,Z994⟩,⟨(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),Z6056,(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128)⟩,⟨(R u113 Z2613 113),Z7227,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,(R Z4420 u127 127),Z323,Z323⟩,⟨(R u118 Z1125 118),Z5352,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1965,Z6438,Z1965,Z1965⟩,⟨(R Z2834 u127 127),Z7418,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4786 u90 90),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1222 u32 32),(R Z5512 u90 90),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2101,(R Z6842 u92 92),Z2101,Z2101⟩,⟨(R u64 (R (R (R Z3287 u32 32) u60 60) u62 62) 64),(R Z7598 u94 94),(R u64 (R (R (R Z3287 u32 32) u60 60) u62 62) 64),(R u64 (R (R (R Z3287 u32 32) u60 60) u62 62) 64)⟩⟩,⟨⟨Z764,(R Z4924 u90 90),Z764,Z764⟩,⟨(R Z1408 u92 92),(R Z5679 u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6983 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3581⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,⟨Z1015,(R Z5235 u90 90),Z1015,Z1015⟩,⟨Z1770,Z6176,Z1770,Z1770⟩,⟨(R u124 Z2663 124),(R Z7296 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z354,Z4532,Z354,Z354⟩,⟨Z1157,Z5398,Z1157,Z1157⟩,⟨Z2017,(R Z6580 u94 94),Z2017,Z2017⟩,⟨(R u118 Z2870 118),(R Z7448 u92 92),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4812 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1245 96),(R Z5558 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2206 u110 110),Z6898,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3392,(R Z7657 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u96 (R u78 Z817 78) 96),(R Z4951 u127 127),(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨Z1472,Z5733,Z1472,Z1472⟩,⟨(R Z2457 u16 16),(R Z7056 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4957,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1492,Z5743,Z1492,Z1492⟩,⟨(R u49 Z2491 49),(R Z7062 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z4056,Z185,Z185⟩,⟨Z1022,(R Z5241 u90 90),Z1022,Z1022⟩,⟨Z1781,(R Z6234 u16 16),Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R Z7305 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z363,Z4596,Z363,Z363⟩,⟨Z1162,Z5408,Z1162,Z1162⟩,⟨Z2026,Z6664,Z2026,Z2026⟩,⟨(R Z2891 u128 128),(R Z7455 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z559,Z4820,Z559,Z559⟩,⟨Z1275,(R Z5565 u127 127),Z1275,Z1275⟩,⟨(R u43 Z2224 43),Z6909,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3412,(R Z7694 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z4990 u90 90) u127 127),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R (R Z1545 u14 14) u32 32) u62 62),Z5824,(R (R (R Z1545 u14 14) u32 32) u62 62),(R (R (R Z1545 u14 14) u32 32) u62 62)⟩,⟨(R u113 Z2518 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4212,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1064,Z5313,Z1064,Z1064⟩,⟨Z1858,Z6304,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,Z4696,Z386,Z386⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨Z2056,Z6780,Z2056,Z2056⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7507,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4845,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1313,(R Z5602 u90 90),Z1313,Z1313⟩,⟨(R u107 Z2241 107),Z6940,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3491,(R Z7754 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z5038,Z982,Z982⟩,⟨(R u96 Z1603 96),(R Z5992 u92 92),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2557 113),(R Z7186 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4349,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1096,Z5336,Z1096,Z1096⟩,⟨Z1888,Z6402,Z1888,Z1888⟩,⟨Z2797,(R Z7401 u92 92),Z2797,Z2797⟩⟩,⟨⟨Z405,Z4769,Z405,Z405⟩,⟨Z1199,Z5484,Z1199,Z1199⟩,⟨Z2079,Z6812,Z2079,Z2079⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7570,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4884,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1361,(R Z5638 u90 90),Z1361,Z1361⟩,⟨(R u45 Z2301 45),Z6968,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z999,Z5210,Z999,Z999⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6108 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,Z7242,Z2628,Z2628⟩⟩,⟨⟨Z334,(R Z4456 u90 90),Z334,Z334⟩,⟨(R u118 Z1137 118),Z5369,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1975 118),(R Z6460 u94 94),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2840,Z7428,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z503 78),Z4793,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 Z1229 96),(R Z5517 u90 90),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3320,Z7606,Z3320,Z3320⟩⟩,⟨⟨Z775,Z4933,Z775,Z775⟩,⟨Z1416,(R Z5692 u127 127),Z1416,Z1416⟩,⟨(R u45 Z2331 45),(R Z7002 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,(R Z4965 u127 127),Z904,Z904⟩,⟨Z1509,Z5790,Z1509,Z1509⟩,⟨(R u49 Z2496 49),Z7076,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z4080,Z190,Z190⟩,⟨Z1031,Z5247,Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z6246 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2673,(R (R Z7311 u16 16) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z372,Z4624,Z372,Z372⟩,⟨Z1166,Z5420,Z1166,Z1166⟩,⟨Z2043,(R Z6722 u94 94),Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7463,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4826 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1292,Z5572,Z1292,Z1292⟩,⟨(R u107 Z2228 107),(R Z6919 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3434,(R Z7699 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5008,Z958,Z958⟩,⟨Z1585,(R Z5842 u127 127),Z1585,Z1585⟩,⟨(R u49 Z2525 49),(R Z7138 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1070,Z5318,Z1070,Z1070⟩,⟨Z1866,(R Z6316 u94 94),Z1866,Z1866⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z7351 u16 16),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z391,Z4735,Z391,Z391⟩,⟨Z1186,(R Z5453 u127 127),Z1186,Z1186⟩,⟨Z2060,Z6785,Z2060,Z2060⟩,⟨(R u107 Z3045 107),(R Z7525 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4855,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1317,(R Z5617 u90 90),Z1317,Z1317⟩,⟨(R u43 Z2246 43),Z6946,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3498,(R Z7776 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u81 81),(R Z5046 u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1610,Z6008,Z1610,Z1610⟩,⟨(R u49 Z2579 49),(R Z7193 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,(R Z4372 u90 90),Z300,Z300⟩,⟨Z1101,(R Z5343 u90 90),Z1101,Z1101⟩,⟨Z1913,(R Z6414 u94 94),Z1913,Z1913⟩,⟨Z2811,Z7406,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z434 65),Z4775,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1204,Z5495,Z1204,Z1204⟩,⟨Z2085,Z6823,Z2085,Z2085⟩,⟨(R u126 (R u118 Z3189 118) 126),Z7575,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4893 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1371,(R (R Z5646 u90 90) u127 127),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(R Z6973 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3555⟩⟩,⟨⟨⟨Z159,Z3976,Z159,Z159⟩,⟨Z1003,Z5217,Z1003,Z1003⟩,⟨Z1731,Z6122,Z1731,Z1731⟩,⟨(R Z2652 u60 60),(R Z7254 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z347,Z4488,Z347,Z347⟩,⟨Z1149,Z5385,Z1149,Z1149⟩,⟨(R u118 Z1985 118),Z6484,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u64 Z2849 64),(R Z7435 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4800 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 Z1236 96),Z5528,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2177,Z6858,Z2177,Z2177⟩,⟨Z3339,(R (R Z7643 u92 92) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u96 (R u78 Z806 78) 96),Z4940,(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5701 u127 127),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7007 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4974,Z908,Z908⟩,⟨(R Z1515 u94 94),Z5798,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2507 113),Z7092,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z4105,Z194,Z194⟩,⟨Z1038,Z5264,Z1038,Z1038⟩,⟨(R u107 Z1828 107),(R (R Z6258 u16 16) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2693 49),(R Z7321 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4648 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1172,(R Z5431 u90 90),Z1172,Z1172⟩,⟨Z2048,(R Z6739 u94 94),Z2048,Z2048⟩,⟨(R (R Z2968 u60 60) u62 62),Z7489,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z602,(R Z4831 u90 90),Z602,Z602⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5580 u127 127),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2233 107),Z6932,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3460,Z7712,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z5024,Z967,Z967⟩,⟨Z1589,Z5853,Z1589,Z1589⟩,⟨(R u49 Z2532 49),Z7146,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z4256,Z270,Z270⟩,⟨Z1083,(R Z5326 u127 127),Z1083,Z1083⟩,⟨Z1876,Z6332,Z1876,Z1876⟩,⟨(R u118 Z2776 118),(R (R Z7364 u16 16) u94 94),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z396,Z4742,Z396,Z396⟩,⟨Z1190,Z5460,Z1190,Z1190⟩,⟨Z2064,(R Z6796 u92 92),Z2064,Z2064⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7533 u94 94),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4870,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1321,(R (R Z5624 u90 90) u127 127),Z1321,Z1321⟩,⟨(R u107 Z2270 107),Z6959,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3506,(R Z7784 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5194,Z991,Z991⟩,⟨(R u96 Z1659 96),Z6050,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2604 113),Z7215,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z4400,Z309,Z309⟩,⟨Z1109,(R Z5347 u90 90),Z1109,Z1109⟩,⟨(R u109 Z1931 109),Z6426,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2820,(R Z7414 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z455,(R Z4783 u127 127),Z455,Z455⟩,⟨Z1213,(R Z5505 u127 127),Z1213,Z1213⟩,⟨Z2098,Z6833,Z2098,Z2098⟩,⟨Z3237,(R (R Z7588 u92 92) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4921,Z750,Z750⟩,⟨Z1398,Z5658,Z1398,Z1398⟩,⟨(R u109 Z2322 109),Z6977,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3574⟩⟩,⟨⟨⟨Z165,(R Z4000 u90 90),Z165,Z165⟩,⟨Z1007,Z5223,Z1007,Z1007⟩,⟨Z1755,Z6148,Z1755,Z1755⟩,⟨Z2660,(R Z7293 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z351,Z4520,Z351,Z351⟩,⟨Z1154,Z5392,Z1154,Z1154⟩,⟨Z2002,(R Z6552 u92 92),Z2002,Z2002⟩,⟨(R Z2863 u54 54),(R (R Z7444 u92 92) u94 94),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R u107 Z545 107),Z4807,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1242 96),(R Z5541 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2202 u110 110),Z6872,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3373,(R Z7653 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z814 78),Z4946,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1467,Z5721,Z1467,Z1467⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7042,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z930 u81 81) u90 90),(R Z4983 u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R (R Z1540 u14 14) u32 32),(R Z5813 u127 127),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u113 Z2512 113),Z7112,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1044,Z5288,Z1044,Z1044⟩,⟨Z1849,Z6296,Z1849,Z1849⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7326 u16 16),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z382,(R Z4672 u127 127),Z382,Z382⟩,⟨Z1178,(R Z5437 u90 90),Z1178,Z1178⟩,⟨Z2052,(R (R Z6769 u16 16) u92 92),Z2052,Z2052⟩,⟨(R u126 Z2978 126),Z7501,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4837 u90 90) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1309,(R Z5593 u90 90),Z1309,Z1309⟩,⟨(R u107 Z2237 107),(R Z6936 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3465,(R (R Z7736 u92 92) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5031,Z971,Z971⟩,⟨(R Z1594 u32 32),Z5970,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7173 u16 16),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u78 Z282 78),Z4300,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1091 u81 81),Z5332,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1884,Z6356,Z1884,Z1884⟩,⟨(R u118 Z2783 118),(R Z7374 u16 16),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z400,Z4746,Z400,Z400⟩,⟨Z1194,Z5476,Z1194,Z1194⟩,⟨Z2068,Z6806,Z2068,Z2068⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7552,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u78 Z702 78),Z4876,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1325,(R (R Z5631 u90 90) u127 127),Z1325,Z1325⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6963,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z5203,Z995,Z995⟩,⟨(R (R u96 (R Z1675 u94 94) 96) u128 128),(R Z6066 u94 94),(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R u96 (R Z1675 u94 94) 96) u128 128)⟩,⟨(R u113 Z2614 113),(R Z7228 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,(R Z4428 u90 90),Z328,Z328⟩,⟨(R u118 Z1128 118),Z5358,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1967 u54 54),Z6440,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R Z2835 u127 127),Z7420,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4787,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1223 u32 32),(R Z5513 u90 90),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6843 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u60 60) u62 62) 64),(R Z7599 u94 94),(R u64 (R (R (R Z3290 u32 32) u60 60) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u60 60) u62 62) 64)⟩⟩,⟨⟨Z767,Z4928,Z767,Z767⟩,⟨(R Z1409 u92 92),Z5681,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6992 u92 92) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3582⟩⟩,⟨⟨⟨Z175,Z4024,Z175,Z175⟩,⟨Z1016,(R Z5236 u90 90),Z1016,Z1016⟩,⟨Z1774,Z6182,Z1774,Z1774⟩,⟨Z2664,(R (R Z7297 u16 16) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z356,Z4536,Z356,Z356⟩,⟨Z1158,Z5399,Z1158,Z1158⟩,⟨Z2018,(R Z6590 u94 94),Z2018,Z2018⟩,⟨(R u118 Z2878 118),(R Z7450 u92 92),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4813 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1247 96),Z5559,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u43 Z2212 43),Z6902,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3393,(R Z7658 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u96 (R u78 Z819 78) 96),Z4952,(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨Z1477,Z5734,Z1477,Z1477⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z7057 u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3660,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z4960,Z883,Z883⟩,⟨Z1503,(R Z5746 u127 127),Z1503,Z1503⟩,⟨(R u49 Z2492 49),(R Z7065 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z187,Z4068,Z187,Z187⟩,⟨Z1025,(R Z5242 u90 90),Z1025,Z1025⟩,⟨Z1782,(R Z6236 u16 16),Z1782,Z1782⟩,⟨Z2670,(R Z7307 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z365,Z4600,Z365,Z365⟩,⟨Z1163,(R Z5411 u127 127),Z1163,Z1163⟩,⟨Z2032,Z6716,Z2032,Z2032⟩,⟨Z2893,(R Z7456 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z565,Z4821,Z565,Z565⟩,⟨Z1276,Z5566,Z1276,Z1276⟩,⟨(R u43 Z2225 43),Z6910,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3415,(R Z7695 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4998,Z936,Z936⟩,⟨Z1572,(R Z5827 u127 127),Z1572,Z1572⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7131 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,(R Z5314 u90 90),Z1065,Z1065⟩,⟨Z1859,(R Z6310 u92 92),Z1859,Z1859⟩,⟨(R u126 (R u118 Z2762 118) 126),(R Z7340 u16 16),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z387,(R Z4708 u127 127),Z387,Z387⟩,⟨Z1183,Z5448,Z1183,Z1183⟩,⟨Z2057,Z6781,Z2057,Z2057⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7510,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4848 u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1314,(R Z5603 u90 90),Z1314,Z1314⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,⟨Z3493,(R Z7770 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z983 u81 81),(R Z5041 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1604 96),(R Z5994 u94 94),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2558 113),Z7189,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4351,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1097,(R Z5339 u127 127),Z1097,Z1097⟩,⟨Z1889,Z6404,Z1889,Z1889⟩,⟨Z2807,(R Z7402 u94 94),Z2807,Z2807⟩⟩,⟨⟨Z406,Z4770,Z406,Z406⟩,⟨Z1200,Z5489,Z1200,Z1200⟩,⟨Z2081,(R Z6819 u92 92),Z2081,Z2081⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7571,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4885,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1362,(R Z5639 u90 90),Z1362,Z1362⟩,⟨(R u45 Z2308 45),Z6969,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1000,Z5211,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6112,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2647,Z7246,Z2647,Z2647⟩⟩,⟨⟨Z335,(R (R Z4468 u90 90) u127 127),Z335,Z335⟩,⟨(R u118 Z1140 118),(R Z5372 u127 127),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1979 118),Z6470,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u64 Z2845 64),Z7429,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4794,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 Z1232 96),(R (R Z5520 u90 90) u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2155,(R Z6851 u94 94),Z2155,Z2155⟩,⟨Z3322,Z7607,Z3322,Z3322⟩⟩,⟨⟨Z776,Z4937,Z776,Z776⟩,⟨Z1421,Z5694,Z1421,Z1421⟩,⟨(R u45 Z2334 45),(R Z7003 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R Z4966 u90 90),Z905,Z905⟩,⟨Z1510,Z5791,Z1510,Z1510⟩,⟨(R u49 Z2499 49),Z7079,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z4096,Z191,Z191⟩,⟨Z1034,Z5253,Z1034,Z1034⟩,⟨(R u107 Z1818 107),(R Z6248 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2674 124),(R Z7315 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4628,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1167,Z5425,Z1167,Z1167⟩,⟨Z2044,Z6723,Z2044,Z2044⟩,⟨(R u113 Z2937 113),Z7465,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z589,(R Z4827 u90 90),Z589,Z589⟩,⟨Z1293,Z5573,Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R Z6920 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3436,(R Z7702 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,(R Z5011 u127 127),Z959,Z959⟩,⟨Z1586,Z5843,Z1586,Z1586⟩,⟨(R u49 Z2526 49),(R Z7139 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4236,Z247,Z247⟩,⟨Z1076,Z5321,Z1076,Z1076⟩,⟨Z1869,Z6318,Z1869,Z1869⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z393,Z4736,Z393,Z393⟩,⟨Z1187,Z5455,Z1187,Z1187⟩,⟨Z2061,Z6787,Z2061,Z2061⟩,⟨(R u124 Z3080 124),(R Z7526 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4858 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1318,(R Z5618 u90 90),Z1318,Z1318⟩,⟨(R u43 Z2247 43),(R Z6949 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3500,(R Z7777 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z5047,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1612,Z6032,Z1612,Z1612⟩,⟨(R u49 Z2588 49),Z7195,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z4380,Z302,Z302⟩,⟨Z1103,(R Z5344 u90 90),Z1103,Z1103⟩,⟨(R u109 Z1918 109),(R Z6416 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2812,Z7411,Z2812,Z2812⟩⟩,⟨⟨(R u65 Z440 65),Z4778,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1207,(R Z5498 u127 127),Z1207,Z1207⟩,⟨Z2087,Z6824,Z2087,Z2087⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),Z7576,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4894,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1383,(R (R Z5649 u90 90) u127 127),Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z6974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3557⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,⟨Z1004,Z5218,Z1004,Z1004⟩,⟨Z1742,Z6124,Z1742,Z1742⟩,⟨(R Z2653 u60 60),(R Z7255 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z348,Z4496,Z348,Z348⟩,⟨Z1150,Z5386,Z1150,Z1150⟩,⟨(R u118 Z1988 118),(R (R Z6534 u92 92) u94 94),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u64 Z2857 64),Z7438,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4801,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u96 Z1238 96),(R Z5531 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2178,Z6863,Z2178,Z2178⟩,⟨Z3351,(R Z7646 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z807 78),Z4941,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5704 u127 127),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7011,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4975,Z921,Z921⟩,⟨(R Z1516 u94 94),Z5803,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2508 113),(R Z7098 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4107,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1039 u92 92),(R Z5267 u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1830 107),(R (R Z6260 u16 16) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2694 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4652,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1175,(R Z5432 u90 90),Z1175,Z1175⟩,⟨Z2049,Z6742,Z2049,Z2049⟩,⟨(R Z2970 u60 60),(R Z7492 u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z609,(R Z4832 u90 90),Z609,Z609⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5583 u127 127),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2234 107),Z6933,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3462,Z7718,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,Z5025,Z968,Z968⟩,⟨Z1590,(R Z5859 u127 127),Z1590,Z1590⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7149,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z272 u14 14),Z4260,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1084,(R Z5327 u90 90),Z1084,Z1084⟩,⟨Z1877,Z6338,Z1877,Z1877⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (R Z7365 u16 16) u94 94),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z397,Z4743,Z397,Z397⟩,⟨Z1191,(R Z5463 u127 127),Z1191,Z1191⟩,⟨Z2065,(R Z6797 u94 94),Z2065,Z2065⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7534 u94 94),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4871,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1322,(R Z5626 u90 90),Z1322,Z1322⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6960,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3512,(R Z7788 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z5195 u90 90),Z992,Z992⟩,⟨(R u96 (R (R Z1672 u92 92) u94 94) 96),Z6052,(R u96 (R (R Z1672 u92 92) u94 94) 96),(R u96 (R (R Z1672 u92 92) u94 94) 96)⟩,⟨(R u113 Z2605 113),(R Z7218 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z4404,Z310,Z310⟩,⟨Z1112,(R Z5348 u90 90),Z1112,Z1112⟩,⟨Z1939,Z6428,Z1939,Z1939⟩,⟨Z2823,Z7415,Z2823,Z2823⟩⟩,⟨⟨Z459,Z4784,Z459,Z459⟩,⟨Z1217,(R Z5509 u90 90),Z1217,Z1217⟩,⟨Z2099,(R (R Z6839 u92 92) u94 94),Z2099,Z2099⟩,⟨(R u64 Z3272 64),(R Z7589 u92 92),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z752,Z4922,Z752,Z752⟩,⟨Z1400,Z5659,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6979,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3575⟩⟩,⟨⟨⟨Z166,Z4004,Z166,Z166⟩,⟨Z1008,Z5224,Z1008,Z1008⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨Z2661,(R Z7294 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z352,Z4524,Z352,Z352⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨Z2006,(R Z6570 u94 94),Z2006,Z2006⟩,⟨(R u118 Z2867 118),(R Z7445 u92 92),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u107 Z547 107),Z4808,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1243,Z5553,Z1243,Z1243⟩,⟨(R Z2203 u110 110),(R Z6892 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3378,(R Z7654 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u96 (R u78 Z815 78) 96),Z4947,(R u96 (R u78 Z815 78) 96),(R u96 (R u78 Z815 78) 96)⟩,⟨Z1468,(R Z5724 u127 127),Z1468,Z1468⟩,⟨Z2435,(R Z7044 u94 94),Z2435,Z2435⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3719,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z931 u81 81) u90 90),(R Z4985 u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1541 u32 32) u62 62),Z5818,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u113 Z2513 113),Z7115,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4200,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1057,(R Z5291 u127 127),Z1057,Z1057⟩,⟨Z1850,Z6298,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7327 u16 16),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z383,Z4676,Z383,Z383⟩,⟨Z1179,(R Z5438 u90 90),Z1179,Z1179⟩,⟨Z2053,(R (R Z6770 u16 16) u94 94),Z2053,Z2053⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7502 u92 92),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4838,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1310,(R Z5594 u90 90),Z1310,Z1310⟩,⟨(R u107 Z2238 107),(R Z6937 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3467,(R (R Z7738 u92 92) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,Z5032,Z979,Z979⟩,⟨(R u96 Z1599 96),Z5972,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7177 u16 16),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4312 u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1093 u81 81),Z5333,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1885,(R Z6364 u92 92),Z1885,Z1885⟩,⟨Z2787,(R Z7377 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z402,Z4747,Z402,Z402⟩,⟨Z1195,Z5477,Z1195,Z1195⟩,⟨Z2069,(R Z6809 u94 94),Z2069,Z2069⟩,⟨Z3105,Z7567,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z708 78),Z4877,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1326,(R Z5633 u90 90),Z1326,Z1326⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6964,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,Z5204,Z996,Z996⟩,⟨(R (R u96 (R Z1676 u92 92) 96) u128 128),(R Z6068 u94 94),(R (R u96 (R Z1676 u92 92) 96) u128 128),(R (R u96 (R Z1676 u92 92) 96) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7229 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,(R Z4444 u90 90),Z330,Z330⟩,⟨(R u118 Z1131 118),Z5359,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1969 u54 54),Z6442,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R Z2837 u127 127),(R Z7424 u92 92),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4790,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1224,(R Z5514 u90 90),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6846 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3317,(R Z7600 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z772,Z4929,Z772,Z772⟩,⟨(R Z1410 u92 92),Z5683,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2327 109),(R Z6993 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3585⟩⟩,⟨⟨⟨Z176,Z4032,Z176,Z176⟩,⟨Z1018,(R Z5238 u90 90),Z1018,Z1018⟩,⟨Z1778,(R Z6196 u92 92),Z1778,Z1778⟩,⟨(R u124 Z2665 124),(R (R Z7298 u16 16) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z357,Z4540,Z357,Z357⟩,⟨Z1159,(R Z5402 u127 127),Z1159,Z1159⟩,⟨Z2020,(R Z6592 u94 94),Z2020,Z2020⟩,⟨(R u118 Z2879 118),(R Z7451 u92 92),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4814,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1250,Z5560,Z1250,Z1250⟩,⟨(R u43 Z2214 43),Z6904,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3395,Z7661,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4953 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1483,(R Z5737 u127 127),Z1483,Z1483⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R Z7058 u16 16) u92 92),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28016 ok28016)
