import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s20653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021520621748288) (lf 57349) (lf 57349)) (node (lf 97318524477583) (lf 7379562415175108132908) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777875) (lf 9445561702846107680776) (lf 1777875) (lf 1777875)) (lf 8658034753)) (node (node (lf 1679499) (lf 94566053412888) (lf 1679499) (lf 1679499)) (node (lf 828762948696850582) (lf 1144030862041055284) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942187) (lf 1098979471933243412) (lf 942187) (lf 942187)) (lf 3211577)) (node (node (lf 794689) (lf 123153624596504) (lf 794689) (lf 794689)) (node (lf 35738356228145) (lf 1008911877969543232) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906726059) (lf 7674728333653995716650) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 101716168319113) (lf 8265096195010743402526) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802504266) (lf 950357389318963242) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 134706416615636) (lf 9445831951809099235396) (lf 134706416615636) (lf 134706416615636)) (lf 1008913529518686238))) (node (node (node (lf 1597575) (lf 954876383787122766) (lf 1597575) (lf 1597575)) (node (lf 4362477613) (lf 9371900847131911159852) (lf 4362477613) (lf 4362477613)) (node (lf 8120901717) (lf 9445831918823750402056) (lf 8120901717) (lf 8120901717)) (lf 3482023)) (node (node (lf 927837191354310794) (lf 8053489688) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 66524279119913) (lf 9371864823832450269238) (lf 66524279119913) (lf 66524279119913)) (node (lf 1597603) (lf 9445498667844487168036) (lf 1597603) (lf 1597603)) (lf 3178821)) (node (node (lf 1026915284316102818) (lf 7527046288075924013086) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 1008922872817385556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 9002839867066505691184) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 90068884532267569981440010) (lf 774711502937882664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8191291231262545068174) (lf 1004410480854859824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 70926621024313) (lf 927848737165393964))) (node (node (node (lf 1613957) (lf 756691601501437976) (lf 1613957) (lf 1613957)) (node (lf 133603213598867) (lf 1008906378532012084) (lf 133603213598867) (lf 133603213598867)) (node (lf 1007691) (lf 801730896981164052) (lf 1007691) (lf 1007691)) (lf 3195173)) (node (node (lf 83418980840614172431630340) (lf 927843783054671896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 7600959380553625829434) (lf 34638576050203) (lf 34638576050203)) (node (lf 16443547845) (lf 8560118002699601379364) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 1008893184392462366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 122606552645652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944113) (lf 828760192132251698) (lf 7449944113) (lf 7449944113)) (lf 94568939094040)) (node (node (lf 11611234469) (lf 1008898683830009896) (lf 11611234469) (lf 11611234469)) (node (lf 794705) (lf 1153051261139943532) (lf 794705) (lf 794705)) (lf 14020102025499227619436) (lf 10939760692))) (node (node (node (lf 109960357789828) (lf 92362466721816) (lf 109960357789828) (lf 109960357789828)) (node (lf 11363716797751741530148) (lf 1144019866924613684) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 778271) (lf 801737494051029012) (lf 778271) (lf 778271)) (lf 3359023)) (node (node (lf 84628054252196339615170568) (lf 109959216431128) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956091) (lf 7822320312737077985344) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108541542600) (lf 9445525690541763067942) (lf 128108541542600) (lf 128108541542600)) (lf 3318163)) (node (node (lf 31339370061833) (lf 9371783745845017919518) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 1004403882979688484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577896691) (lf 8707908139066776682552) (lf 16577896691) (lf 16577896691)) (lf 123158389325848)) (node (node (lf 26941189349391) (lf 1144008871808237612) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632900) (lf 6494019600652427411464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70927023841401) (lf 954870335869190202)))) (node (node (node (node (lf 155655) (lf 1008916280780783688) (lf 155655) (lf 155655)) (node (lf 131403384971431) (lf 8265006130714777223212) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777815) (lf 8781532959386884407304) (lf 1777815) (lf 1777815)) (lf 17249059040)) (node (node (lf 112161729888388) (lf 864786790262095896) (lf 112161729888388) (lf 112161729888388)) (node (lf 1107986125593821334) (lf 139646433427508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 1153035862406725652) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 1351843) (lf 139646433460248) (lf 1351843) (lf 1351843)) (node (lf 8657575999) (lf 1144019866925105216) (lf 8657575999) (lf 8657575999)) (node (lf 16846250155) (lf 9003074050948594499626) (lf 16846250155) (lf 16846250155)) (lf 3195253)) (node (node (lf 128105521225897) (lf 1008893186003435550) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906480331) (lf 950373881993625642) (lf 15906480331) (lf 15906480331)) (node (lf 8523817079) (lf 9445795942803289505896) (lf 8523817079) (lf 8523817079)) (lf 107212987924510))) (node (node (node (lf 1335443) (lf 1008922877850550356) (lf 1335443) (lf 1335443)) (node (lf 106114751783081) (lf 1144008871808794668) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510288921) (lf 8707655914397899292686) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 401423) (lf 864791188308672536) (lf 401423) (lf 401423)) (node (lf 66524279021593) (lf 9371900852629469298742) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 7231916400593078714404) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 1368103) (lf 774706005379743774) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 1144030862041382996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140203773485231) (lf 1071953475719905328) (lf 140203773485231) (lf 140203773485231)) (lf 3473789)) (node (node (lf 8633913990596238000266) (lf 783718702192640040) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465229) (lf 950360688390766642) (lf 5436465229) (lf 5436465229)) (lf 113643491687329514818043960) (lf 95668450787374))) (node (node (node (lf 9597689991) (lf 819741997224149016) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376418857106) (lf 918836583665713204) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2056403) (lf 1062939679260966932) (lf 2056403) (lf 2056403)) (lf 3326245)) (node (node (lf 2080579607) (lf 102262903357464) (lf 2080579607) (lf 2080579607)) (node (lf 12550824107) (lf 9371864826031473524794) (lf 12550824107) (lf 12550824107)) (node (lf 7449944167) (lf 9445561718239270469668) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 22542605918217) (lf 6863008537417445982238) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 129757338238996) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726417) (lf 9002839868166017318962) (lf 7315726417) (lf 7315726417)) (lf 13086654488)) (node (node (lf 11879686309) (lf 1144006672785571880) (lf 11879686309) (lf 11879686309)) (node (lf 123709085556937) (lf 7674485120582419595272) (lf 123709085556937) (lf 123709085556937)) (lf 14020102025498824900700) (lf 878307492667850806))) (node (node (node (lf 109962438189188) (lf 92367030124568) (lf 109962438189188) (lf 109962438189188)) (node (lf 34638441930803) (lf 109959484866612) (lf 34638441930803) (lf 34638441930803)) (node (lf 1826975) (lf 1044931877552914452) (lf 1826975) (lf 1826975)) (lf 3227955)) (node (node (lf 86441664369572064459407374) (lf 112158239719448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 7822338327135587500096) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108541313192) (lf 792726997066711082) (lf 128108541313192) (lf 128108541313192)) (lf 3490145)) (node (node (lf 97318121824421) (lf 8265006123018195828766) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 1044957720103157796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846315699) (lf 9445795916415010439224) (lf 16846315699) (lf 16846315699)) (lf 13087211544)) (node (node (lf 61026184060967) (lf 7600878308063751618604) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098997070630109380) (lf 6789194527430081380360) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8658083961) (lf 107214866972730)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927853686511222860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071953480082866342) (lf 9371846803936382615596) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 2023647) (lf 8707800026287440527368) (lf 2023647) (lf 2023647)) (lf 17248813248)) (node (node (lf 5301854223) (lf 100059182432280) (lf 5301854223) (lf 5301854223)) (node (lf 31339772813337) (lf 7379562420672666271798) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 6272640672762163413028) (lf 1925351) (lf 1925351)) (lf 3162431)) (node (node (lf 1351717) (lf 8264898036627138740254) (lf 1351717) (lf 1351717)) (node (lf 17248559281) (lf 1144024264971616328) (lf 17248559281) (lf 17248559281)) (node (lf 8389500973) (lf 801737494856351792) (lf 8389500973) (lf 8389500973)) (lf 3408249)) (node (node (lf 8560081976655523119240) (lf 1144001175227400222) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062963875027697860) (lf 1062972119015325738) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8523800631) (lf 900827139132686376))) (node (node (node (lf 2483101701) (lf 123156242038880) (lf 2483101701) (lf 2483101701)) (node (lf 105564995944616) (lf 1008901982096457774) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101272277) (lf 9003056021156922195982) (lf 15101272277) (lf 15101272277)) (lf 3375385)) (node (node (lf 1225023082331226120) (lf 954863182198259736) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 94300641436780481642561560) (lf 100063880609846) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6778560549) (lf 9445525689442251440164) (lf 6778560549) (lf 6778560549)) (lf 3457353)) (node (node (lf 88859811084653856798556166) (lf 8264925058224903012382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 139646433460344) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144045712696983726) (lf 8707746005082144538672) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3383707)) (node (node (lf 59926672416811) (lf 819747499211669544) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223439) (lf 1062965522885083192) (lf 6510223439) (lf 6510223439)) (lf 8523849851) (lf 105564055535668))) (node (node (node (lf 11208351879) (lf 918821190502694936) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 102262903357492) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321741) (lf 792726996127137812) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 12282159251) (lf 927847081589604376) (lf 12282159251) (lf 12282159251)) (node (lf 137451504287914) (lf 9371900854828492554298) (lf 137451504287914) (lf 137451504287914)) (node (lf 15638257863) (lf 8560172045895129923620) (lf 15638257863) (lf 15638257863)) (lf 3539285)) (node (node (lf 57728185999399) (lf 819742001653530654) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 1004393987374891044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047094321) (lf 9445795913116475555890) (lf 7047094321) (lf 7047094321)) (lf 105564055535640)) (node (node (lf 15906250925) (lf 864785690750517292) (lf 15906250925) (lf 15906250925)) (node (lf 123159329734856) (lf 1152996279987634184) (lf 123159329734856) (lf 123159329734856)) (lf 115457138711704186097745982) (lf 1008913531129298998))) (node (node (node (lf 5033517067) (lf 819749693805658136) (lf 5033517067) (lf 5033517067)) (node (lf 93694038668630720082395158) (lf 112158508154932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 141302345441489) (lf 828760191729549332) (lf 141302345441489) (lf 141302345441489)) (lf 3506485)) (node (node (lf 253977) (lf 113257751363608) (lf 253977) (lf 253977)) (node (lf 69823216705567) (lf 7822347334334842257472) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315742795) (lf 8707664936990316838954) (lf 7315742795) (lf 7315742795)) (lf 3309923)) (node (node (lf 97318121824393) (lf 7600959365160463040542) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 1098994318561935396) (lf 13893214411) (lf 13893214411)) (node (lf 66528305913909) (lf 1062977062656868414) (lf 66528305913909) (lf 66528305913909)) (lf 107212987334686)) (node (node (lf 61027123585067) (lf 9371765739143089799212) (lf 61027123585067) (lf 61027123585067)) (node (lf 778329) (lf 8707655911099364409352) (lf 778329) (lf 778329)) (lf 8658083905) (lf 954870336271843392)))) (node (node (node (node (lf 1335429) (lf 1008918479804039244) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 927836089292013612) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002143725928598) (lf 8707908112678497615880) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3252619)) (node (node (lf 113811198828687) (lf 112155286732824) (lf 113811198828687) (lf 113811198828687)) (node (lf 66524279136281) (lf 9371810780636921724982) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 6567806592340562624548) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 88255274378863047984037892) (lf 774706000816341022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9371900864724097204300) (lf 1614019) (lf 1614019)) (node (lf 130307833233580) (lf 828759092620623920) (lf 130307833233580) (lf 130307833233580)) (lf 3506553)) (node (node (lf 32438747504683) (lf 6715389554328785485864) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 1153044111562899498) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114783927) (lf 107213658980392))) (node (node (node (lf 1122437) (lf 1144037461594194016) (lf 1122437) (lf 1122437)) (node (lf 92487031319406406334308386) (lf 1144009971320422446) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 761931) (lf 9003083042754686468110) (lf 761931) (lf 761931)) (lf 3522841)) (node (node (lf 115460667523219) (lf 1144014369366392856) (lf 115460667523219) (lf 115460667523219)) (node (lf 12416630952) (lf 7527136375461634375738) (lf 12416630952) (lf 12416630952)) (node (lf 15638241445) (lf 9002812838871671652388) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 127005875298439) (lf 900806791724957726) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 936823495659749384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976937) (lf 9003056039848619868208) (lf 7449976937) (lf 7449976937)) (lf 3506559)) (node (node (lf 1351139265060642852) (lf 918826691014000680) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 6510223437) (lf 1153044112502423608) (lf 6510223437) (lf 6510223437)) (lf 17114816747) (lf 123156241842228))) (node (node (node (lf 4899151881) (lf 86869471903768) (lf 4899151881) (lf 4899151881)) (node (lf 31339638464533) (lf 954868679756480564) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 1044928579017981972) (lf 8389369933) (lf 8389369933)) (lf 3260715)) (node (node (lf 1677893641) (lf 105561438289944) (lf 1677893641) (lf 1677893641)) (node (lf 12886425772) (lf 102262903865402) (lf 12886425772) (lf 12886425772)) (node (lf 8121032777) (lf 9003074047650059616292) (lf 8121032777) (lf 8121032777)) (lf 3490135)) (node (node (lf 57727649128485) (lf 7822257243650597011486) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 1004399484933111844) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577380159482652917808) (lf 1098979471933292600) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 112163272884248)) (node (node (lf 1941677) (lf 954857684640104492) (lf 1941677) (lf 1941677)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (lf 1153061709118554334) (lf 878307492936286266))) (node (node (node (lf 11476787339) (lf 918828887084204056) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 113258019799092) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668560) (lf 1153019369732063252) (lf 140752589668560) (lf 140752589668560)) (lf 3424567)) (node (node (lf 794655) (lf 116556286296088) (lf 794655) (lf 794655)) (node (lf 96111964126363120197550110) (lf 954868682172563520) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181262891) (lf 8707691958588081111082) (lf 7181262891) (lf 7181262891)) (lf 3285391)) (node (node (lf 128104447402121) (lf 918821193455861790) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 1004403883113906214) (lf 59928551710789) (lf 59928551710789)) (node (lf 134706416615636) (lf 1153051255569743934) (lf 134706416615636) (lf 134706416615636)) (lf 900827138461597726)) (node (node (lf 91277957943850287122169870) (lf 7822257251347178405932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 974919) (lf 828737102388068360) (lf 974919) (lf 974919)) (lf 8658067553) (lf 107215269593152))))) (node (node (node (node (node (lf 90117) (lf 918844288233209928) (lf 90117) (lf 90117)) (node (lf 131403519221927) (lf 7527136367765052981292) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827033) (lf 882780298319216648) (lf 1827033) (lf 1827033)) (lf 70926620958785)) (node (node (lf 1417349) (lf 94566321848344) (lf 1417349) (lf 1417349)) (node (lf 1107986675685277862) (lf 123153356161076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 876611) (lf 1153022668266995732) (lf 876611) (lf 876611)) (lf 3277113)) (node (node (lf 303139) (lf 1144037459110920216) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 9371954901322555981888) (lf 4362592313) (lf 4362592313)) (node (lf 16846282987) (lf 8560172049193664806954) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 128105521160357) (lf 954849990474891294) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504260) (lf 950360687853895722) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16443539668) (lf 8707908152260916215888) (lf 16443539668) (lf 16443539668)) (lf 89620801847326))) (node (node (node (lf 1204363) (lf 1008919579315667022) (lf 1204363) (lf 1204363)) (node (lf 401453) (lf 1008900882584829996) (lf 401453) (lf 401453)) (node (lf 5973385241) (lf 1098956382188765198) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 927837191354310790) (lf 8321925144) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 66524279119897) (lf 8265096208204882935862) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 6567833613938326896676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 7600833264370896437278) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 1008922873085821012) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523735119) (lf 9445561724836340236336) (lf 8523735119) (lf 8523735119)) (lf 3391869)) (node (node (lf 6862972516324592599178) (lf 774711503206318120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 1044957720908464176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955258445950943320) (lf 1008900885470511148))) (node (node (node (lf 13221798021) (lf 774706000279355416) (lf 13221798021) (lf 13221798021)) (node (lf 837769598262853778) (lf 100063611633716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608356753915930) (lf 828752495148040212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227941)) (node (node (lf 10182981059645083369476) (lf 954865381221548056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67624193450027) (lf 7822338323837052616762) (lf 67624193450027) (lf 67624193450027)) (node (lf 16443547813) (lf 8707691955289546227748) (lf 16443547813) (lf 16443547813)) (lf 3490127)) (node (node (lf 1384489) (lf 86869472083998) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 116009885581332) (lf 1646665) (lf 1646665)) (node (lf 8657952817) (lf 7674674294856513683506) (lf 8657952817) (lf 8657952817)) (lf 94562496643096)) (node (node (lf 1417387) (lf 9371954888128416448552) (lf 1417387) (lf 1417387)) (node (lf 114912858317001) (lf 1153051261945249900) (lf 114912858317001) (lf 114912858317001)) (lf 14020102025499227619420) (lf 13087244340))) (node (node (node (lf 900812293645844612) (lf 864783491727163416) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741530132) (lf 954873077803057204) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843423) (lf 828759092217905172) (lf 1843423) (lf 1843423)) (lf 3522863)) (node (node (lf 3959676955) (lf 109959484866584) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 900825486644019264) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108541542568) (lf 9445795906519405789222) (lf 128108541542568) (lf 128108541542568)) (lf 3408225)) (node (node (lf 57728186064937) (lf 7379562407478526738462) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 1004410480049553444) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846332147) (lf 9003056044246666379320) (lf 16846332147) (lf 16846332147)) (lf 8053350424)) (node (node (lf 61026184060971) (lf 7084369473998944649260) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762089264516544363790356) (lf 7231889363602151653384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8658083965) (lf 1008908582051905594)))) (node (node (node (node (lf 155659) (lf 109964249989192) (lf 155659) (lf 155659)) (node (lf 131403384971407) (lf 864785694508711980) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728711) (lf 9002893888271801679880) (lf 1728711) (lf 1728711)) (lf 17249059008)) (node (node (lf 1171471) (lf 1008901980485435416) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 139646433460276) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1099008059235991572) (lf 1990885) (lf 1990885)) (lf 3440955)) (node (node (lf 1368227) (lf 6346436652957855711262) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568816) (lf 7600977402648716738632) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15772246187) (lf 9445795908718429044778) (lf 15772246187) (lf 15772246187)) (lf 3277173)) (node (node (lf 128105521160329) (lf 1008893186271871006) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432133) (lf 1004417077522071594) (lf 14027432133) (lf 14027432133)) (node (lf 8121147495) (lf 9003083092232709718120) (lf 8121147495) (lf 8121147495)) (lf 1144021518340046878))) (node (node (node (lf 1597587) (lf 116561319755860) (lf 1597587) (lf 1597587)) (node (lf 864788446912544936) (lf 1144008871808827436) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120901705) (lf 9445534684546878291982) (lf 8120901705) (lf 8120901705)) (lf 3490065)) (node (node (lf 401417) (lf 900819985864507416) (lf 401417) (lf 401417)) (node (lf 94298575369917379513745432) (lf 1008906380142968886) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 7315693605) (lf 8560081973902582349860) (lf 7315693605) (lf 7315693605)) (lf 3375433)) (node (node (lf 30239724216359) (lf 774706005648179230) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 123153624793184) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203773452463) (lf 1098975073886781488) (lf 140203773452463) (lf 140203773452463)) (lf 3506557)) (node (node (lf 8633913991695749628042) (lf 864783491727261736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465225) (lf 1098994319501459506) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445145505848) (lf 100066497314868))) (node (node (node (lf 10134560903) (lf 837756396002066456) (lf 10134560903) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 954865381221548084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2056395) (lf 1098968476816801812) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 3691192343) (lf 1144016568389681176) (lf 3691192343) (lf 3691192343)) (node (lf 16845856947) (lf 8265096210403906191418) (lf 16845856947) (lf 16845856947)) (node (lf 7047274535) (lf 1062939679261179940) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 57727112241189) (lf 7084369466302363254814) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 134148203995156) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726385) (lf 9445561725935851864114) (lf 7315726385) (lf 7315726385)) (lf 107214597963800)) (node (node (lf 11879686309) (lf 783720896652492844) (lf 11879686309) (lf 11879686309)) (node (lf 114912791199944) (lf 738665108095533064) (lf 114912791199944) (lf 114912791199944)) (lf 2089087) (lf 900827140072210486))) (node (node (node (lf 1138699) (lf 92367298560024) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 1144024264971190324) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 1062946276330831892) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 14899470486) (lf 112158508154904) (lf 14899470486) (lf 14899470486)) (node (lf 69823216705591) (lf 918839885153534016) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108407095464) (lf 9002803834970951778346) (lf 128108407095464) (lf 128108407095464)) (lf 3514795)) (node (node (lf 92919941079177) (lf 864777997927317534) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 1062965521542905892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007157) (lf 9445831945212029468728) (lf 2007157) (lf 2007157)) (lf 10939760664)) (node (node (lf 34637770743847) (lf 8264961094718503436332) (lf 34637770743847) (lf 34637770743847)) (node (lf 118761551708356) (lf 792708305369038856) (lf 118761551708356) (lf 118761551708356)) (lf 70927023808609) (lf 900827140743299136)))) (node (node (node (node (lf 1106053) (lf 954875282128011340) (lf 1106053) (lf 1106053)) (node (lf 1071953480082866318) (lf 8265060173910305767468) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 2023623) (lf 8781587002582412951560) (lf 2023623) (lf 2023623)) (lf 3162371)) (node (node (lf 5301985295) (lf 102258474123288) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 7822284278442500816950) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 6494001601647080685604) (lf 1990887) (lf 1990887)) (lf 3244351)) (node (node (lf 29140078370853) (lf 756691606870229022) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 8265069198701746569292) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315497005) (lf 8707664940288851722288) (lf 7315497005) (lf 7315497005)) (lf 3424633)) (node (node (lf 8560118005452542083208) (lf 1144001175227432990) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465414) (lf 1071972721200316458) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986798647) (lf 927848736896958504))) (node (node (node (lf 2483200005) (lf 123158389522528) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1008901982364893230) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 8781713106670514438158) (lf 14564368585) (lf 14564368585)) (lf 3408153)) (node (node (lf 1204243) (lf 1008906378532012056) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 1144014369366933558) (lf 106115288719529) (lf 106115288719529)) (node (lf 15906709733) (lf 6789203550022498926628) (lf 15906709733) (lf 15906709733)) (lf 3490121)) (node (node (lf 88859811120682653817520134) (lf 819741997224329246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 950352988990685192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1076488969238724782) (lf 9002893910262034235440) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3408255)) (node (node (lf 59926403964965) (lf 837761897721184296) (lf 59926403964965) (lf 59926403964965)) (node (lf 663631) (lf 1062972119954849848) (lf 663631) (lf 663631)) (lf 8389615675) (lf 107215269134388))) (node (node (node (lf 1122313) (lf 927828389891653656) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 900825483422728244) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389402717) (lf 801734195516096532) (lf 8389402717) (lf 8389402717)) (lf 3162411)) (node (node (lf 10671546503) (lf 954868679756480536) (lf 10671546503) (lf 10671546503)) (node (lf 1581243) (lf 1008908579166224442) (lf 1581243) (lf 1581243)) (node (lf 15638257831) (lf 9002947946860493013028) (lf 15638257831) (lf 15638257831)) (lf 3359063)) (node (node (lf 57727112241161) (lf 819742001921966110) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 950352990869733412) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8657707057) (lf 9445831941913494585394) (lf 8657707057) (lf 8657707057)) (lf 105557613084696)) (node (node (lf 1417381) (lf 900814488306352172) (lf 1417381) (lf 1417381)) (node (lf 696403) (lf 6493992579054663139336) (lf 696403) (lf 696403)) (lf 115457138711701987074490430) (lf 100066497855542))) (node (node (node (lf 1171595) (lf 837764092583575576) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 1144026463994478644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564909264) (lf 936846584397053972) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522869)) (node (node (lf 4362330137) (lf 113258019799064) (lf 4362330137) (lf 4362330137)) (node (lf 69823216672815) (lf 927847084676726848) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315742763) (lf 9002812842170206535722) (lf 7315742763) (lf 7315742763)) (lf 3211625)) (node (node (lf 128104984289447) (lf 900806794946347038) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 1099000915631702052) (lf 15772262603) (lf 15772262603)) (node (lf 68727329169461) (lf 1071984262045827134) (lf 68727329169461) (lf 68727329169461)) (lf 878304192522305566)) (node (node (lf 61026049810447) (lf 7379535393577343860780) (lf 61026049810447) (lf 61026049810447)) (node (lf 974937) (lf 9445525674049088651272) (lf 974937) (lf 974937)) (lf 8658067577) (lf 1008911880586788928)))) (node (node (node (node (lf 1597573) (lf 112163273244748) (lf 1597573) (lf 1597573)) (node (lf 401455) (lf 927836089560449068) (lf 401455) (lf 401455)) (node (lf 1777753) (lf 9003056017858387312648) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 783713206178758790) (lf 113254932578328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953542169) (lf 7822338321638029361206) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925283) (lf 6789167521225479897124) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 88255274414891845003001860) (lf 6715389548831227346974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 1008918475039309900) (lf 1630403) (lf 1630403)) (node (lf 130307833036972) (lf 7231952435987167510576) (lf 130307833036972) (lf 130307833036972)) (lf 3539321)) (node (node (lf 90067113590792198824411146) (lf 7084324435803647606824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967695) (lf 950357389721616432) (lf 131405666967695) (lf 131405666967695)) (lf 16577781943) (lf 92369916493864))) (node (node (node (lf 11074084997) (lf 1144037463741677664) (lf 11074084997) (lf 11074084997)) (node (lf 92487031301390908245950482) (lf 864791188308672564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1007709) (lf 9445831922122285285390) (lf 1007709) (lf 1007709)) (lf 3359007)) (node (node (lf 46732801122323) (lf 864793387331960856) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417576) (lf 7822284280641524072506) (lf 12886417576) (lf 12886417576)) (node (lf 16443613413) (lf 9445534696641506197540) (lf 16443613413) (lf 16443613413)) (lf 3490125)) (node (node (lf 6715398561535624495238) (lf 918821190502875166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 1004417075240370184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8657952877) (lf 9003074054247129382960) (lf 8657952877) (lf 8657952877)) (lf 3539327)) (node (node (lf 11879686315) (lf 927833890268758056) (lf 11879686315) (lf 11879686315)) (node (lf 663629) (lf 1099008059235991635) (lf 663629) (lf 663629)) (lf 17114816699) (lf 123158389325876))) (node (node (node (lf 4899282953) (lf 86869740339224) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864357) (lf 1008911876090232884) (lf 64325255864357) (lf 64325255864357)) (node (lf 794719) (lf 1062942977795899412) (lf 794719) (lf 794719)) (lf 3375405)) (node (node (lf 3825410069) (lf 1144019866924613656) (lf 3825410069) (lf 3825410069)) (node (lf 35738356244535) (lf 1144016568390189114) (lf 35738356244535) (lf 35738356244535)) (node (lf 8121032745) (lf 9445795905419894161444) (lf 8121032745) (lf 8121032745)) (lf 3359067)) (node (node (lf 31338833158153) (lf 8264979101420431556638) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 950357388916310052) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380158383141290032) (lf 1153022668267044920) (lf 13577380158383141290032) (lf 13577380158383141290032)) (lf 113262784528408)) (node (node (lf 1433647) (lf 1008900880973856812) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 9445471630853560107016) (lf 1728659) (lf 1728659)) (lf 1153061708850118878) (lf 900827140340645946))) (node (node (node (lf 13624270987) (lf 927836086473162776) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 1008922871206674484) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 101159230963732) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 532505) (lf 116556554731544) (lf 532505) (lf 532505)) (node (lf 96114251527134608588390430) (lf 954868682440998976) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16040960235) (lf 9002839863767970807850) (lf 16040960235) (lf 16040960235)) (lf 3375473)) (node (node (lf 101716705222821) (lf 918821193724297246) (lf 101716705222821) (lf 101716705222821)) (node (lf 59929625468997) (lf 1044957720237375526) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443654372) (lf 1153055653616320574) (lf 16443654372) (lf 16443654372)) (lf 918841536971112478)) (node (node (lf 97318524510375) (lf 8264979109117012951084) (lf 97318524510375) (lf 97318524510375)) (node (lf 581655) (lf 7674674271766769500168) (lf 581655) (lf 581655)) (lf 8658067521) (lf 105564056027200))))) (node (node (node (node (node (lf 155653) (lf 927851487487967304) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 7600923344060025405484) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777863) (lf 936823494652968968) (lf 1777863) (lf 1777863)) (lf 8657838145)) (node (node (lf 1679493) (lf 1144008871808172056) (lf 1679493) (lf 1679493)) (node (lf 1107986675685277846) (lf 123153624596532) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 106994141370981130044981282) (lf 107756703432724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309881)) (node (node (lf 319523) (lf 8322482200) (lf 319523) (lf 319523)) (node (lf 70922862583865) (lf 105561438748736) (lf 70922862583865) (lf 70922862583865)) (node (lf 16040943819) (lf 9002947950159027896362) (lf 16040943819) (lf 16040943819)) (lf 3506545)) (node (node (lf 128104447385737) (lf 954849990743326750) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432139) (lf 116009885745194) (lf 14027432139) (lf 14027432139)) (node (lf 2023543) (lf 9445831958406169002064) (lf 2023543) (lf 2023543)) (lf 107212987891742))) (node (node (node (lf 1335435) (lf 113262784872526) (lf 1335435) (lf 1335435)) (node (lf 532529) (lf 1008900882853265452) (lf 532529) (lf 532529)) (node (lf 6510288969) (lf 1152999578522517518) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 122889) (lf 139646432870424) (lf 122889) (lf 122889)) (node (lf 66524816023593) (lf 954863184614424630) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 6789194542823244169252) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 1026913085091496068) (lf 7822194193255813709854) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 116556555026516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735087) (lf 1044931877553029168) (lf 8523735087) (lf 8523735087)) (lf 3416479)) (node (node (lf 8633913991695816810658) (lf 9371720700947792756776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 1062972119417978928) (lf 1712209) (lf 1712209)) (lf 113643749955258445950943288) (lf 1008913530458210348))) (node (node (node (lf 2617319431) (lf 783713199668314136) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 100063880069172) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827019) (lf 90164114522132) (lf 1827019) (lf 1827019)) (lf 3260709)) (node (node (lf 10182981059645284720644) (lf 1008908577555300376) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11585104751532957909018) (lf 918836586618650682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369543845) (lf 8781478931584518651940) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 26940786663461) (lf 86869740519454) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 122607358050324) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449747505) (lf 8560118010396182773810) (lf 7449747505) (lf 7449747505)) (lf 107213926793240)) (node (node (lf 15906218155) (lf 92367299215400) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573325) (lf 1153055659186454644) (lf 123709085573325) (lf 123709085573325)) (lf 14020102025499227553884) (lf 878304194132918326))) (node (node (node (lf 900812293645844612) (lf 954855485616750616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741415444) (lf 1008916274136809524) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1827023) (lf 882802288551657492) (lf 1827023) (lf 1827023)) (lf 3162419)) (node (node (lf 1302559) (lf 1144024264971190296) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 900825486912454720) (lf 69823350956063) (lf 69823350956063)) (node (lf 1049465172316979368) (lf 6567833617236861780010) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440993)) (node (node (lf 57727649128457) (lf 7527136360068471586846) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 950373881590972452) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662515) (lf 8781713129760258621496) (lf 16443662515) (lf 16443662515)) (lf 10939727896)) (node (node (lf 34637904994343) (lf 7379517379178834346028) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632852) (lf 7674611221371986198536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70927023841377) (lf 1008913531397734458)))) (node (node (node (node (lf 548875) (lf 109964250021960) (lf 548875) (lf 548875)) (node (lf 131403384938639) (lf 864785694777147436) (lf 131403384938639) (lf 131403384938639)) (node (lf 2023635) (lf 9445615746041636225032) (lf 2023635) (lf 2023635)) (lf 141304291655872)) (node (node (lf 2080497671) (lf 95665565057048) (lf 2080497671) (lf 2080497671)) (node (lf 35737953558581) (lf 8264979114614571089974) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 1153051255569743892) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 1400995) (lf 756691602306826270) (lf 1400995) (lf 1400995)) (node (lf 12953526449) (lf 9371900862525073948744) (lf 12953526449) (lf 12953526449)) (node (lf 1941613) (lf 9445831937515448074282) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 6789194545579406164104) (lf 9371954882630858309662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906513101) (lf 1044951123436044330) (lf 15906513101) (lf 15906513101)) (node (lf 8121147447) (lf 9445831971600308535400) (lf 8121147447) (lf 8121147447)) (lf 92369915904040))) (node (node (node (lf 7158066364012550996100) (lf 116561319788628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995961004) (lf 8264979110216524578862) (lf 105564995961004) (lf 105564995961004)) (node (lf 5973286937) (lf 8560117990604973473806) (lf 5973286937) (lf 5973286937)) (lf 3277077)) (node (node (lf 5436219401) (lf 918834384642424856) (lf 5436219401) (lf 5436219401)) (node (lf 94300641436780481776877608) (lf 1008906380411404342) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7852564549) (lf 8707655926492527198244) (lf 7852564549) (lf 7852564549)) (lf 3408201)) (node (node (lf 88858040197222780681601030) (lf 9371720695450234617886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377215173) (lf 1144037459111116896) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773255855) (lf 1153018270220533808) (lf 140203773255855) (lf 140203773255855)) (lf 3539325)) (node (node (lf 1417261) (lf 954855485616848936) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1153044112099770418) (lf 5436465225) (lf 5436465225)) (lf 113643749955257345633878072) (lf 107214597963828))) (node (node (node (lf 11208302727) (lf 864777994168942616) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 1008908577555300404) (lf 31339638579237) (lf 31339638579237)) (node (lf 137453853360330) (lf 1153011673150554132) (lf 137453853360330) (lf 137453853360330)) (lf 3211559)) (node (node (lf 3691241495) (lf 900825483422728216) (lf 3691241495) (lf 3691241495)) (node (lf 16845856939) (lf 954865383637680186) (lf 16845856939) (lf 16845856939)) (node (lf 7449927719) (lf 1098968476817014820) (lf 7449927719) (lf 7449927719)) (lf 3473749)) (node (node (lf 26940786663433) (lf 7822239229252087496734) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 134155384815636) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657936433) (lf 1098976173398409266) (lf 8657936433) (lf 8657936433)) (lf 107214866432024)) (node (node (lf 1450157) (lf 819749693805723692) (lf 1450157) (lf 1450157)) (node (lf 123159329751244) (lf 936823494652624904) (lf 123159329751244) (lf 123159329751244)) (lf 115457138711704186634747998) (lf 927848737836482614))) (node (node (node (lf 2885804043) (lf 1144006672784883736) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 954875276826345524) (lf 34638441930791) (lf 34638441930791)) (node (lf 8657838161) (lf 1098975073886666772) (lf 8657838161) (lf 8657838161)) (lf 3375413)) (node (node (lf 14899470478) (lf 1144026463994478616) (lf 14899470478) (lf 14899470478)) (node (lf 34638576082975) (lf 918839885421969472) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925227) (lf 9445525692740786323498) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 128104447402149) (lf 864777998195752990) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 1062972118612672548) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 1044942872669356094) (lf 68727597867093) (lf 68727597867093)) (lf 13087244312)) (node (node (lf 61026049810471) (lf 819749698234925100) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154915848402) (lf 7674638242969750470664) (lf 134154915848402) (lf 134154915848402)) (lf 70927023808577) (lf 918841539252813888)))) (node (node (node (node (lf 1138821) (lf 954875284275494988) (lf 1138821) (lf 1138821)) (node (lf 1071953480082833550) (lf 918828890037256236) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1630359) (lf 9002947931467330224136) (lf 1630359) (lf 1630359)) (lf 3187075)) (node (node (lf 96217938911371) (lf 105557411659800) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558553) (lf 864791192066850870) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 8707610890496253411364) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 756691607138664478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441873584) (lf 8265096220299510841420) (lf 140750441873584) (lf 140750441873584)) (node (lf 68726792233005) (lf 9002812845468741419056) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 8560118009301034123400) (lf 6420241649148895789096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100948774286038799349235726) (lf 1071979318270083114) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783987) (lf 1008898686447255592))) (node (node (node (lf 4630683653) (lf 123156242071648) (lf 4630683653) (lf 4630683653)) (node (lf 32439284441139) (lf 9371954891426951331886) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272265) (lf 9003074035555431710734) (lf 15101272265) (lf 15101272265)) (lf 3473689)) (node (node (lf 3422724115) (lf 100063611633688) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897448) (lf 1144014369366966326) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443580645) (lf 7674647265562168016932) (lf 16443580645) (lf 16443580645)) (lf 3375437)) (node (node (lf 88859811120685952352403462) (lf 837756396002246686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 936823494854443016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144045712696787118) (lf 9002947953457562779696) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3441023)) (node (node (lf 59926672416805) (lf 864783495485456424) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448841) (lf 1098994319904112696) (lf 5436448841) (lf 5436448841)) (lf 8523833403) (lf 113262784528436))) (node (node (node (lf 4899020807) (lf 954849988058529816) (lf 4899020807) (lf 4899020807)) (node (lf 64324987412517) (lf 918839882200645684) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820749) (lf 828755793682972692) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 12282224791) (lf 1008911876090232856) (lf 12282224791) (lf 12282224791)) (node (lf 1532077) (lf 1008908579434659898) (lf 1532077) (lf 1532077)) (node (lf 16040911015) (lf 9445669804630327558180) (lf 16040911015) (lf 16040911015)) (lf 3424599)) (node (node (lf 31339370061861) (lf 9371765731446508404766) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 1004396186398179364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13577380159482921549904) (lf 1044936275599540280) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 107215269134360)) (node (node (lf 15906218149) (lf 918828887084269612) (lf 15906218149) (lf 15906218149)) (node (lf 1745107) (lf 6789140484234552836104) (lf 1745107) (lf 1745107)) (lf 141304358985967) (lf 100066497888310))) (node (node (node (lf 1400971) (lf 864785690750451736) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 954876376337989684) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958062288) (lf 1062947375842476052) (lf 123709958062288) (lf 123709958062288)) (lf 3359031)) (node (node (lf 6509813785) (lf 1144027563506122776) (lf 6509813785) (lf 6509813785)) (node (lf 69823216672799) (lf 9371873836529263165504) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449960491) (lf 7674674290458467172394) (lf 7449960491) (lf 7449960491)) (lf 3260777)) (node (node (lf 101716168335497) (lf 900806795214782494) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 1153044111160246308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 112434528969722038816768052) (lf 1071986461069115454) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 864780749256523806)) (node (node (lf 34637770711055) (lf 7527109346167288709164) (lf 34637770711055) (lf 34637770711055)) (node (lf 729111) (lf 7674647250169005228040) (lf 729111) (lf 729111)) (lf 70926889590881) (lf 1008913531800387648)))) (node (node (node (node (lf 1138823) (lf 112163273277516) (lf 1138823) (lf 1138823)) (node (lf 3288703017) (lf 8265096202707324796972) (lf 3288703017) (lf 3288703017)) (node (lf 6510288981) (lf 9003074032256896827400) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 927828394254614662) (lf 116553870114840) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023605) (lf 918834387595395126) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 765702100767555620) (lf 1990851) (lf 1990851)) (lf 3522881)) (node (node (lf 88255274414894044026257412) (lf 7084324430306089467934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 112158508515404) (lf 1663171) (lf 1663171)) (node (lf 1067481769849749676) (lf 8560118009296671146032) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3187075)) (node (node (lf 90068884532267570048622626) (lf 7600833269868454576168) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717199) (lf 1004403883784994864) (lf 131405532717199) (lf 131405532717199)) (lf 70926621122665) (lf 900827139401121836))) (node (node (node (lf 13221568645) (lf 13087244408) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319405306755432466) (lf 900819985864507444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761883) (lf 765702099425329172) (lf 761883) (lf 761883)) (lf 3490079)) (node (node (lf 46732801155093) (lf 900822184887795736) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 864793391090106426) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 828752495550857252) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 8486285992611741450374) (lf 927828389891833886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302198343) (lf 950352989393338382) (lf 5302198343) (lf 5302198343)) (node (lf 7449976881) (lf 9445795912016963928112) (lf 7449976881) (lf 7449976881)) (lf 107212987154456)) (node (node (lf 11879686315) (lf 954855488033030184) (lf 11879686315) (lf 11879686315)) (node (lf 6510223433) (lf 1099008065611399276) (lf 6510223433) (lf 6510223433)) (lf 1144052310303654074) (lf 10939727924))) (node (node (node (lf 79791760605869319544422404) (lf 1144001175226662936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864341) (lf 105561169854516) (lf 64325255864341) (lf 64325255864341)) (node (lf 778319) (lf 1098971775351734292) (lf 778319) (lf 778319)) (lf 3391789)) (node (node (lf 31337759285257) (lf 927851479636181016) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244527) (lf 1144016568390221882) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500509225) (lf 9445831934216913190948) (lf 66527500509225) (lf 66527500509225)) (lf 3391835)) (node (node (lf 57728185999397) (lf 837756400163045406) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 1004400584444756004) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 9445615772429915291704) (lf 1990771) (lf 1990771)) (lf 116561319460888)) (node (node (lf 26941189349415) (lf 94566053478444) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (lf 1148555360443678942) (lf 918841538850160698))) (node (node (node (lf 13624500363) (lf 954857684640038936) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 116556286296116) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 936849882931986452) (lf 876647) (lf 876647)) (lf 3522871)) (node (node (lf 794649) (lf 1144030862041055256) (lf 794649) (lf 794649)) (node (lf 96114251522628260181950494) (lf 9371900858127027437632) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16846266603) (lf 9445561721537805353002) (lf 16846266603) (lf 16846266603)) (lf 3408241)) (node (node (lf 97318121808009) (lf 9371864810638310735902) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 950356289807319082) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443654356) (lf 9003056050843736145988) (lf 16443654356) (lf 16443654356)) (lf 954870333990141982)) (node (node (lf 97318524510351) (lf 837764097012875308) (lf 97318524510351) (lf 97318524510351)) (node (lf 974871) (lf 8707691939896383438856) (lf 974871) (lf 974871)) (lf 70926889394241) (lf 107215269625920))))) (node (node (node (node (node (lf 90119) (lf 954873085252239432) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 7822284272944942678060) (lf 96218744414351) (lf 96218744414351)) (node (lf 2023641) (lf 7674728314962298044424) (lf 2023641) (lf 2023641)) (lf 141304358772929)) (node (node (lf 1679533) (lf 95661001654296) (lf 1679533) (lf 1679533)) (node (lf 1107986675685179542) (lf 8322482228) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892581) (lf 134148203724820) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 417827) (lf 139646433427480) (lf 417827) (lf 417827)) (node (lf 4362592305) (lf 1144019866925072448) (lf 4362592305) (lf 4362592305)) (node (lf 16040943787) (lf 9003056036550084984874) (lf 16040943787) (lf 16040943787)) (lf 3178869)) (node (node (lf 101716705222793) (lf 9371900839435329765406) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758980293) (lf 950367284923760682) (lf 13758980293) (lf 13758980293)) (node (lf 8121147507) (lf 9003074085033454960744) (lf 8121147507) (lf 8121147507)) (lf 89620801880094))) (node (node (node (lf 1597579) (lf 113262784905294) (lf 1597579) (lf 1597579)) (node (lf 97318524526761) (lf 94566322470956) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967257) (lf 9445471634152094990350) (lf 8120967257) (lf 8120967257)) (lf 3178761)) (node (node (lf 3288457225) (lf 837769590141796376) (lf 3288457225) (lf 3288457225)) (node (lf 66524816023577) (lf 954863184882860086) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 792723698531827748) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 1026915284114751620) (lf 8264916051025648255006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1144030862041350228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449731119) (lf 1062946276330946608) (lf 7449731119) (lf 7449731119)) (lf 3441021)) (node (node (lf 8633859947400709554314) (lf 783718697629237288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465229) (lf 1099000916437008432) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445950812216) (lf 107213927448620))) (node (node (node (lf 2617368583) (lf 86864908501016) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177395601554) (lf 1144014369366392884) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728715) (lf 936838887815544852) (lf 1728715) (lf 1728715)) (lf 3309861)) (node (node (lf 1237015) (lf 102262634922008) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 918836586887086138) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 9002839860469435924516) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 31338833174565) (lf 1144001175226843166) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 122607894986772) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657936489) (lf 8707691962986127622194) (lf 8657936489) (lf 8657936489)) (lf 10939170840)) (node (node (lf 15906218155) (lf 1144006672785539112) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573321) (lf 1153055659991761012) (lf 123709085573321) (lf 123709085573321)) (lf 14020088513050675347548) (lf 864791194952532022))) (node (node (node (lf 109962438189190) (lf 1008898681950502936) (lf 109962438189190) (lf 109962438189190)) (node (lf 1499191) (lf 109959216431156) (lf 1499191) (lf 1499191)) (node (lf 2089183) (lf 936845484885409812) (lf 2089183) (lf 2089183)) (lf 3195187)) (node (node (lf 4228112399) (lf 954875276826345496) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148527) (lf 9371846814931498893376) (lf 34638576148527) (lf 34638576148527)) (node (lf 1049465172316979368) (lf 6789194546121779052586) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473761)) (node (node (lf 57728185999369) (lf 7822284265248361283614) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 1004417077119418404) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880243) (lf 9003074058645175894072) (lf 16577880243) (lf 16577880243)) (lf 8053612568)) (node (node (lf 26941189316623) (lf 7527091331768779194412) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974708232082422267924) (lf 9002776794681489833992) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 70927023841345) (lf 107214866939962)))) (node (node (node (node (lf 548883) (lf 1144024269602144328) (lf 548883) (lf 548883)) (node (lf 792729753094504590) (lf 900814491527741484) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728663) (lf 8560226073697495678984) (lf 1728663) (lf 1728663)) (lf 141304291655872)) (node (node (lf 3154370575) (lf 95665833492504) (lf 3154370575) (lf 3154370575)) (node (lf 31339772813353) (lf 837769594302578742) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 1153055653616320532) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 1466531) (lf 7379454321087469649950) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 109959485259848) (lf 17248559289) (lf 17248559289)) (node (lf 8389501005) (lf 6789203556619568693296) (lf 8389501005) (lf 8389501005)) (lf 3375481)) (node (node (lf 8560118009301034123428) (lf 86869741076510) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 1062965521945559082) (lf 15906480325) (lf 15906480325)) (node (lf 7986896951) (lf 9445831973799331790956) (lf 7986896951) (lf 7986896951)) (lf 837761900606865448))) (node (node (node (lf 1409359877) (lf 1144030866671910996) (lf 1409359877) (lf 1409359877)) (node (lf 105564995961000) (lf 837765196256067630) (lf 105564995961000) (lf 105564995961000)) (node (lf 8120901657) (lf 9002947934765865107470) (lf 8120901657) (lf 8120901657)) (lf 3293461)) (node (node (lf 663601) (lf 927841584031383576) (lf 663601) (lf 663601)) (node (lf 94300641405253634983526424) (lf 9371954895824997842998) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852564517) (lf 9002803831672416895012) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 88859811120685952419553314) (lf 783713200071098398) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111478853765) (lf 1144037459111149664) (lf 117111478853765) (lf 117111478853765)) (node (lf 1144045712696983758) (lf 8560172052492199690288) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3359103)) (node (node (lf 26941055131685) (lf 92367030222888) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 1044957721445335096) (lf 6510223439) (lf 6510223439)) (lf 2056315) (lf 102265520603188))) (node (node (node (lf 13355786375) (lf 900806791724777496) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 102262634922036) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321749) (lf 1098969576328445972) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 10671546515) (lf 918839882200645656) (lf 10671546515) (lf 10671546515)) (node (lf 138001260109995) (lf 954865383906115642) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 7674728330355460833316) (lf 16577798375) (lf 16577798375)) (lf 3490133)) (node (node (lf 31338833174537) (lf 8264961087021922041886) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 140752454680596) (lf 57729796874249) (lf 57729796874249)) (node (lf 8657903665) (lf 9003074055346641010738) (lf 8657903665) (lf 8657903665)) (lf 105557411520536)) (node (node (lf 15906250925) (lf 837764092583641132) (lf 15906250925) (lf 15906250925)) (node (lf 123159329751240) (lf 1062924286098046984) (lf 123159329751240) (lf 123159329751240)) (lf 115457138711704186634616894) (lf 1008906383028650038))) (node (node (node (lf 5033287691) (lf 94561490010136) (lf 5033287691) (lf 5033287691)) (node (lf 34638307680295) (lf 112158239719476) (lf 34638307680295) (lf 34638307680295)) (node (lf 106390194929471084095537232) (lf 1153018270220419092) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3424565)) (node (node (lf 122056462221454) (lf 954876376337989656) (lf 122056462221454) (lf 122056462221454)) (node (lf 69823216705583) (lf 9371864829330008408128) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449976939) (lf 6789203553321033809962) (lf 7449976939) (lf 7449976939)) (lf 3228003)) (node (node (lf 101716705222823) (lf 9371810767442782191646) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302231115) (lf 1071972720797663268) (lf 5302231115) (lf 5302231115)) (node (lf 68727597867061) (lf 1153029265336860734) (lf 68727597867061) (lf 68727597867061)) (lf 89620801290270)) (node (node (lf 34637770743823) (lf 819749698503360556) (lf 34637770743823) (lf 34637770743823)) (node (lf 134154714497220) (lf 8560081958509419560968) (lf 134154714497220) (lf 134154714497220)) (lf 8658083937) (lf 927848738507571264)))) (node (node (node (node (lf 1204357) (lf 1008918477656555596) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 9445669789237164769288) (lf 2023575) (lf 2023575)) (lf 3219847)) (node (node (lf 96217938911367) (lf 109955995041816) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 864791192335286326) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 9445480653445977653284) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 88255274414894044227608610) (lf 9371702681051725103134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 954875279242330188) (lf 565315) (lf 565315)) (node (lf 130307833233612) (lf 9445534703238575964208) (lf 130307833233612) (lf 130307833233612)) (lf 3473785)) (node (node (lf 8560118009301034107016) (lf 774711498374479912) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929465358) (lf 1098994318964588586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783975) (lf 92369916461096))) (node (node (node (lf 4630814725) (lf 123158389555296) (lf 4630814725) (lf 4630814725)) (node (lf 92484965266054652776169490) (lf 95665834098734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 778333) (lf 9445795893325266255886) (lf 778333) (lf 778333)) (lf 3490073)) (node (node (lf 12013723795) (lf 100063880069144) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 7379562422871689527354) (lf 12886417590) (lf 12886417590)) (node (lf 15638241477) (lf 8707664933691781955620) (lf 15638241477) (lf 15638241477)) (lf 3391821)) (node (node (lf 100617059377319) (lf 864777994169122846) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 950373879711924232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144045712428351662) (lf 8707908134668730171440) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473791)) (node (node (lf 1351139265060642858) (lf 900812292504485928) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 5436448841) (lf 1099000916973879352) (lf 5436448841) (lf 5436448841)) (lf 17114816755) (lf 116561319460916))) (node (node (node (lf 2751668233) (lf 1008893184392282136) (lf 2751668233) (lf 2751668233)) (node (lf 64324987412501) (lf 927847081589604404) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369941) (lf 936842186350477332) (lf 8389369941) (lf 8389369941)) (lf 3244331)) (node (node (lf 12282159239) (lf 105561169854488) (lf 12282159239) (lf 12282159239)) (node (lf 1581229) (lf 9371954898024021098554) (lf 1581229) (lf 1581229)) (node (lf 1908841) (lf 8707908128071660404772) (lf 1908841) (lf 1908841)) (lf 3473751)) (node (node (lf 26940786647049) (lf 7379535385880762466334) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 950356289404665892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577380159482921353264) (lf 1062950674377457720) (lf 13577380159482921353264) (lf 13577380159482921353264)) (lf 109964249595928)) (node (node (lf 15906218149) (lf 927836086473228332) (lf 15906218149) (lf 15906218149)) (node (lf 1728707) (lf 7674584199774221926408) (lf 1728707) (lf 1728707)) (lf 1153061709118619870) (lf 864793393975787578))) (node (node (node (lf 1663115) (lf 900814488306286616) (lf 1663115) (lf 1663115)) (node (lf 101717107957911) (lf 113257751363636) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752589668568) (lf 1098976173398310932) (lf 140752589668568) (lf 140752589668568)) (lf 3408183)) (node (node (lf 532511) (lf 1008922871206674456) (lf 532511) (lf 532511)) (node (lf 69823216607263) (lf 8265096213702441074752) (lf 69823216607263) (lf 69823216607263)) (node (lf 8255266859) (lf 8560118005998136262698) (lf 8255266859) (lf 8255266859)) (lf 3309929)) (node (node (lf 128105521160359) (lf 7822338308443889827870) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 950352991003951142) (lf 1679437) (lf 1679437)) (node (lf 112434676557187076642734132) (lf 1099008059235991614) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 878307491057238046)) (node (node (lf 61027123585063) (lf 7600896322462261133356) (lf 61027123585063) (lf 61027123585063)) (node (lf 680007) (lf 9445534681248343408648) (lf 680007) (lf 680007)) (lf 70926889590849) (lf 105564055994432)))) (node (node (node (node (lf 1204359) (lf 1144026468625399884) (lf 1204359) (lf 1204359)) (node (lf 3288703017) (lf 954857687056285740) (lf 3288703017) (lf 3288703017)) (node (lf 5973385289) (lf 9445795890026731372552) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 927837190347636870) (lf 123151745187864) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339638497305) (lf 918834387863830582) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990819) (lf 9002776810074652622884) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 774711505958748292) (lf 7379472335485979164702) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 1144026463994871884) (lf 1613893) (lf 1613893)) (node (lf 130307430383788) (lf 8707691961886615994416) (lf 130307430383788) (lf 130307430383788)) (lf 3219847)) (node (node (lf 90068884478223274941366282) (lf 8264916056523206393896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 116010288398384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306077753) (lf 918841537910636588))) (node (node (node (lf 1351813) (lf 139651063988344) (lf 1351813) (lf 1351813)) (node (lf 133603213631667) (lf 954863182198259764) (lf 133603213631667) (lf 133603213631667)) (node (lf 680011) (lf 792723697592205332) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 46732801122309) (lf 918836583665713176) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115755) (lf 9371810782835944980538) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906676901) (lf 7674674287159932289060) (lf 15906676901) (lf 15906676901)) (lf 3440975)) (node (node (lf 8486322021408760414342) (lf 954849988058710046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 116009482878996) (lf 13893181639) (lf 13893181639)) (node (lf 8657952873) (lf 9445831940813982957616) (lf 8657952873) (lf 8657952873)) (lf 94560953065496)) (node (node (lf 130304007577771) (lf 1008898683561574440) (lf 130304007577771) (lf 130304007577771)) (node (lf 663625) (lf 1099008066416705644) (lf 663625) (lf 663625)) (lf 114852675792889672658419804) (lf 13087211572))) (node (node (node (lf 92368171745412) (lf 774711497837576216) (lf 92368171745412) (lf 92368171745412)) (node (lf 64324987297813) (lf 105561438289972) (lf 64324987297813) (lf 64324987297813)) (node (lf 1040479) (lf 1153014971685486612) (lf 1040479) (lf 1040479)) (lf 3457325)) (node (node (lf 3825410057) (lf 954873077803057176) (lf 3825410057) (lf 3825410057)) (node (lf 35738356244511) (lf 7600959383852160712768) (lf 35738356244511) (lf 35738356244511)) (node (lf 108807751456828358694338600) (lf 9445498668943998795814) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490139)) (node (node (lf 57727112224777) (lf 837756400431480862) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 950360687451242532) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852679219) (lf 9445669815625443835960) (lf 7852679219) (lf 7852679219)) (lf 123156241842200)) (node (node (lf 34637904994347) (lf 94566321913900) (lf 34637904994347) (lf 34637904994347)) (node (lf 64327135043605) (lf 9445480638052814864392) (lf 64327135043605) (lf 64327135043605)) (lf 2105473) (lf 927848738104918074))) (node (node (node (lf 1417355) (lf 1008900880973791256) (lf 1417355) (lf 1417355)) (node (lf 135801968418983) (lf 116556554731572) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 1062950674377408532) (lf 942183) (lf 942183)) (lf 3178809)) (node (node (lf 6510092313) (lf 123153356161048) (lf 6510092313) (lf 6510092313)) (node (lf 1581121) (lf 1008911877701107776) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1062942977796063274) (lf 15906726091) (lf 15906726091)) (lf 3441009)) (node (node (lf 128104984289445) (lf 927828392979054622) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124497688531386436) (lf 1004399485335765034) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 134706416615636) (lf 9003074065242245660740) (lf 134706416615636) (lf 134706416615636)) (lf 1008895937332641822)) (node (node (lf 131403519221931) (lf 9371783753541599313964) (lf 131403519221931) (lf 131403519221931)) (node (lf 103367511432038938879508502) (lf 9002839845076273135624) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8658034785) (lf 1144019869408149568))))))
set_option maxRecDepth 524288 in
private def p20653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x304c1068c0501de2f24036819f1bce120c00882df0a9e023460b830f126d0b7e16f82db12651bd627a84c90de937c66078bed0b3637be1048dd69bdb070c0d44de9821e076c6f4801d00460504249824a9bd3076c0878ded0282007c028824b1792125c0f08de89bdb076c24884d50356304c0f18be48b372fb45ee859b03ca30122cdcbed01822f5c081859b0e3a18fc0f6816d1bd71a1408c41ed821e03045eb81ad035e06d45f28c1100ea07b26f2c0c117ae1a160198bcc8b372f745f6859b0ca6192c08780c117ae040c1338685025a11f42668007008e304c5e48de5033e2f94283820b00f20b240d54de5821e03045eb81ad035e2f9403a82c90416068a2cdcbdd17da043c0608bd70b36090c6f680c117ae0af40818dad0ca6192c0ce819b08fa001c098459b8ca62f745f6810f01822f5c0818023002e00ac05980b7179a00cc6f28deb048a122c24b85670aca3054257825f0236191437c862d1bde37c40d481c51822030c59b8b3b07ba0f7c603833906b6166a6f8c0c117ae040c12f86530c962fb45f2819d033e001c0968df103b230442a68c17061e0ada6f8cb3b180a0ba407589189bdf03045eb81ad035e06a45f24deb81822f5c6f58ded835e36b26f5c2bd01822f5c081819d1b5937960608bd70ca6192c5ee8bed020611f40978131000e011c5e48de5057a36b46f3c103035e066a6f2cbcd016e008c5f6810f048a15a42b38565182a37946f38c109bcb13b42798de51bd306ac5f24de781822f5c12f80c117ae040c2768b3b038e2f940d7819b180a0b6c17482eb1bce0c3c2eb80eb128d379e0758936838f071c0d44de589e613bc5f2820b18251a160608bd70206099c13a8bdd028a04ba0eac01f0485060e25a82ae82db03045eb84a5095e1a12093c14309c503060608bed023e049c0b68c0f03aa060a383c07301351bd60cf800d0909060e0608bed023e049c0b686f5181d049e08f80c1024e060c6078bed0a9630440eb811f0e0e049a6f1c4b909893786003819e824f074c01f8126832b03c415541278182047c08481950972049a6efc3ff0b4e1b4c398870e9bbb13d46094ddb9b2a0aaa6ecc10504d608e26ebc541182537560ed810504da04bc09684cd008e304c1058bc89ba706b42624dd181522f226e7c3dd07be301c19dc319071e0cea194c317095a0f7c19446398e3a1992312c6250c71049608484b90249373626984e29b970c6419d411f821200fc0e9811e9b83014409e4dbb80f214da6dbc4c3024304240904db5821236ea6d8c1091b6136ce38e864a8c3f04240d6861e8c3318643274dad85922f926d4c4f3033913fe27e84ff0899166e2a58c0e8273128c0168139094600b42cd80d7050d1c260e08109098a122424582c90492008c0d441ed859207b2383c183181e03045f686f59b6a1312350c109098615940938017048d07560ea8db28d0b3054157c5650af5030608481cb1b822fec5e680c104ba0aba060c0c10c5f05a40e581090c3f00fc08f42af982a130c157461783d6185c5f2461b82120054093461783b607dc0fa8db68c2b130c26245778212049a060c0c1182a130c0e584c582120abe01f812681832f7406081cb1b822fec1368c0480870c6402184c5066d08ae18c8043098a0ce20f6c501035103065ee8bcd039637045fd80c1028605fc60784a70b3e132c0f683dd07be301c18c8043098a0ce41a184df0dea186c34182ae83db2f740e5810903da301c0218da883db2f3401a831f062e03040bf8c0f0996072c6e08bfb0b3e129c0a1810504561854325812f055e1a0430b86a30e120c9c0f68576855f0abc5fd41ed839637045fd859f03da304428889dc83db12fc28c84fb0a0207b2115c317094e1a843838329045615da060cbcd039637045fd8dbd180e0c5c256803507be372c607859f1b9a15dc060864b0c2a1a84194822b86ee143c28d8c1081832fec0a884cb020a04bc6d681db00122f345fd822b05fe0ab46ca86850182187c3174dcd82a2132c08287070e12185430b864b0d0204bc15681db05fe08aa6e5c1cb1b93042425c8120855f36541574dc78c9a1c7c3334dc588660fb26e1c5650491370601f817b1b7f042408f4dbd8212010c26281228a1712ac019811c80fb142c03e81a89b77130c2b28249002e049a6dcc30d05b136de5e48c1300f2141c0d34db5897e36ce2a58c109b63090c12280170916049a6d7c43108e9147e0ec851b8a36122428f463b8e6218ea051c4b709c10286050801d01452c2e1df83bb07662c2a533c8a100b2299a358c045099604c231bc4b50af1188e38987150d35188638b87190c42188c358863706aa0fec0704c098e061ac20eecbdd17da07745f24be3909e136442c44eb927213644a141ed89d607b4609834b181113ae5f2834b17c513a6275848709d10e8623183d5086210621b1c463078a0dc41d0435b86c60d6c20c4dad899604ca6d5c1091b53131409345058a0a140c2264da78dc6369639286c89b471c9437146c38c461b0a6d0c5bb0bb1367e23183c908e514de28381aa8a6b14dc24885349b3b12d42704d9b846a09ca6ccc0cb017a03826cbc42f0532169a1f8c3d307e210dc1f242959b2e0a5454a829114b9365e46b88b5051a228214ac29b052a290a6cacbcd01b62fea6c9cc13182214f45f6407780ee11326c8c1030231) (ReplayFast.packedGroup 6 0x5046e8406b822e07b45f64003822e2fb4121800d04ce37a416f81930c7e191c38e86e10ca61a9c0358be503e62f24106800283e7045c0548bec80d7090c08b810f03e5003608b8243021e01ac0068be503e708240e3cd93033f140403a81c6801b01ac0ed811717da0b7c0608bd7035e064c31f86470e3a1b8432986a7000608346e8400397da03045eb81af0206304c6c984f50a82067c6078003001a134c25984e10a3e0d0c1bb838f180e12c4192406b822e2fb416f80c117ae040c59d81ab17ca06bc0c9863f0e3a194c035827d1826364c0f985411792303c028809f09a612cc270851f067e0e241cf427d80d602345fd80c117ae045c5f6815503562f940ef8301035e0b7c0c986410e3e1a0415686470dc21a9c31f871d0d22194c087810316722cdc59a8b3b0a4213541558c110956152c2798da90a9a303c0cf82c10586000c006807100da2f240288141013609f413f80e505f6172c2c485310b9a122439984e10e4a0d0c1ad86dd180e110c1bd83248557135408b8bed03562f940ef808d17f60c040608bd7035e055416f81930c821c7c34082ab0c7e1c7434884fb060501ae08b8bed03562f940ef808d17f60c040608bd7035e055416f81930c821c7c34082ab0c7e1c743488653020601ac0cf84ed09ea304c26a83038a62172c07882fa835701d41218117021e14dc0d585011b25090e1218dac83d709b426681ea8283134c0a04243980a045c5f681df01822f5c0d782bd02062cdc59d82cb05be064c31f871d0ca636a460882b50a3d08fe25d851c832702345fd80c117ae045c5f681550229045e08b8c05011a2fec0608bd71b2a2f3418182591129045e1698116822b03045eb81031bca045208bc19305be142c602823f181e02340e68bfb028603045eb8683139e305c182811713a20b9c11489ca8327073434180c1021e0734285808d180a08fc0c98613182230140468bfb182e0c1416f850b047e303c2d0814301822f5c25486170c821c7c34082ad04ce191437c870b05be043c1228243091615742b28017182a2f346e785748c2f03045eb81030d0a046a11fc14305be07340468bfb021e03045eb817317ba09b430b867f1b9a305c182823e9b9b0734341450b980a37340468bfb01822f5c0ae8c0f039a2cdc59d850b1822376e25984ff0a31375e24b85189b9b0b7c0468d9510c1050602881409b8312cc6dcc4d302e6138a341c31105b119fe081867f0d061c7437c864b0c8a04bc096847b0002046a285c0c117ae0b7c0e6808d17f6043c0818143028e2f7426982bb1792184c6dc8be509e601b40f7819f0cae1c34321850b179936e60fd81a3003a04f2309c0c117ae06cc5f281fb00ea068a16fc08d17f603045eb8259179907ce27a81f300da067a15dc20109a605cc6e04241821e090a11fc08d1bb62fea08bc1030952168408b82ad03ef190438f868083d7040c0a381f7025d05b623e8134827736bc2be40b380ea0222046c0b304ea2f7460282df047e0af404680c117ae040c0b682c9061a2f940f5813b048230446d486570e1a190c0608bd702062f34019811902960aec607424181822f5c5e686ed0066305412f8612827702cc16f82c917ca023418682cb047e09dc0608bd7166e2cec0d681b318220ad4376807701122f3460a8041180e0f7c0608bd704be2cdc59d83ef01d624fc07b8a5881670b7c0608bd71b72304405981b31b5902ce0608bd70d0a09046eb8c1501822f5c05980c117ae09046eb8c15095e0b7c081811d1b5a18fc38e86531b7230440608bd705be0af4046810f020636a409d8c049b7337346dc4dd7821e1594123413b83de07ac09d8bc900a22f726e6c241021e15a41234db9966e2cec15a8db89b771b843534db9811a0744120810f048e1bd624584970a39090616f80c117ae2cdc59d8023002e09040d682c905962f940d98c1101120ad61c4844c848303045eb8bcd00660b7c120801f057a0234087810302da0b241868be5180a04ec309825f182a1bb46088da90cae1c34321811902860ad2376c4bb0af5184e0608bd70206047431f871d0ca636a40ce819b182213d403681cf18262f2410289ca8277076c0f58bdd02de04ea16fc08d061a0b7a2cdc4b50af50b7e16f810f01822f5c08182b704ce09d46028bdd1bca166c60784a90996052c08c863f0e3a192c099812f008e076c0f581f717922f946dd8c128b37023415dc1890575120e1c3844c85bf02340f1c1ad1b71075618b83df064d02365f680c117ae02340a28bdd028609d415c408d97da166c04682bd03aa0b7c5f2816d01822f5c0d781db0206078c5e68c130066083408c8bc90c7e01b438e865303350b7e5f6859b011a07541048c131b26150460781e1896605dc6e641d584ea043c0ea81e1027605040bb84d51bae303a0f1c0c117ae040c0d781e309ea067432b870d0c8637aa0f0c275021e007c12341d5857a09d408784930aca050460a8051179236b40608bd7095e040c0f081af00da066c32b870d0c86045c059c25f179902362cd8275021e0234059849303aa0502059c10f04ea0912046c59b04ea043c05981d5011902ce2cd8275021e124c122408d97da166c13a8de9021e03045eb8103167604fc0bb8c0f095237c45f281af048a090c2ae8565016602dc60a8bcd0066097c08a863f0e3a184c32986ed0dea)) (q (ReplayFast.packedGroup 6 0x1ccc39585a30b9a14e42df44ed9b4a1c42156c46902820ab2273c5710b4d13961ea8dc4899309cc263c2c50cee12063928688855b0ab423ec90b01e2217a0ddc5b103750d6e01c808886071cc433a42ad860611a415689a504f21024240899f0c0e11da156c85f134616c41ad89a11332163423e8d970e1e1cc439782ac88fb268c23e89a0890303f442f447d8ade265a208c52906f50fb60e3870e87d31cc436983fe86f716542cb84a286b7177c4d0835b133e118c23b840910be268c2f089a504f203c4485435b934217d44d1432b88ce09e420b85d6860b1a7c34e4303933603ec42f43018e6e0bf638186c085f715bc2d342f98b1a0a4c6cd42df885613642d542c3884a0ef423742c187f20d52156c46908be16442e785cd05e6148c4ca899d013203b2075c46901d50aae208841701d509fe139827d8e2a19e213dc50f1b1d09e623380ea848716e42db84a2847b119c2dd85dc84730f541f6423786560fa2105c4b30a3108261ea83e880d31bac374406780ce004c0344207896613920f9c5290a56128a0f6c5b30b8507ae148827283c711a40a041dd8d3e19f20e3c7310e5d06fe22f859105c6173a0ddc45f0b220bd42e741a18b220b8c09f419d8e4a1c8a0cdc6cb0b861c543934195846a098a0b6c7150d95050606a80ea827f117c2d885e7022a173c39187250e6504d636487250c65049e6d1872282331bac31e41158bce03062d885c280db118c6d7406b806e0462006c43307d5002e19583ea800b16ec2cc85d68007000c5fa80c117ae040c59b8b3b000a2fb4035800b035a06bc0da8be518220434280819f059a0ad45e6803304a602d4006806d023618fc38e8665047a157c11f8c1480db2cec59b800517da03045eb800b036a30440d78be5035a0434280819f059a0ad4252851c801b00145f680c117ae002c0da8c1102b2303c0d68b3b166e06bc5f2810d0a02067c16682b509661472005c06b000a2fb40ed800317ea03045eb8103001a04d45ee806d181e056408a863f0e3a194c332813f047a002c6f38126827f00340028bed01822f5c0368c0f02b2045431f871d0ca604d45ee806b03b6040c240819d1bde2f92093cbe5040e3742036c00d00d600145f68c0503b6000c5fa80c117ae01b45fd826902aa0c0408a863f0c821c7438f86910d02065417c406d80062fd40a08c150abe03045eb84af001a04d45ee817709a6042c035800517da04fc0bb84d300062fd40608bd702062cdc59d826704f209ec11c806d0cd6301c37c8037024d0506006813517ba05dc269813a827f04fc0288dd0801b000c5fa80c1001a2f5a09ac00517da03045eb814500062fd4602826f00d6076c08181150c7e1c743258665025a002411b41278c8a047208bc4b309c501b625b835b09cd01ae602800317ea0afc5f2806b0412043415e8005038d01ae602800317ea0afc5f2810d057a00145f681db01822f5c0818bdd04de05140368bc90416304c266812f0c961c7431f819f182212ac0da806a80db00140018bf5180a0afc5f282bd01160854007c507000f043403a8dec800b30140ed800317ea03045eb8103022e305412a84af0abe001c15e82bf17ca07f40fd81ff17922f74609804704de133409a864b0c9a1c7438f863f0cce08ec002811d0236051c0f18bfa800f000c5fa8117182a157c0608bd7095e09540ed810302822f940038bdd040608040938c13179201b40d086570e1a190c33486ef047a0014007811d090a06cc2648c111b82303a003c14117ca000c5fa8117182a157c0608bd704aa30140ed810304de08e433586f90ca219640b68bc9040a304c27a84cd000d05b6036804702da06820a0c00317ea045c60a855f01822f5c12a8c0503b6040c0fe81fb03fe2f245ee8c1304de011c26682391b8e04d208bc117180a076c0018bf501822f5c08184ed08fa049c5ee826f0376304c0ff820502822f945e48c11057e011c03684bb026a193438f8655033606b428c41bb89da13d42778be5182206fc0d5c4bb0a31049e0fd82031bba2f9208bcc0500062fd408b84c7024e09bc1348bdd17f6080c0b78c13099204ec6074127898e30140ed800317ea03045eb81030356304c0ff8203040a2f945ee8bc9057e132c023806d181e068425a86570e1a193c093812c8357131c26684c917ba303c0b9813b896a138a08bc1171822050409d8c12828330140ed800317ea03045eb810303fe080c1028be517ba2f240d5826f008e195c30c81348277045c6088c0503b6000c5fa80c117ae040c0a0871f0caa06ac5f281fd03f62f245ee804704de04d4327870d0d2614ec60b813b057a0c440dd82d88277000c5fa8c0503f62f7413781fd1792076c59d813b0b96039c17e41ab82060afc0d98da88283193460280c117ae050460784b503562fec0f58db917b906ae25a818909c6064e249857a8283045c29c8c1082770c443068141091604ea0a0cdaf0b05045e25d81cf0a32023624b857a800f04d400381a080d703045eb81031bd500361298bcc8007301400681db00062f7416f806b032618fc38e86530c9602345fd80c117ae045c5f68155020609b46ea812f025a2f9423e8de0801b02345fd80c117ae045c5f68155000606340d581dd05be269a001cc05011a2fec0608bd7022e2fb40aa8243001a099c6f4806b05be043c00189a7032e) (q (ReplayFast.packedGroup 6 0x6d42e34be582da1c9c2e34bdd81e226425ebc901179b03c44c54bc981e2261259dc905167303c44c74a8f81e2260a4e5c9cb08ae15cc37886c702da071c39381ed15b62a3c0dd895c94ff0c3c31a41dd83ba1cea4d2c9a514fd2cde2108b358ada115c36a4a0d8b9619c2505c2eb05f1282621186f10da219cc50481950bc62b6a504c5e31565281e2b8856f11f52816601818b1ad9280e07889429403199431a49e38cfa0fb431e49d1861e354c6bd82bf000e34324d1c8b7120a2424464858d084215c44d1427f95622cc413f8ad8939f14ec27a49cb959a2a94593827f8c7a0bac06582350b2209fa4d3cc21015634fa4d2c8fb154e2ca45928acf0196163431e82eb046a09fe13f8734934719ac31e432f865e00324d0c56d0b4d267e2878380834f01d40d3499d809a19a24cdc023002e02224ccc31d08991c362b7870c868b0d142d449978ae607b2349c5ff0d25265611a8d0e923b16242d3418f845204dc0c7490b89f6128a43ac2430bad217e2f98a248d2717e451346498d26192239cc58d052616a203bc0890e4a01da369c3e10da60e0a398c6590e7113b61f084ed0b451cbe2d986908e5b1a0c38c468f858a1a3c39647258ac615ea1cfc2930b4d0cfe19f839e866b010419a4723812a025c016471f8732029c2ac46d78c861a6436b471d88820e0238bc1c70b4216c429185cd07f20e6238ac04d031d1c4e18f856b0411104e20983a28e1b0a8c2d3438787aa11341f58041070e1b6a36ac52b07c90d5e43a80fd01e2282448e8357074a1c021abc87506ae108c2168a070daa2802380c4750ccb1024075435790ea03f45048701140e10c431a85df0daa280402c8a0b09b2199438b8c0906ae0c7c1f5470b80820cda36ac87501fa282421886350bbe01b45068655078e280c50284590a1e0dbc50586d50cc91c0643a8a0d141617cc38047038cae16fa380c6650e22369437889d08ccb21d4078891d141a199407546ff80e60222278c4f100211be61c084410b7d1bc622b80bd0ae60f92377c5990bb91bae02480608dd317cc2d886dd8b121b72299c429017a14ca370c3fd0b4d1b7e2d886dd8a46173236dc07701110ffe1ff8c0906a911ce21884728db316c42c485cc8d9700e4044801d00c10e76282839d06e9199606a86650d951b5e2b682c189b20b02327c0d70c9d1b56388869507011b4e34e86cc8d9f0c0c17c4533889e15c429946cb8cfa278a361c6c30e0914a619e85288d93033c01646c18b1216c42e746bd8a1e155a35dc4c1066d160e1b8839e8afb160c245857c8a67116c6d383e48173033c05c44858a0a14ca008c01109091ae62da85ce8d6f16642eb46b3896e0cda358c5a307f20d42357c36f07250bce29282f30ba51aa609b82808d3f00f41f5464f81a200b2310c4530c9d13be216862088df17a42774325807e36aa11dc4231b3101ae258806a82a7054c358412d820a04b2083c107047504c60828130825f04140974317862e0c92193c317064d0f9e1e983e6823b040c08e439588ba0e521f2c3d307c90f861e983e088b7116c23745cf88be173a074c46101d1174622f85d08b9b117c2e6439988ba0e621c9c45d07250e5e22e83968237040c08d468f8d3e1a3a339c69f0ce5110e37584428d071bac341462b8dd618aa353c6eb0d651a8e38f86a28c831c7c320469d8e061ae232fc7030cbd1a1638a86848d331c54389466f8e2a19ba344c7250d111a5639286b68cbb1c9432e46918e621a42343c7310d0d198639886608d271a5435446298dc218a2316c6f90c591216378848488871b7c22146918db6110a344c6dd08850ffe36b83fe8d0b1b541ff46838db20ffa340c4cb0267041409942c388b60b0a33fc023049109de2b280b704ee091a11bc433046d174e22f85d28cfb16346cb400d87aa0032194c035065119e60878dc28cef119c6d0433986320ce205cc3db0171048e0848122834704340d1447988c611e223ac46308e911ce2318472827b042c09e43ef87aa0fba1f5c3d507d50dd618e8374866b0c6419a433786320cda1a0c31b0681069608681a4835304340d441a7821a069a1cfc465073d0e8e23283a28bbb119c2ee45d988ce1762124c10f0491092e087824a848f043c1234245821e09122ebc4670bad176e23385da8cab10d432a419f821a067a15dc10b057501f6086807c8ceb10d46cf447788c610d423b40ef88d203ba076c46901d919ae1f685a68283119c0a046698072017a333c4530b62162432746658ade274232ac4630ca9185e30b86ae8cc71cac32cc6eb0d75195e2e5872a8c671b241fe87250c66038232ac3c908e9193e21385f50c9d194e14185c28ca30f141c8464f8a76170a325c7110b45188e311830a8c871c5435745ab8b561c3c398845f0e5e173a31ec5b508be0bac2c885ce87c70f4c1f1463588c611da30ec33d06a9186638986178e2a1bfa008c0110dc21872002c4670009184e60486348b971bac36745a18e621af211bc3d5046d002e1ea800a8aeb1374215805b067a0eb41aa455f8e061c022aec69f0cc514ee2d3828385061c8a29bc19d0d3114ae27685a68a5313641aa450b86e21132277c45709dd0a0e392871085030a0420b828289df16c42c483d3084215b427744f58b6611f62b785c285830b042d142ad855a11f2277c3e50d921b3c39286eb0e22) (ReplayFast.packedGroup 6 0x18a61f880bd0ae20acc15e82350afa31dc2c7c241016e03aa13fc0e30b6609fa1f8c16d0ae20b4c46282b311660fc4076885705d2025c04780a9111608a42be8d2a87e315f4159857105a605b445988c50116025c42b80eb019e09042c787610ebe0464173888b0452025468a822310fd04660758d4d019e090204bc2e90231025604b809501d6020c3644119819a0fc4071867b023203a22cec0cf01d5164e2d382830b91163e45982351189153645b8235119113c631486f6898f16ec195444387360f321cbc36f072d10de2f4890287ff17ac42e43458896176217cc0d30d9109fe11a82e9098e0fc213ec4210856237a130c6070c6a102413c41df88ba0cf41ff41bb8b66143c2e24195813203b20b6c28b1266246c0ca858d04c210840dd816d03be177c303827f0e1e09f42d3427f838e18f4138c94701e222920efc9331236065413081bb02da077c2be830d08ee0ddc19a8da308420c84138856d128a228c1748d6f190a167406c8a0484e30c8423c83a50da636042a68d3283bf06ec210858d12660a2c0ef85df0c0e2fd422b856d0b66169c3878711038e067431e85bf14e6144404389e083bf24cc14581df04e209f62b68bf484e30334230847908420f4c2c68933051609c407888a311320f1444d85f3067a377a138c4771b45077e23b847908420f4c2c68945108e24e449d856d01960f14275893d1b5e117419e872c82db0acc48d819504c206ec210858d12660a2c2b8823502da02f4065857d1696098c1a2866d0ce20c0c2e582f90de20c3c174847712e905b62b881bb0842163449982d3051609f431a840704fe1154138832107c21b1c6d2816d06061a1c38887270b4e077c42d83f1819a37420efc2350b6617842e382d70a2a210c44280e305d2077a13fc47908420f4c2c6893305160fc421b827f0b1a216c4758461088510de21083d30b1a10dc22b885b11d6110e06682e9078a0be4479867b067a1a0a13ec5df0c0e09f422b89a287e3108423b88e308ae09fe2f9871a84e315c42c682d308aa09f423b88e304e2145416b887684fb10842ef86070e36268a138c23511c6213c2d980e305d21a3c2e341bb92660b4c145857d037624d40788892837710841e9858d0ae209f413f884b08c203342f985a70e1e1c440e383e91b4a06ec465860708f211dc45e8271067a0f14460427f8ae210842c680bd01962d2c59b83450bbe11dc078895684fb257c07888c884e3115c37883e1117a0c8445f4261832a246c49982d305660a2c130893f04e218d4203827d130e15f44c285d70b6e09146e2427d9266098442a82d3123606540658959127e282c13e87350c7a17844c2427190aa10bc4ac858d0bbe181c4d283f1130d0986187847704c203c446f42619ada0b4c13080f11185098631a841b123603340ca858d051608d4174827306061c3c07884d9140e1ce20efc2c50b5e175a0cac933181e0acc48d81951266280a0cac93305a60a2c2be806f084606540ef85731675077e31a840705160b4c499806f017a323c13085d7190e176c2db85b9048a001c1868c7718ba31b411a826f03be25746278a2f01ce0834611426180de02f45048b3a832b181c13f406f87a636ac3b38763118e2164482823501c60ba423084570ae616cc162868b0d1a1a1c337827d0232110c390819504c209c413980e90b8e02fc05d858f0b2601bc02384ab09e1246e159891b1266254213fc5df139609fa48dc2b31266246c4a682b3180d24ce1878a0092370b4c159891b126603c444846d388aa0c84369491b856615f448d894901e222da4a4c2b3129203c4453494988ae15c421080f105660a2c1878477115617cc27a87270d3213642d6491b8ae20a2c4a98949109216cc05e830d05ae246c6364c05980a2a8a6dcc0f51185365e2c6828b1b722cdc2fa8d97051616342b6845707ca1b443398b370bea06546cd4db99baa2a1456a85711b7137566ea80f51145375622780cd0ae20f94363830301ea23246e8c2e905f1373e4c2893f130225646e6c5f508a61c6a6e3c58d08ae15b459b83e50bea1b444ad89410ce606526e2c56f12b208d42f98d529b87110c395491b84ca246a6e0c235061a34526dcc23505d235326d7c5f30b5936b615f8d0c9b5314542e24a0d941a06524e7ca83032a2b4a38dc56f139d19ae2b7856d14f5130e2618add0bd62b52261c5e10bea2b5a1f8c2eb0cd50f9e26185768693240c078898c868f109c6d4434587a60d1436386d11b4a0fa4312871101c20d242d4434587a60fc41f3834701c218c431283e90e360d121a3c347069a0fa438785a89b57033406588589b53108421788f689a311541f244cf89a2133c20c4da7927603c444c4da3912e03c449c4ad181e225e24a8c95101e222d2554caa9046a2b426d0c0fd1141075e25f81d68323135c0c84d9f916603c44a74d9b92b603c446241d783ae15da6ccc9411b2f03c444f4d958ae6303a6c9c93f1adb03c444e4bc98ae22f245034c178ae2115436a4a6389b2298a1f1c32107c5305632b80c098272f2447d4c1191d603c44bd4c0f951e23e2603c0f1116119ae49f89870ade16c433585ce980b22c407a894c980701a422d4bfb8b12163445c49899312216407c88fe931303f4078898897eb228c07889449407280c45042658ade108422b83e50da205b4339872704ca)))) (q (q (ReplayFast.packedGroup 6 0x1db21e5c02701ca0084328809d093212543d08a390796195423b88110c0e024440f852f0a4630e23d0c0f10ed11e762918c328797123424a84e1004e03940108651013a272c51c83cb010e1e7404888050f4213642888d868f3b30d4618851109b21e721e5c02701ca008404e83cb161620440488c2e8ca3272c24a848d148213843288803103a2a8c51c87dc9007123424a8a4109c20c645058a2f107a203441684d9064235f42b887c28fbb17cc18c8a0b003600ac01380210ca2204c401842109b236346be8607101e16242d1870f05a6071c3ee82f10d81194618c831d0ca12a8e18c831d0ca2206a517c3191416272c2878a2f101620ac1908d7f0ae61efa517ca39145d290621a83c708e928e618c8a0b0ada15bc3db4a2f891a1254270850f1396361c26c80f10ead282e218820894130c6424e848d08622742502c5f31b1d27462bd8208939f16f422649cb891a126428c80870a2d1c0e2b687029393114c2fc84250dc6067427a8748934b19ec640824d1895268e07c80f10ec1257e3b484d90ead25664ab8cf9036a339a4abc1af0366347a417c17f1b91128e4ab85f9094620bc41e4957894620cc417c5ff0be620da407c81f101e0c8441746178756187430b855a8e07115c38183e48d7b0eec35e49518bce06fa2e4c22312a117062e0843b0b912546288855689f3119c23184f912a2271c2fa89c28027004c00e80888677010425e833a92a703c446a4935926a17bc2f48a308247134c0b484b90246004c09e495188ce118c27c89c882a72d645d281b316fd0416082815282a325440a88b69028e2dea0a8c15102ba2d424a8cb79175e052c5b0494d80ea068a4a4c07f0059250658080f912d924d651c85ff146917ae026813c89f313e42f285e1137d13e64e285eb138113de27b84f91b86171a266c045099924ce0228132899b1334098491b80e60272488c867122203f4420486781f203c44334815902a2ebc5ce815916c1205640a8ba302ba2d6240ac15502c62da2409c815102600b2481c5890bd2173247bc8f718fa32fc1298d4291ef23dc6398259196923de126824f188d23164628259049e32da462ccc304a6351a459cc8919aa09646af46c18bc21b021b2c365096e00f419c46d3883e1b4a212c425114f114c22d444f8b12113a3ccc83309b220223c8c4d70042006c18c879900be0dac26c8790819f366c07e80ce857301bc15c488d9a1e346415f8ce68ecf327c66c81b1195d1d8e12a8c8e8ebf07fc28381a48e7306c4648417d82fa36fa398cd17197606d46a846e58dca1cc468981af196d1cc60d881b319451b966788ce5036a326233dc67b0dca32e412e8c408dcb096c12c8c768cf73524638825f196508de218863482db1cc433d816d1146228415988910b1a01bc14584530bea109c11986e30dca1a5434c85a705be15ac44b8433046e082444c831f0772143c1c147318cf603f40b646b98b121ae2228c45108b51cb6247849f0af51c66246849d0af518862d986208def11441dc845a8d9310fc04883948d8f114c2288a708d1b1a34288850f13a91a36538851313bd1a0e07889468cf701bc2188a7e86fb11641be467388820e4a1bec5b10a1e10c431a85df00da0e941b786e90e661a540ce837d0e2616fa338c36f0a460e0439885cc8cdf15943764567848a15a42b385d68c93088c4ed46298af613041f545038bc216c4227c5a707da1732005c43300150dee02083ea868f2f8406c8c5085cf0dec2ed416d913e01bc3dd87b902da034e075859d0812034c07683eb00e6010401641d7807e075a0b6c0f1128101be037816d068e0b9c5418a7b0566290454284570ada17cc33e8711033a0b4c0f68a4c8823175c20885d8868f03f4173c06f02da0acc14588a1113e227444888a3068e113c2c685f50ada0b9a1f8c44b07210cae204841506d502560da8c9c80df0254187806e85cf169c38c806904670f0422d40cf81f2212a037c23300de17fc159823300de05b41a380cf05a615f42b88d7b05ce16142c68bfb0bb6229c2eb85030b6e09140038dad1aa50b9e22785710516169c38c806908b60c340578d3e84cb18f40ee8a0a8233163438d40cf8466033c229806f0bea05b41a382b305160b4c08c8c050b1a1c6c6dc8dce82330b4c2be806f019e15bc11985f5061e323c1458667056616741208d5304a62aa466e832b030216e461089d101b2230a067c23301fa23ea037c06f012a23e2037c2d300dd025607e823280df08cc15982650afa03f42b9828b116a01bc46388b5046a1d943b480eb01da046406782e7048222346e08095062f088c4404265846603f4482423382da0acc119828b155623fc5908423017a2cac2b986f10da219cc16989ce846705b4159823304ca15f41698b230ade2b2c55182d701d62874067824104463702132c16d046623dc078898084c7192418b42338c520fc40b682b304ca08cc1698ad4846715f42b883f1017a0acc0b6862904ca0d1c14586f10da219cc131823305a6256c6cb8a8c8cdb03c449342658afa02f41a382bd0ae20a2c1868c6d190e09941748dc71315099655682d70b660992314c3f1017a15c40b682b3051618a42be8aad05a62a342d9830d05ae31b4132c26513d518a631483f1017a05b42be830d0ae20a2c636830f191e0b4c56a84c305ae0cac4fd85af04c9) (q (ReplayFast.packedGroup 6 0x1cba1e3ca410aa90cfe1dd845901e22dec37e85c90a420cfc619869d0e5231c444a433f86da0dbc46883c7067d155607888d90a1e0eec4668ba301e2236446684d9190a0d5c2aa8a3585aa22ea2aac0f111b2233426c850f0776116407187130e421ca431d855f0aaa156c2908a3511b62cdc45480cd05d202a40744b3788622cda642c50f0776088c5bd86fd0ab531f61d483949747300c4694b7b8d2a14545bd8ba306fe15ac3d388d298ef08dc4694a3581e228d444a471389ea2252382c56f0e091be634a819d0df11aee151829914750dee218837b0d751a2621a86888b5b1a6432185ad0e260d42639c4d90ab531c62b78a2c98670eec2898380975b02f40cd4abf8b6216cc55f45a78b1a0a5c2d34b4f89661382546c56d0b85064e243819292a7010c4a980e501e6200a4e7c49d09320c744e74a7f891a125427044cf899e1382382c56d15011b5621086d4813701cc024809a89db2dd45a782531759010e0218a8d14fe03c447d845509da181c23b88e309b20c8438282d711051c16111870489db010c53f80f1121213b452088f30776024440f82f105a62322276c043151a03c4484858911f6238c26c84ed1145307619088c2980f0a8c14c8a44977716242da82f10b552dfe2188238951b29fc1698a8c95af1c9422646bb886208e435d85d0955f359c690854b1ac52aa60788882951b10c411b84630472181c16b8563070d29fe0218c06819310bc06480e0870701f4226437f86fe10e41c142f585ea0bc41748aae85eb2b5c17a8a8c8cbf2f3c32f4a63832e06342698d9c8e2f14ac39446c181e22182359c35f0d651926078886c8b7f0a4c45c408d891202322b1c5630b7a122439240438b7e1924619804286f3322c06c8c1c8087143c169837705ae146c021806f14fe0c3c21a8d8f09d215bc2b68a631b11010e28780430c0e35a46468d8f01b615bc2b6889c8087010c2b7856d1502292c5bf81ba8087143c63984610b822eec645872118e235dc1bc80e704b233640218435148211d436083a511961c5c46040438a1e0ddc13e80431afe31dc51a8aa909b222f263bc8fd06422392639cd670ade15b45408a4b05e2355a638cc8b01b6359a5e7c0db01be2f3a627c281050e03441244c4b9a3e35842a08d649873088c69d4c3585ae146a619c57d0b7f1924218823700da08e42e882d30c0e0e942b5831f0a1e16fc2d985b101e2232a2dfc4590706198c2df4c2f918a31fc6248c23849a31d2445c21b11152ff62cc85da974b100c2264867826e083a25ec4bb097a0fba32fcc7f01b22ff2324c0e50a1e0ddc16982d70a36197c6468c231ad20c3469e8d79019e19240dd82e90ade1c9c6cf869905660fcc26d88668cbf0ddc16b851b05a6143c22c8311061e03c444f8ba510fe1ca4111865f18d6347c12c81b89847036c44f856f049e09646c78d511b6a336a60bcc2101b2323a600cc8301b23002397c4610e5d1b0622c846101c616cc360869106de23d2607c5010349301e0788900974b301c4498ba510dd301e2b784f5145a21ca51ac4590d8128b628a85c085ef28d417882f7145928d656b82ed14692de62728b78980b12ec2bc481d85462072314c6290471300e2b686d297f7318c06c8be88e2b1c540cb491d8d3224721fbc3f707292f8650388a28d8315bc5bf81ec86f3224c44e88a501c616cc17883790e661b02268c0bd0ae213425d7c56d0ade28fa5d2c5b31b511c5638a80608d730bc435c4ba38ada2dea2d2c51507010e7e2c6839e86f306746d28459084215b41f083790b492dfe39082f1038e1b021bcc3790b7d2dee0ce869508b2145437c4b7980860fba5b4c56f15962d4614183f296970c2c29b85c0872f0eec29383970d861af21cbc527072d1c7621d871c966f16642ee823907d613043924acb8ade143c2e047058776144c1c1855b0cb21c12276c42b08aa0c842b884ec9553162422c85b10ade143c2d182830b7d2a8e0788962947328e42b7856d14b128e652f857115f528be4b680f111b127460d484890aed267618d83d70831260610185dc8ecf1d9c4a8c951036a06bc68449519a7606cc675483f9ad6320c1ef8d5c905b04044c044e78842139a344c60b0c6916961e984550d110fce2d283f30b5904fe2c484590ade04fa40fc5890a46174c18083968e5f038c397470388421c0a1cec42b08aa0c842b8839c85c30b842c484550ada04fa40ec42f017a305a409c0f710b520462028474901f03dc42143e388aa0f8a401c0f70202215a3d3c31f1415140e2c48502837711640dd47178bc61c5a179c59105e508ee148823a8de316c44a846e782e226720bec03b02f909f6217827c8207108c378406b820601aa237c45f08dd174621883ea8b9f148c33985d08a7716242e742c385860ef4373852b8abe156a1cec52b07c10d76226807b80f60e72060c5890a7603021a0c04f06ba0d02301c319093a12344e845fd8c0617f42fa87f88c071ff4301883c8f3f1e7c3d3851310391ede40187b70ada1f0a401c5710ade20b20cdc57303351f76601872a8337066c1f2479f8a1e14443cf47a189c21e646c3479d833a16fa338c50f0ca30e9c33843cb893a12342bd86511396126424a83cb0f4228bc28784770c0e14bc303802701ca008404e87dd1472209441f80910f391f7661a80e71aed0f2e1e587a181e2) (ReplayFast.packedGroup 6 0x4d407046cf81e224aa364c0f112591ace49685e112551ab607e88828d271a4c42f8a228d4b08dc03744f187161aca272cbfd0b32080c62744838082120c36d41d5806a0752062c3df01890cde020833709ca372a26fc4df09e20172062c6a501891aae2b482488d1703ec47645dd80720182225c0fb113d10663008042875b0be420c4399867a0eb41cc4413809219a21aec0eb0b760d721a2c34508250a06087810b0501105604c85dd08960e8c20a80ee8cc717fc68446178ae20a8c36a438186de0e022d2ca4f0a4f353456c44f5936a1efa264c5110c2d11761ec8248887b115428789a10ada1be438843e9945a198c2d2439f8126149a066c45d0b1a03341cf870f0b421b241f443f58a7a17021cac6ab0d5a16840ce8395087213d21e3c5b30ade0a7411a858d078e10f423e871b0e420fd436743c78b1a0b1426483c70d1526e60528bf0936f15cc58b49af936a250a3dfc9af12891ede3db87be936b26d44c78573130526d62b78571130926ce6928d290a72349a4d7c56d127d26a62438c86933f28e45828af90ae629723dfc82b0f7e15cc41e4869871a147a273c58909cd1c2e2c48c850d711a8e2f98a32864f00bc253834d07be0c9c35184de839307240be46df85920922357c523076616c435e86fb0ce316840e386af07f21732228c4590ce1049e09384508d1f1a3c6ad830d1a591a3e18783111a310d7620b80ed06ba1772342c58d07d918c62d9868f0b8517f62dd82d88be312f41f78239071e10cc38545258be218042ff85e91605117e2fe843f8fea20dc2fb8832869310fc1a485e117ad10fe07c83ff81fa0ffa1d4c01d002a017a1a9c4af04be00cc08d42f38952046a156c147023508ee4348d77137e03ec07889b5122609840f189c7136208ec4dd819513520ab437d81c705e6178c4e242ad9aee26fc11d89bb148226dc1df82ad10d203ec4da80f1122608ec4dd8195135235dc4df8261138e149410d8479078a27144dc85e30d790ab643480fb136a03c4489823b137606544d48d77137e09844e385250436177c2ab89c50a22143c1568087137108ee6bb89bf047626dc32a86df13721ccc1b783a9138a1a5422c899e847721a407d89b51aee26fc078891304c2271c0f189b10b22032c22f842d00b20cf41a983e90d0a18c439a843f137a08ec4d7443f90d203ec4da80f11226078c4d88d77137e09844e382d3046e26cc2ef863c86a70eb419e835310d203ec4da8d77137e03c44898261138e10fc291839286a721a407d89b51aee26fc078891304c2271c0f189b10b22032c22f86bf05fa190c39b86df136e10b402c833d075a1a141a983d3063e17444de46df90d203ec4da8d77137e03c44898261138e078c4d8859108ee177c36f89c49aef03f443446b58d6a0e0267cc0fb101d3386670825904a6352a670cc83049a31e246ac14902ae3382401c803109a03e446a481f804e006c04445f1903e17c43028b2c903f33e457f43a7874e207a556c5f315590fde2f983f6948f17fc2fc89c48bcb26442f2898e87ef15bc1fb41258b121634523403b8076049203cc07903450ba62b2824481d3038c06682e901d135be28481a89adb11a44cc4d658c0e08da0f3c04703ce04c26b0cc4304ae331a4a9c2ff12a60a526afc5090349323e6478d6b04b233722c0c3d507b216026aec017002a0b240e081a91393125c12446f181f60d5a1f6c4271b9907e61f686f0811f023c0fc49ab88a617e44d542b985720ada38fc5fb03750f8e20f83e2877b0ef44e444f787661c7a279c4f309ed1e4618d87908daf107c36b48758b3221d2209c4130bb535362b98acc87cf15cc5dd433187ce0cc42bb4d438b6217122e9c3db07b2091a2e7c5d307f2173a684c5f9160933e658385e5160933c62f785f9121133ae2fc85ef16611aee35d8895052622a2672c29d054e226238ec3b90e39327622984f493330f5c4cc4baf8a421722553cbaf154e15c452246a58c5a1a924d5c5b30a22171217dc29d05f51bce21983688a171194285433386660faa351c6a30de50b0602c82c08ab71444111855a83f30bb410c819903f1218e26c82c285530aa443182a111290aa615182a91355326631182de9923010c43c45ab8b1216aa60ecc1d117d0a9614e82a5054e2182644c14d09991b0e0218aec87ef0fdc388819d1595149e29386c28c270384309861c969f2d3c2598c8789221462642c7350d32168a0cdc457033531f624d8518975b115c5d64c71809200b24d0c42113410ed62b683b498671c5c2e04c0987160cd2198c33107dd2eee28885c0974704dc5bdc599050d2cde31183f29023115c0f64583878a20442c14b23878a11d20c0c181023d28d604382d88d871564361839891bb0ecc1df88dc8e5f157c39443c787ea0f1a2d6c4d908561a642d683f905bd0ed61da872e92a70a5c14e82a711210cfe26c833e87ef0a841fb43e186420f82397c455064213642aa471386de31f21f0c42108aa0f8229dc53b0cd62a122aac42b0aa914de29b830a8dc316342c946b188b236a229dc66b0ae22c8a19fc58901c60bc42da8bbb0a761ccc39a84810d32168c12882c48087010c19f89528aab0f843668da518121c44358433f81ee0cfa1fbc4db07e50f1e34c86e0867f155407888d90776116419f8357078e23441b78091146a1c4c39085a107ee))) (q (ReplayFast.packedGroup 6 0x45607b805e8057017c01580f10e99017e125802b03f21d3415587e5022a35b42d7805f0fb20a9c0f187e914121f142fb87e10b1a115c18cc56d0ca6268202fc11500560aac0fc87e508d2017a0fcc2d3077a0aac08a883704961d8421787f5087e0a9c1e587d10b1a07e44148b35017a1eea0fcc83706320fbc6b6856b0b76169c0fc883a8797078c08a43bd877a102431a83ed0b760b4c30543bd81d604521d8c6bf0e6a19ca155c2ab05a600ac07e874c8557040433d423d855608f208ac24b022a06143c083b10e321e043c485f50e7a0c641f7877d0a661dc208ac7891412092c1de877700561dcc3be856d08ae17dc1f685bb0f1616241e589a10e22067408a43cb853a1dc21dec02b05a61dca0d0c4570341085604e8214875f16ec2338998849700ac3f382d30ed203ec3fc402b8056092c41980fd0ed1092e01587690056092c2c2432b8ada20a217ec52117f900ae17e89a300550bf601583cb05f90af607e878084970bf423482bd00bf0f5c125402b85fa0af41eb802b08c6017c125c261139d017e17e802b1412061424c849d092a12343be87890af217cc2b6805f0ef229fc26c8d8d0c0e14bc3c585231b15017e3c485f308ee1954303877b08a21e2a015c18500561e041d785ff084e1e24229845b0dc6067464e877080570bf40f186650c06017c037849d091a15e415e802b0496006c16b85770f6e18743d687bb0e921f0c2c682990c41017e246849509c60bf41de89cb04f2199418c801b0042017c19583cf0c7a2c2c26d8d8305ae1e7a26dc4db0f2110960438518879317a427b43bd88d20af41eb89ce85fb0bf41e480fb0ec20ef423b85df0caa0bf407d842501ee1cf43b687591412078c22c850f0eba1a4c3a5464b8866082226ec56d083d10963b480fb05f90ef617e864b0c22061418c831d093212742508495091a128c1de8833101620f41d784250b66114c371819d0e3e171440d850d079e0e421dec4dd0ec21d5c1de876c89bb1274250848d0932125425184dd0d1229fc2b787191b1a03fc3cc468981fe1eea325c463057a0f5c4e782fd0c96202c3008757101610bc504880d100e03cc2b688110ef21c9c0a086990b4e1f2a325c2fd0c96078c50480eb081218d42ef80fb0eda1da43ae874b044a257c2b6829705b62cda325c01b0042018453f8185093a009c246809d141215e432580f30f0a1e243be805909b215b460d464b893a12342bc8a7f0eda1da439e875d0122257c2b68c308b0b03c43c243c982020bf21b4c0fb0ec10bf60c282fd08ce1ab43aa87f906320c6c3fe85b30be628243f8858509ae13643f5843506d20f243f6850f0e0602f43d945858ff21ff42f98a090fe215b422b85b3085e0ecc2e185850e561c9c21a86a70d320b043f54585885e107c2c2858d133a03c43e480d50eed107e2e1819d0c950bf635681850ff220042f485230b6a240c39a86430e6e0bf42af841f0d121faa20fc3b30856136419e841e8d5b19ec3fa409f841a027a33dc0fd0ea9187630e867b04a209546b041a18ae6068231ec319063a0e4226ec0ff106d0fb62318998830b06143f780fb0eb5061616987b50fbe0614410849d091a0fb43e6857b104a0c645058823084e209c2b785f5193a114c395872700d21a6422d83a509ba18f4151875a8c7b20942fa8d6b07e60c442a88d2089bb209418c831b05160acc1f9879309ae1374379880487db1c6441282930b1a0c64505882307da209a30ec67b134a093c1298cc6830b1f7c41385b3104a10843ad85f3175900ee0c2803a89ef17fc4e143b58be60ed220fc4f70c39038620f80e107c516464628c7e83bb0bac2c881dd0c7916ae26c85aa8ce70cf41d585230ce6240a338c2290629099622683850db507ae0f589ef155219c20f5c88304ca1b3a0eec1dd03d509964ef88830de21ab45128a271106032c09a82611456099416989fc83d7032c11a81ea8d6b04041ab467183c624aa2e7c1c70b42148c1d985ce8ca319c439044518b62116428783bb06de148c33886b486fb0df4228887686fb0df422886508d270a5c210856d0dc119463a087450caa21e421a8357026a290423a887b074a089444186af110a2204407814110e20a5c2c6843d01a621f2228c37d0de10e9e10280ec86fb1a4c1be82610caa04d40f183a7142a279c43c8a1701960b4c4fa826513a90e9e1be8261026a078c52084511456289c50d82d30daa0e9c04580ec88a311640f18261026a143c2288a2913da28642d885910ca1114622c81e304c204d4228888513e210bc169858d053227fc38d89e088a311640f181350b12114443d89bb05a610bc4fb871b13ad11462c485b108a11ace22c865086fb10d432a81350d6624ac490863508b22904494850f0c0e248c496837d0dd216c449287330ada1e72359c65501e211ac09a887900862202349c877141e04d4078891f04c2078c1698a1113ca27cc065826513a504d63df81350d2622142f088828d2703c43df81350d66177c50086928f7f04d43df8a2890bf015c5f447bf8bc6289a09ac13506ae03ec09a8357110217dc44141358d26098409a87bf125104d6349826110be03c409a49bb93d20a6443d485f8be624aa3dfc0f1110101e60fe8078850b0924142470f81f203f442146f98ae602f4081829114191b564f782eb13f904d62f9888281c3) (q (ReplayFast.packedGroup 6 0x5ac2f5400180122df4096800916fa00045a981d7171e00ec2a58b8c801300045a981cb00022d4c0188db700122ccc0008b5300622d0c017814302d205ec0bf8b7717062e3402284cb007a2e1c1a6805d0c4e36cc099826704d61a845c0403d80020c945a94031972e00045a98031170605ec01e8dc9171900f65a1800116a600c45c1817b1b7a2e1c1ef840b0802002426b836b16662e1c1a683d501b2237a018c00916662d0c017800116a60f5406e8031028605a40bf8b77171a011426584a70b3e0c9c5c3822b0686137a018c009166603740008b530892111c1ea840b081a36f45c383df10ca053c0b38b77171a048c15d820313022e4c1d188fd0a4623ba004c00116a605f400081cb16a500065a18001167a00240548b7c80130734028400180022e5c01883d907aa018c2bf400180a206b40198041171a12a412f811d0c7e36cc0188001170600245c3804d16ee00f40c38046807b01045c684cb029600c401e863f1b660f545be81e7167a018c19c83610aa22e22031c48f09b5011e0208b8d0996052c0318b3d008e04c40fa8b8480c700c401e8041171a0f54024806306c22e242a48106809b0f5c1ed8031007a042c026802d00fe0142004c051035a00cc0208b8d0952097c08e86471b761914316863f1b6600c40008b8307b20f6c1ef81d50686019c0a1817516ee030c00480b50d022e041338246808300c402881ad00022e0c1ea818b06ca2e1c01b84b1168604bc5cb825f023a191c6dd804103a901ae3238dbb065101061a180668063027c5be8001170601040c48b33006201ac15d8b77029204a431f8db302b20c34117406b967a0294599404196662e340208b8d013e2df402880a1171201ac5c985390135028604f8b7d03b60142035cb3304da2e34599815f014201ac221409f966602b4599809f014e2cf204fc09f020a0d0c050839b079d0416599809f00822e341a1803102ae04a431f8db300022e0c5c9816f16ee05dc26982070a7a2e3a04fcb3302ae00c409480a7167a18fc6d980a100022e0c04f8b8d00d6110c5c9816f0a7a2ddc0f08b8e80d701440d6806a813f055c0188129014e2cf431f8db30a822e4c04f8b7704360412050c0a102f22cca035c377071601ac5c3417981562df20b7c1e919110286599805100022e0c0bc816f0312089c5c680a11712076e2a4809a814301440e88b8f0892111c29c80a517262cf41cd8115014105e620083130c6905be599822f02de057c0a48b8d16ee0aec136416f806204a431f8db302b209b2094c051035a04a46c8415983b608141008b93099a2dda04dc1d1171d014604d814302f208c4028409b813605e40ac805100022e0c0f28b8d046208b40c3816f03b62ccc5bb81050c9a190415682f283cb0624118404187aa01020bcc05100020c345c14159972e0f542be405187aa01442be8b9680a32df40bc81b5171e07940a18159028a055c5c68b771666042c26985eb09b6014410941e5855a0f5419d8b8700022e0c0f2806f07aa26b41ef8b42855b097c5a141e587aa0cec5c38b4307be29641838b8482f307ac1ea817382e615cc2b78a1e82e727742b689d880a30f641eb84b3121501061a1834d069e2e1c6048b8880032d0c06d800116ee01045998b4303ca0f5444e805102e221840ae8b8d06ca2e1c1ef812f172d01460f2800116ee0104599804d02160f5c1ed8b7d02aa21840bc82ad08a22e3c0da8039129221ba020cb4303ca00045bb83d502b60374430889d00a22e5c1ef8b87055a05cc5be804109e202b2156cb97171a167c450405183ca0a2c5a180dd02b621840008b7702220144136c0a516790146029810b07ae0f6c205840100a201cc0168041170e09b415d8b8d06d60d3444b426d87b20f5431b819683cb09645a1412f896a1602096c0ab166502b60568b88825312942578581172d00061ea8001096212ac5c3810786762e3a000c0010c9a1904206828b081e04a41438107055a026e0198b4280031034145840f02520a1c0838b8504da051c1ea809b0c7218fc000868102662e3423d82ad006e00c45c38365166500060a383d50002011415682f3166612c45c68365170d041e12685d31701026e5c2826d028e11242238107025e24cc0ed81f516662cf408a809a820f2e14136840d0516103c0948287028e1124223847f09ee2e040838dd9001204b40f282ef05ba0bb45be852d0622175c08a89548a5b103c075894a89ef1034145840f02520a1c2e944db80720f5c1ed807318e112b62008ba488fb1a2c57744518976160221fc3d5089910b62168a870bf62972216c6010be6297a1f0c56d07c1027e039839b00a2027a20ac5e30d5d0f1e2fb83c68127086c049406b806e01aa1fac5e90db90fb6149868483ab12b40ea43cb8bc21b6203dc44700f50b0621582c082730a0409c4397885a184a049c093072d0ef62f986d6865717fc4314301885e1c3217dc5f705f50aae2fb847c855317cc56542a588ae265a125c2a5055107e62e68301073106162a183f480bb037402e406b8962098c035412184a6095c66e411588d2113420780ea802b04846df8489002a06a204ec56f136d017e296841480570cac41b4027804e0b4c01540278056017c072824b030a1274013848d00420aac08a87fd0fea0fb450485bb0af21fc4400856d0bc20274048860b1875) (ReplayFast.packedGroup 6 0x1ac45918850860715cc369429781ee03ec424427381ee03ec42340ef81f603bc482423d885e1342077c2ff0c1613742ef80ee80f716ec11e811500f603b2077c0fb08d61064063c141116e163417f82b7114623ac0208463044a0eec14b83d506ba23242a682db06160c1421886970d361b1418185ad04e6238c06383fb148203bc19c88f2852f01042be8be111f62ed4210835d052e0b6c464441991d6106442d44dd89ba139425b85bb070b1c041c2811489cb0bfc51a44df8afa228c5f0854d1a91137617f860a89b716d42d544cd95ce15b41f08da50e2219f40f18a9885f71b0c4b64105933e078c17d829913c6041455c845515750d56021843a85f728ec1aa84cd1525027604e8a6e80b716c42c4805b05f5135e1b7836a87cb16cc1b242e19196239445288fd07ca0a9214ec4d7053a0b8467244d78b12135c22c82e1099a1c6c46142e1913a0b8444944d79132133415d439d9146238c47d839d11d5133e22c82ba899b16c427382830965132e4b7804315dd111e223884c896f03ec40944b388ae2a32257c96b01e2235a253c0fb01ee2162060c4570ada108406040b7816e09021adc07506b510de21b88fe889f113c25344ab895633ac59685e3165512ae2f485ff0be62cba253c677094d11fe23f8a310bf228da23fc5ff0d4511a623f846915fe17ec59544698c0211a2254c6771abe1762253cd6f0bb10c9e19382ba834b06b40d2447f8c0a198a234c5f316010eb623483ac86930d244c4447b898e036222ec005056d113e0ff8507076f06f40d342ab835a378a153c1ad06490a6e153829a80b70a0c155405780ae213c02d8840829321441db884e80af015c0a4444981f61112223c8cf0086235a222c85110aa0c8442744438ada2d4221ec0fb10a110ee07888ce884711646a1441792ca143c4b642ed882e0bb458d44178a22143c509441191d2214435c88be881f122c6eb43b18a1216f20f2c5890b6213720b4c8c90b620ec20afc1e502be06bc0b4440d91a615b446b41058b622aec0828abc881716c41b2414d829a325a1f4c5110a2623aa1f2c65707c10f6e2b98a0712090f6628a86d287af0a8c1488ab2879f247439343b1917a029c460435585460a520fcc5b10b662b6a053c4d908560efc2c481f907620cf41d18643014e0d5216fc42b05be136412885a287931cbc2e243c79a2e094c65843a389b20e8a189c4210ada0c4a1d5c3ab18e50a5e14b86230b4d086e1d984d904350c7e2b684d9077e155418f83910a1a30ca1d1c5230ab21bec2d081c70ce50e7e27a89ae80f7111403d439b8be610f21c5c00509c90dae22c83e885830efc160436588462eb21a7c0bd0c2d0d3616d83c6854f0a74153884680830a74020433981161c4a023c047099d0c7619285d08637011c27042d186360c7416840a5814a1042193c5130a1e07aa18cc24f0c610a6e4a1829b10b104ce1d985230b9e04ca189cc1507c90c1e2b98b2a840b144c2888b1c80bf017c2ce80270409017e02f8099060d07160e28c0e860f105c07742f7877e0ec4321842f00b214a210dc33d04350bd62c4850f0b62178c35942ed8a2607aa0fcc52303f1086e10d839e85cf06cc69e42d18746009a15dc2bb162a03f447342bb85760b443038ae901f6239a15dc2d10bbe0aec4bb8b1905da2ba40f182d311ce2a6c1738ac285db0bfc30582d085cf077453642d1857628044bb42bb81e2239a156c5391a390a36171828d18f632f41298d40850b318c69082571a1d037606e8d4b1976096c6a9426d84be3452135cb3f16b6095c5b8426796ba2d0412b8b7281bb037466482551ad508ee17a894f12b60bac4c6423180ea06a2117cc1d1179081e10382f712620bbc4c641e583ca30fa115c1af1a41084e67681b51a15079e65081e9196105860f38160840f0bdc4ad42058e4603b20b0c1611949063e089821f1949025604a818e840727e417889248403080462a8cfb04ae33ba100c20118ba093c679420184ba094462941f5834a068c244861a83e705f46ae857683d306bc0d88cda831f063c65341e792b2326c0d88cc283cb057c0d88c4883c3308c2c8409b99c2026c62641db836a32320eacd6f0899063e69381b319d1062e1288b5a8313097c63181af18a905fe647817f04b60974626417f9906097c664417d8912122c33f81a882f3356463d825f197905d60ba8d18812b025466581af19fd02560d8809482ef34646ab81b5197905d669582511a2105be1228241092e008c0d44169836631aa0b0c95719cd057e62d8c51036a30f20acc04b0741053e11181ea82970f1423c414980b2243a09ec3c9047504ce37d855682631b04486412f87821f72050c0a10d6d04b63248916825304a452389be8253291c2f989c0824f049c0ad81611955049e68e81571981048e3058478823b10ec22741078b760b42082c58906310376126825119b9036640180d901fa03c44b440d981f6200a06bc6110ced030e23384650a69018e2fc8062816b0fb444040ad8be623e2052c5b70b7207cc17340a18b6e16ec2cc8c4f17fa135409e801f01ae0a1204fc5f31311026e664824f1975018e1dc812703750176159818e80a30acc5d1404d854602f42b88c80808f12dc25a8208808b0a445584041854e228a01ec4310c5100ee2b78573154900c61ed845c805f143c38b871e8013))))) (q (q (q (ReplayFast.packedGroup 6 0x181c16b818f1672000c2ef82d30622181c16b818f05160a4c0f18a03053e0e1c18e865501e20b7c489438783f2177c1508b2706ca2a22150c5df1406102c54742938bbe000c16983110c0e0b5c0c7865505260a8c14c8c07139a28f4111851100b213645f88b4f17dd0a4e2ef800305a60c4430382d7031e195419f804585260114145829305420a4414f831d05be26c219fc3d715110a86149829108162a92149ca4f13ba290c53382eb04462faa0c7c655050e10c4591829303c604cc150890911c623240c788f2854304cc18e828b06d60a840b4886d05bf298c5bf41698b6205a4162884f014e214a162c5890b6215bc07182f10d721ccc39a8481033a1a641628bbb05be0df2099c907110224144788339062e04ca149c2db05ba0dac14988b911560cfc457436b912e229444d833f8b62029a16dc907118e220448288b511e20c5c1758132850f1954145815703c60dd413e820d050e242445188e311920cfc42d428784fa0b6c461889d10aa23f419f88de841b118c591858308021014203840906c60a1c28284d5041a14c216dc29508ae09f418c81e505b62f8a18cc8cb110a23d447282a50446144439783aa85b715b422b82db08de0bc40718318852b0dac14a43758afa228448288f906720c5c2b98d2a82af064415682dd02ae0dac14983bf11550dae1df889685bb228c14988b6855b227414988b082af0a5414988b910e2055c4554295912e2294437815789b2055a0c8c57d120e22844638905116a23e418b857305d634aa096c6bb052900ee4b582a3126d000e001812d028200ec0178191056e0b6415682dd000600ec096819114690ab64cf857d039a0daa001c02f007604b41568a2f0b760b542ef846300060996218838680070d5c1118511133e15f41fd85c10e56172c001851f06f1000e1ab82230a22118c042865504ca000c570810314a509964348bbd04c90ab6017803b025a118c16c808703b201fc156843106f62dfc3148a41011a16dc1ba843e855b11ac2ef8447133e15f40788937082e0ab44b3441981e225aa206cabd14ba0f9457c43fb88d6235c223840d0caa17044668729077e136429543f7888612ca17cc2f901d50f264dc8c288267144409941778a4605da1b6ca5708162bc21aac4cb160d0ab605e8c8a84e32bac1aa8964831f16d4053418d926e102c4b34185887625920bbc8d115e2295c2058af2824b049453041578a22115c2ad872f1a8504ee68c81771aae152c6f18d54825b00ec305412596122bf446d80a3957e0d9201dc5df06220c3c303803b1412028c5bf872d01a5028e16982d70076028c092831d07aa118c138813b030a0db42b7812d011a158c0d5838302c21b22096cbff1a42331c0ab812c830b22140c7886c82770b4c16b803b063a049405182710b120634217836d0ade0c041af85030e2202340c9813b0a4206740d58c4b030a0ab21b6c1eb031e03c448a435f885e16242b783011a42140c1af8710831b0b4c16b803b063a0494051827107aa118c1b6808d0ac606ac1c1816103d60df442188730b6206321b6c2d306da0dac2b7836e84e309c40788929031e244a138c33906d9049601d843114120b5c16983c9024a18a424f80d2824b049413843c985ae028e18e806d01461742092c12501e22464486822310bd0496449884705e20db201dc03b02490eb6026836f91920bc442d42038ade0dbc1014385910a239428884d91ace2d3c6b143398672216201dc57d05ae0b4c1c281e301d602dc01d83ad03d6137c1118bfa807700ec5988ad907922ac201dc36b0ae600ec29388f903ba2c9a1c2c57d070a0eb45e4836a879f03c45f043ad8ade0daa1c2cb3b0afa36541b5cbff01563482092c2d705a60eb40f183cf024a0fdc1c2814f14a229141b58a8a87ef2a0452583c9147d0f3e5448a43149e0f26175836c875b2fd45018d93018209c21c2c42108ae15b406085930a2227821b7c3cf17750d7e0ce8184831b0bc421585aa8147065c0c6835f09a6028a1b6c68f01562fe21b5c2eb0d1d0d6602c89728673241c17888c6863f115c18f42db8b6221cc46188c10a22115c1e483fa80070efc02c8003045a2fb2079c0f3127500be01785df067209cc0f1895306b2195407d88a11126224444b822505b6163464c435981de00bc19c827303c6254c2ef80fb1132224c4488225037706ec16d853686730bfc305819104e600be01782ff0c16064416c8087067215f417f802f0c16078c0c882d9056e078c0e9858f0c390ce617f802f0c16064416c82dd84220dea113c8e9117e0d344564211865e01b42188a0907aa2dfc31485d100fe1cb42ca8359075906462dd838500f50526428829b10b22f8c5b4402f805e03bc17f80fb146a04de32a82ff0bbe0b5420c880f11ba03dc14d885917c615bc1f986190ab500be07782ff0bbe03ec112814905b203dc253843d10960a6c2b7850f05520fdc1a68b4b0e52210414b82dd0abe211435e8227026e148410881c107760644017414981de177c17f860b01f60b5440785bb067201b423a8435095a0db407b843d073e05241b5433981de177c07d82d5101e0e9423880f7094e10f42b7836b08820dbc19c885288330dc41e28b230b06048c2ea84ac867303ec67c85111646290419c88510e5619641bf837b08910fee29183b30b910d7628784228673) (ReplayFast.packedGroup 6 0xec49b896b12ca0aa41dd87270b5a258c0f2806c80a7000c01e804700f6083410882d8805f00f4063808b008e000c02985df005e015401d893712d603444b34055826e014c0a0807b041a04b42068435085e11d41d2805514b22aec08c8a9280ab034452a8a3b0b1a0e6a017c0c7007a04dc04580470006177c0778071041a048c52083a50a1e0154017835705aa028c55f812514ae17140bb8650805f00bc530819b15e904de22b84ce81df06344b7403d81e2000c05880c70116011c02985df12d600ec49b80d1007a259a068c42f08ae0642063c08b008e031c57680030bbe11ac582860b01a205041068a97086a163423a836114be20741f58afa818f000c058808b008e0ab2058c6550419022e04584a708d6177c04580b101f6031c0c780f7087a05241dd84590a1e0aa4520872b10a619641c040c7845e2412058c08b02b2000c2ef80c701f603bc07b84a70caa04dc425829b17c616cc1a683f7052e21542cc84310d3e02c2063c08b04e502c6025806081170564001820d086a19540ee807b0282254c23a83a50006177c11280fb018e089c04588c7037622d2045c22500a60aa4395862b01da022c05840c7818e24120eec00302b2083432a814112a601ec2ef822503ba03ec44c88910376224a0eec0fb1145066e2b984d6832302f40818633069d0566023860a827703dc1cf411d9232210c2058924817f250c20589828097012c02783a0809b10bc2c4834f0ae20472022c04512c9011e16b82d30c0e0c3c188804d008e2a2c59881eb12120a8c56e8a8b044603c44c981e301d62ad405b8994808f0b5c18783110006011c05f804d05ae0b4c303830f0622000c02985df0e0a15f409d851102b230d461c41598e0a14442e087270d321cac353857d0caa05640c882a3044634820c8c6550afa1c14143838482b322941608a6a82770df41df837d13fe28841de85b30e4e12ca05fc04d05ae0b4c303830f0622000c2ef8a8903f2241c1b28047164d013616b82d30c0e0c3c18880030bbe11ac0ac81eb0322013461a80470afa02fc0f180eb0e02083405b83670276066c55784df0ae22a9c0ee8ace8337301c16e413b8d1a228c0a78c071a3d02fe1178bf518260a8c1d6813a809b118c32a820d009a0994609404d8caa08345fa83dd017e15f402640bf88420f7432a8287017d06462ef8a8715b224140ee8ab103c62ce20acc2d705a6181c18783110006177c0ac819103360d0c32a8a4106fa30d428880470afa0aec11182f51a7615bc53a419b88c60834132857d04fa066c4618a4b05460d7a0cdc57d0336088c125839f127e21541518d20849703c4162889c83370df40b9892509b21c2a0c8c5b107ba0304259857d0e42066c0e3851b079619541438521041a0a8c2c1838682b3177c188830f05ae0b4c001824b186a064402388f9159a29f40ac81dd03c62a92023c463086201b418e804703cb0d841f54159959a287c4c1851105e205620c8c5b10c0e177c1ee81e503c608340c88a4102ae0d941118a6f082a29da125c60708c6195410681e504960996218831d008d092e15088f8841b03ac02585dc83cb0f742ef8a0308160dd20cdc5b10842115c2b684b303ca1c8426c81c706fa0f2c28885411a7505661118d26808f1a7c1ea806700c21c540258046817f2324471836f09b502ee22b85b1084212cc0f2872109b2071c1fa89710d722b0201ec65508620ccc5bf85d1007a2c8c0308193068215840ac405595fa16c402a407195de295420582ba80ab2bf415d80bb15e101164b1896b076a259a017c07107660db2001c045000600bc02a80bf028204b202ac055005e011400185df08d6083422340d185f62c1205fc0450c1502ee291865106b901c62d8851102ee172437d86fd0b42071c0ce85cd1a860fe421c845707262bc202ac045000600bc2ef829304ca0b54305812d0282083412586550516236446688bb0e9e1d4c4268895077e136421580e308c2004446984311646234410d833d012222241ca8ba30d520d4406886790f4d00462b785b3085613641df83d308ae0a940cd8555083e1c8439380bf049e02ec191858b0b0e1a1c34883bd058e0154279807100210996017804506ae000c2ef84630c1604b42fe81e304ca083414f42ad81e225b214fc8d9044614441fd4293808a000c017860b025a235c0a0820d81e200ea0c7c847008622620abca1f06ca2772022c2d70c0e0c4416980030bbe063c61a8045041a055c235829303c6217402188ec8527055c2df88a482af055c106c2a30d1a2f3a0abc46b02ae083416e81e3045f216c02188ea841b0d0c1be8a410a2208340f182230026246c1e4420d8a22088c1e4807301120cbc2be82ad0ada34ea0abc15708d6078c10683e90446349c1bd83351a621114178822e841b3244421415786f6055a022c18f186a0b5c303831105a6000c2ef820d008a0d0c1be8205179d01162ef800305a60c4430382d7031e30d41068045067e078c5ee40458bbe000c16983110c0e0b5c0c78c35041a01140f18b3901e225e4287892906b2088c5f8420d8526083452082da8527078c4748905062e0ce42878d26841b0dec0c8418f85ae181c18882d300060a2c2ef8655031e0a4c0f1820d053e0a8c341838785be29e417b8a6885bf16c40788939014e24f214fc29303c6177c00182d30622)) (q (ReplayFast.packedGroup 6 0x18d415180bd047a2c4420486d100b203ac31280c91325010601e802f000611ac02088fd165211dc0218705161a15f44c38059041a3082020c03d005e00ec00880030afa01042b6847705a60b5c17086cb182d01064848a8b08ee207415180bd16220ff402c80e0807b17a42c4802f0076000c235803d0c6a0b5c02184090082011c393869901d62154180893e808f11642d88d430b8614540b94041800618d420480eb182500f6017846b008600bc22a8589000600f42d880c10ada013c2e1872b0b960f8423b86350812036c075884e807b000c31a840901d6216c40e8944805f0044017803d01e223b201ec02f002200ec16980410bc200f2020c0e5057600f42d881370ada170c39080f1038e104201ec0f111d500be00882bb007600bc4be8b1f11da078c1698aa114e61be4564402f80220aec03688511b4e00bc4bd403b800608dc01d8011007a2bac57c800308ee2b8c19088d700b203c44b5820d066a011c606403d8076000c01e8477119a31dc00888cf076a236201ec041007600f2020c003046e00ec0208011000611ac23b804b06aa2c242668afc8097012c01d80f10022013457d810512cd01362c4804b007601040788011103a297c082893680830044001846b140209c201dc04101f60044001803b114223a431a8431086a0cd42be88f911c20c841ed8d808083012c07d8011000600ec11b847700821a2c17089088083000c11b847704fa00ec008829d000608dc23b803b00220102025c0110006013411b804b15d60b5423c8477160a0d5c1d28ae30a2a0152025c003046e013400882d508f211dc1ab899f074a012c46788d911a60f64466404b800618d42048479074a013411b899f0afa0b541ab801108ee0cd4078805700b61454075804a80b711f42f0807080af2bb457d8ae512da0164190820d181501564cf86d315f1013600180fb046e0134253890711f2078c48288a1034222d2026c03b000608dc00882d508ee15f413e8041026e146c026856f00b6363c287868a809b0a5444e4041808224242c4839c808f2c1c2f18b04807b17cc2f48b08805f17842054011800600bc23c83c5074a18d42048407046e0b5c1698675007a0984023804d002223e447088f110b22284463888108ae15cc04885b30a22171c390863b0b4203a41cc82fd116900461308003046e15f42f9805508c2015c503805f10fa0df4439873f0e8613642d980e30021017e5dd87290abe2ebc2ed40578be6225c437889b113a1364111821b0ada363469f8887045213a202acbe3108e2154421855b0e5e0f9a026c26111c6216c479890503d6228c4648091012e22dc5fe852107321afc36286430aba15d4047886b00a2223a023c261000608dc2be863505ae0b4c02380f1073e0134501895d130624a42d98457020614445f2404d8c6a106c2f9804d054635ac352806700ae3082026c939127a13ac48c805904461322023c2610836000c11b8b3901e22fd41cf897f130a25d415180bd00b2011a01ec003005e11e41e28635081208dc16b82d30cea00f402a80eb026601341b58169063223f202ac055120a178c483403d800600bc23c83c50c6a106c11b82d705a619d4078806d00f600f402f898e807b17cc01e407b80f6264405f898e80f700f403d898712c20f944a3407b85be02ec08e82a30406088c347403d92fe264c17b8974805f00bc01e808b00da213403d88d1000619d4466846111ae13641df874f0ea623642f980931176038c2d9889500a6234c008c01107ed024e0018675119a0cf446b842b000a014c44a8a39019a22a2045c03d005e235c46d85e9000619d446688d90b62029c03d88d0807b01b425380030cea00bc045806d007a024c26c80a3102603dc0368093109602c40298854816316cc14d83f68147000c00280530afa254c15b813b1ad5024e30085fb1209022e112802f000619d401d806d011600f407b885910b6214c1e2837108e60c7c42a408b807608940018675076600f407b885d0746216201ec0f7109d00ee01d89070bee242201dc5ed0bce2412017c03b005e03ec15685f3083100ee07d802f007a01641df805301e225ac4b389370076136405e857109de0fca01ec0030cea2a8a017c08b00b200f400186350862106c23c83c5074a03ec33a802f03c6131c04985f315f22a5455e86f914b9024e5828af315f62a5c26c83d3019616340ef402f805e17cc2f18b06811700f400180fb0cea2b8c2f98ae4807b000c31a8431016203ec01e80590afa267c610402f805e2c2201ec0030c6a10c423c83c501f619d45718adf15c200f457381e3098e2a4455b82990b1a2b942b6845713420a0c0f6403d807a294a03dc003029501b60018a0080bf178c4c840558be617a4484404d9212232447188f30b6a0132029c003046d013e2f08312809b17a4053404789b20e5c27783fd0b5100f615185230bd20132017c8d9160a2bcc17b8ae4800700f4017808b008e000c2ef846b02b223642238751119e083452088d10126222401c805e8097259449b896312ce0c0c4b6403d805e022c023800302b2235c01e805308621a7c32a80610dd62334027804b09b20d8c2cc859711a204b415b831b012230b2029c047146a00bc023808b000602c42ef82d5053e0d5a01ec0b1109900be078803d018e022c02380030bbe00bc218815900a6) (q (ReplayFast.packedGroup 6 0xc01282810f9d009600c802500061ee2012c109021e000c3f9828d1071006624d848f05ae146400d849b005201141878019004a123c24f813906220b5c05a810d0212043c0b086e5012a09a43d58059849e057a022c00300b21ee43e080610036016424d8029008a0c3400c8025091e127c09c87ab0f820b5c05a810f0a3214440668d78808b016403f80cb05a6000c3dc82d7016a1ebc02287ab03c61d1c07a876e808b042c084878d0146043402287a90826083a065c7c1000601843dc407f80b205b418a40618bea1ef202cc0590196127c247806100de15ec2f8810280c3032c18a405980b2032c00180610f361e54169878f07da1e5a030c2d7016a044c087810900060434169807f0fc608d403086e480ff0b5c05a849b091e01fc28c810d0212042c04a826f192a1ce4649407f85ae02d424d810d0212123c08786e5197614741c6846d19690166065800305ae02d402c87cf0faa127c247857b020a1f4a02cc0cb00060b5c05a849f021a0424247810f05020acc2bd82d303c6016403f89890ade345467981af197101fe41a80fd0ed5016603f8059106901fe03f81050eca03d43c14105821a04242b785f51a7e34340d78cdc80ff043408487e30f2a20c4089856f00fe3332081c2d7016a0434084810f01fd03ee68581af1a7903366a882691ad1032e3968109061a043c30e407f857e327a030c48f18f901663b580f50f0d013603f80e28057088407140279a4633f40d88d6880430b54071401b8036009c504802106d21fd2010c1010cf6006e01582d7004e006c24c8495091a00843018a0901961d84219880900c21464270879900b23062015c46b01f6009c30184090932127416982790b7a35b2013c003004e00ac3fe87f90fe215b4066804d0fd900ae080802a819b126424684250f6e009c308845f093a12342bc8d8f0036123404380e3044634fc11680cd1a1a06cc2bb8cdc8057009c22f849d091a15e441988370056040c3088105010e363c28880e2820b009c22f87f5044a20cc015849d091a15e43088d3f0932074428c4103903220cc0158837004e013622f849d091a15e424c85170c2209ea013c04d019620cc01582d7093a12342bc80270932125408285190c7a0f0c3d040cb906e0b5c28880b4809b0b5c0268103016a032c3048499091a146424e85790a220462065c2d70932123428c804d020602d401381050c7a0ebc1d283c30a22032c41580f10fcd032e229842708b61b8c0ce89ab01961f6a08cc7b71b1d013608182d70932123428c883d016a009c11181050c7a0f0c40684d90099041616b881e8207127424684990942125425140ff82be1b9412b8766809b03f43ae87570eda115c02640fb93460af439e40f3994632bc12b8c3e81e3107401740e986e613fc1c840e381c61ad405ac0e903c603c407181eb05a603f443880b510e503c607180fd10dd03be01f861506622de2074c70f01c5014e2ce805301d9038e00180e913f61e8c3d2887f03d603bc4f58a2313b61be413f80e301a6249a077c87f03c619b2074c87f05a61bc2071c0e300062872071c0fd10f9038607b877e81a3070c0d340cd83fe07f416840cb84460caa064c429114d025e04b8856818f01c405d40c181f20e7a04cc53b15060c1c590407b80f6026205fc89f01f2211a04ec09d01fa2f3204ec09d120102ee54285f3150502c62618ad2815b17cc569409981322aaa053ccf1086d028e05380a311aa0532053c0a317b605145ef40a397e62354658409d81f2216a04cc07b1559025e2ff885881270ffc2f240918bfe263a045c5ff0bf22b6203dc5f90bfe2ac2038c5f90bfe2a1a036c4070b2a18a2033c5ef0bfe2b6a02fc953025900460de801080b7000c308405784b6062202ac45109fd014e04c80270e45013e07e810111b1013628882c2809707dc1584047821e043408387d6808b04ac0cc8cde8087142c242403d81fe216a01dc00301b100be2fc8453025e26aa008c075089d000e0178011000600ec16982d71aca15f428d803d03d604d40b98d8f0d1a143c15d887907ca27d201ec03b05ae004428d800308f20e940178d650afa098423b8045007a145402380f10086012c6c780ad0be60132025c573140e23e2023c57d073e0cd43658379088a35fa01ec045000600ec017801108ee11e41d28d6504c200f402383cf01e20fa447186d311f5011e1cf898512ea144c3694045800600ec16b802f0022146c6b2857d04c23044022804701e20fa450288e8808f0aec2b6809c808b0044001803b005e098431a840708f230441d28d65073e25e42f9805e8087228444b8c03113901066128c2b04a6309a01dc05300da00ec257806d094e00ee036801108d601040258043030a28bc01d80448087004425b85f701ee03ec0a4404180da0044235842d0082010c023404b800611da023c273126d010652a80f3113100ee2f98042805f000c11b8041005e00ec00882d305ae07e4023804b009a23e40368a8e809b14540018479074a11dc026806d01e2280c4b989b50da5013645083db0da62382025c881026a055a023c8e9057629bc56286f9153a078c5684041805e00ec01ec011163a000c4828b25150e11dc16b80bd08f22c3c0f583e3074a0c84366869d040a0dfa017c03d008200bc2f98b28805f01042f9802f007a000c4848a8b08ee) (ReplayFast.packedGroup 6 0x12fc28c824309f61762031c063194a004c1c68553197d018e16b840f016a018c662807919360b4c65e80030956177c02a8199057e11fc659838b0acd01e616b82d30ebd018e0e780870622018c6648c9b0a02082c03c4087800611a43088cc880c70c446648cbd03e2018c1148cc9039e26a408b80798a7e3302031c00308fd005e6cc80f901fa211a009c063023e021c16b80b50026000c176808900c60c94037820907d2102407a80eb0121004e00980170629004e04382d7016a024c18782d3014a000c17680170112004c03180951b62078c03c80f507d1025610081b102ea223415f8c6104ba3452049c06305ae022c24484c481170b4c003401585ae005200bc2d301160c3418882d700c620bc0438013000602d417680a501ea02440f18db1002e08d41488d450a8e352a048c08705ae02d403cc51100f1022e04382d707d202d2044c06305ae1852043c06305ae185461a80630026021c1698089061a000c16b80b5011636c402a807b16f208d403780931a25022e159811e8113177c00182d7062a01c40e48db10cbe029c35b85990b6e18bc627408780260b5c0318c3505a602240438d69023e18545bc806e81130b5c0318615011101c6038808b1a8e095c6b3408980c60c3c169801305ae30d40488bb31ace31fc01f82570112351a048c30f05a6004c16b8063186a022c04a825d1692024204ac2d305ae018c61a8bbf012300fc044408b80e209741278d4e810f021c6c78db5191a093c6a8408784ba3232038cc8b18ea094463f401385ae1a340318c35098a047c01f8489028601640388311045235e41db86ff1a1603b4009407185ae02d403886c700c601643468111010e29c4537842704661b8c0ce89ab05a62922043c3b9010e022c37186f70192109c450408b8d2a067438e85c4810f0b5c05a80870dc619740a781b8810f1bdc21488a280e3000c61a82d7016a1a34031811f0c2a131425c8a8502da0c94541808709b201c45328d670c9619aa043c2d7016a088c69b40718b3e30e2032c003112603f45264063986a0034043806500060b4c16b868d016a018c03a807d06b635bc5e78115017d018e00d801902be036c44f88991146224c07c8063108e1074069889c80cb021c032800d05ae1a3461a831100e2336c04883111af20b4c646808b01b6025407581e3112202dc06640958022004c6854091862230d400682d70d1a01c45e18bc119b6021c03b8d0b062235e41698c8d01b6022c00981e311222294175889280270b5c009813104521c1c61b80e703de24ba045c14702b6338c3738c1e80e3003400180bb001a01c2043c00d05ae30d43468065010e0c446b4800300e202ec6b4408785ae02d43468bb31762058403bc2d705a6011a032c00d05ae02d43468c35061a0c3c02c82231a79016600180c6801b0b4c00640178a26144454f400d85ae003400b899b0481005e00b800d05ae266c00d8311061a006400182490cf2122c249805902fd005e16b80b500ee044c043800d186a000c0af825904be25644a8830f0cf21594174801f002e0acc094857d0c5210cc03280fb036606d41a383e880ef021c0068c3500060b5c05a808b015a057c0b0830f012a079c0488cad00ee0acc049c21f025101de00182410ace167403b409180060b5c176801b00320b5c05a83e9012603d40698090815b022c0068c3500060b5c186831116c2330c6218cc905da11b465f83d101120cbc049408b801a30d416b808b1892097466c899b0cf1028e12e8766811300c404486db00461aaa045c2d7000602d41f480df01b60a8c5e580390dfe03b44c44087801a0b5c00384970dbe005c059405990ea12aa02ac08b015a2b52006c01b00aa30d400c800305ae02d402c85df001a0c34372815f04a6095c3b380a301a612ac0c9806d0bae090c25a808705ae02d417683e901ea0246288809081470c3416b80b5186a095c2be876681270b5c05a83e9017a0c9a043ccad0a9e335a03bc087047501865aa8b6d03622d62006cc3500aa016400182d7016a187404980610196231405182ed07aa11b447b83d1065e00341968076819730f46208c4518920afc052c5130a222b1a051c57d0c39024e049825304b223140d98cee812707840d98c55049a314a02cc09300b20c4404d405985ae02d4372805902c1024e16b80b5061a0c3c37281e704a6076c6374087812603d4678407f96ca2d9c226406196c22d741278b4080ab0154046800680ab0b5c02a806080f3144c4bd406184ce09ac023405580360b5c05a8c3500aa187418780190006044c4a6800709120cdc05283ef00de04f439881210ec5015600182d7061a0c4403c875f01ba12ac16b80b517fa12a41a2822900f604a41e68045051e044c65f401583ea08a400a404780fa01d40ea404587660eec1e08b128057000c094402580aa08fa00cc01900561fdc00c802b0f621d4415180250ff615bc07a8775008a199c3ff40458282011c1f687c680570404012c10d021e009401580030f7220d407b877f020e01143f187cf069a20c2022c5990216043c06a82888057006400187f2804b0064012828b00061fcc41c88350bce16c4030804500561f3c0f180e0805701840df873b060a0c2c043802a808b20d400c87f3008a1ee2030c2e505c61dfc0f187ce808b205c09f8830805304843b18c4c804b)))) (q (q (ReplayFast.packedGroup 6 0x25424384890916006c124801f008603c42ea83f116f6312c1d2806902d62f3c04940438a16246c43380430dde02cc02940f781aa016a051c2d300b5022e046808a81270064001803710ad014e4d980530a9614f46b94053814635c201ec0170006014c07b80930ae600f44c54053928215cc02940f9802e187c05a817b005e01c2023c001002e1d9c0af825f16d606c45ab401d81f206c4100400f806201d400e804f001e02b4023827503c6119410a40b18162040c6a782531915040e12f825518e902c666c8c4904ae32da051c5411ae9024e416896680ff0b24058404980920ada005c05b017e0aac04982d3061e01fc00c80170c3a15f40468057000e002a03fc0170306016c18782d30062028c03f8067008d028e02d809306220c3c05f81830556028a080c0470ecd019e0338bb716e609645a6406780ce096c12f8b4680cf2d0412e8b60803b007400f89c900cd03ee24884930cfe019a051c0170146058202ac055002d03e607c82848147028c0af40f981f209741278d1481f331b41288c6081eb354412b8c8c81e70c244cf404982820362016c049005903be1d4807a819f0ae40f18034818f12ec3768725056a031a064c00b01270c3c015400d99f608ac663400b862202fc0018017061e058400682d302be096412e824f0ece1b942b2857d0cf2166c005801f012617740cb40b38192081a049c6691222024c0598caa8193033c07c80fd10ba0bbc4224069813a033c4c489ab084e1cac03488a68167059c5e94093812603ba023c047011d024e10b80b2804b009404940c38ad203ca03fc0c900fd010e061804281e70b3c1d84099859a0262078c5690b7903be5ec816317a903b600b800308ce149430684ec81d703cc0758c6104aa31b2075c25304d903a66508c5f04be3432073c59d03c6091a071c27701d503866588c6f04be34fa02ac03100a9037e001852481830f1c637406b800611a2014c029197601ac6a940b382ca049a035c25f18f100be043802f01bd014e4b380f915ed00d60608034809f0b24059402f809e021c06a806b0032014c01f802e817b07f4076404f810e0c3400c80030a2200dc02780bc81af0404469402f8032021c00b800300c601ac2348195074e035c01b860f005d037e00180db8a220272022c57d006a35aa017c045079a22ca00bc003005e005c2258a5a802f000c00b80d58026019600c8036805f00bc16980d4805f01946d0802f01fa228a017c0d5084e00bc05f40d5820203f444a40d398de345c12b8d3e819b131c29240cb835a08c2023c1ad008d03260d681f2818f06b437a40c5835a03ba012c1ad004902fe16b80e2817b06b417640bb835a103a05bc1ad02f902d60d68614816706b40b740b1835a0e0a056c1ad129902960d68482813306b46b74097835a274203ec1ad00f902560d68db081270764071409183a6038a047c1c301c502260e580e2810f073407140838106038a03fc1c101c501e60d681a280d706b41164067835a06a2031c1ad05b1006e00d864e80af006c069402d803600b2025c04b1771015602a8b5f176a09545d4405580aa062c5b84055849a096c5d5404b96ea096c5e3403580060262015c02b00670b4c0cf402b83ae004c1c7838d00560b5c00c80330356082c28c84a5097a00d401bc081010a01ea01ac01306ee0b5c05a82ff00aa00d46328d33195234bc68d825901b605742cf804b06a500d601b8c3f194a00d46574037806e019c0358d3518ce015c031406b80ce01ac6368d3904b2021a035c03700ae021c0318c6880cf00dc0018c631a42015c1ef893f14f603d4033405580260ddc16b80b500aa01e40d7807f00d6154467b406b835e05540358c5918ba015c043406b806e0964043811b00d6341a03fc03718ae33d4682825f00c501e60098377015e334c6238035197d015602a8cd10aa2333a02ac1af1a061544680403383ae004c1c78389071a00ac16b840f09fa01e4169848906ee000c08a857b006603a402a8001173e2e6c15f80ce80672d145ac8b9d17422e9c12f803300c501e627e84fb0912075c009838f07120e341bb82d7081e02d42bd807900fe06bc5c58545172901fe5a08b7316c62d8401ac03504ba018a03cc01305ae02d40748001035e01fc2a28b6e80c7036c033402b83ae0b5c2078063180a0c44015817f05ae103c0318c05062200ac0098377071a0e3c03c8cdd178e2f146b58d811b0a021c6ed8d8c810f12c401b815d0696098c17940798026018c16b80b50032000c1698081010a01e429d80c100f7006c17c4079800629f45418a8701e21692033c0c50651018e16b840f00260e3c37683ee80b3019c058405580621132015c2d7081e016437680790c3a006c00182d300aa0b5c0318059016a00ac08980790956119c20786ed0bbe26a400c850d048a00c42cc8875189e376c25e812900ba11fc16b80b5043206642ef800309562ff429081e300b206dc18a865b02e2198404789b5012e33ec06f8be680c70b4c16b8059016a00ac08980030bbe07143388128805701e400184ab05ae103c02c85df00c601ec16981c500560c5203dc2d300f2018c00182d7081e1bb402c80b500aa021c0cc847f01121872015c229071600ac147807a8113000c25585df05ae103c2b3838b0629021e64f825d187901e600d800309560b5c2ef89a90032) (q (ReplayFast.packedGroup 5 0x2401081e3056e017c41f8c0101ae0112010c2d30075002e013802105a6002419d82a7001e002c01e8029805e363a013c0210012005c1ea802704720fbc20182a700520b2c052402787aa00841698009000602d401383eb0806031c00780d903c600bc15b805f1ad1009e01080b507aa0b4c26082af0e4a03b4052401d81f2002400b80d3002a06c400e40118002002400b8bdb17a2097c61040018036009c000800f005e009c000802d0012005c66d82591919000601380010012004400b402d804e00040038009002e33f466481b3002235a2013c001000e002404881c903ae009c04881d7039202d400a801704ba00c401681c9001231ba018c0170122075c0e480b5002a09740048c8c805b005c04881d7039202d400a825d000e00240d88c5e802b001c0048d0d1b1e06c469f4011802200240bf80168003060400a80bf061a003c61a838d0012000401681af015e3352016c009002e038433780c0800300540c080bf061a003c0038009002e00045cc80c701d1003e003800903ce003c10940158062000c00a802381c6036200ac0030012060401c8019002e005406c81870172030401680a9004500b601c8073005900c60c0800300160362011c0090082005a00ac019000603bc06c40118cde026a007c0070012079c0f482e68017002400b817f03c60ada003c08f001600fc0038011001e02f401d4011811a0342007c2d30017018c008800b001d004600380090021003e003830d002a01540048017001e03ec05b802303f608a401884e30096054427c4023834a01e424b80230dbd00c6061807e801f001c18680150012005c00184ab01b9001e003800f0062018a007c57d000e006402b803a800f00cc00482d3000e125c04684891ba60c5403e8075013212b4314800f002e03ac05881b5019e099c1358100807f0b4c0184037806e0362018c031003200fc03a807b007500c603582c9001200a400b401b817e00640018083009a006a00fcbf704a62f4200ec00901ea005a00dc07b01b1002602d804f01ca0024029400b811a032a004c05b061e00ac009804f01ca0c4405f80190016005c00185df054e02d4051803f1ba6047c0628081090e12242458097003a00c404a82490036007c04e8511008603c42ea83f100a22dec62583a5006a01a40048bcf111634ea00ec01d00e1014e064830f002e022c30e82c90062019c03b404f81ee016c05f800301b6028c07b805b061e00ac18880bf0016005c02980c9185e013c01880bf000602b403b805d102a2442029c0a300b602fc00980f7061e00ac18880190016005c00185df054e02d40388081010a374c08f87090062) (ReplayFast.packedGroup 4 0x119c292400d802200040038017000a00542f8800d01e605e200ac019000600dc0124005800200240018525000a017a008c0150022018c00080090006033200ac03b0023000400c80170006004430e857d0027015c00e401185a600440098001000612aa009c0090ace1adc05085690715004600880010012000c11482d3002a004c2b38141003b027c04e401385a6004c0008007000624d40538059033203f40328207013a144467f40158022005c0178c2e802300ac007c00308d20002005c0df0003000405f800b001e0044062811f03ae0054037802d006a078c04a801c8023003c0008009002e05fc008830d01560382007c001017e002400b801f00420c340078c3509761144337838909da2b5a010c001017e002400b809b0cde0084017800e8043002400b8c8d19b609646b4401f8ad6000400a80be800300840488021010e00040048023003e02ac5ed401f8046009c00f80308047009c01480310012005c00180230181007e01480010012005c00180d901c602ac00f4031800200244d340298016018c0184015801202d40eb8029002900c60058009002e000c048817f01360ba40f180d8805b001c004801719fa097462f4027804e00840484027804215ac0048017010e038405580108043018c005c0270afa002c01382d30002))) (q (ReplayFast.packedGroup 3 0x15f400a813c800f00640068005000e004c18682d3186a007c2be8047019e0402006c0110019006600c80570035007e0a98061036a06bc5c8401b800600441a480008027002c008c011017e000c024800480230044002800908ba018a008c005000e002400b830d05a6006c009859900da159c0084013800a0c34003801b0012005c2eb85b7002615f407f876701ce00d2009c0010032000c009401b81761bb42f88005186a02ec3768065061a000400b800300de04a400ac113043a00d465740118afa03fa002c0050035003605f800a800b00440048005062a018a002c2d30022001c006800502c100360008003001a) (q (ReplayFast.packedGroup 1 0x600080d5000d000600080030039001e002808900c6002c004800308f500160088001000614940038019001a00440028001002e000c186806f00ca) (ReplayFast.packedGroup 0 0x2002400780bf062a001408f80c500dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20653 : (runProg 6 (evenMask 217) (s20653,get4 s20653 0) p20653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s20653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4588,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1180,Z5464,Z1180,Z1180⟩,⟨(R u107 Z2226 107),Z6847,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4963 u76 76) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1407 u95 95),(R Z5642 u90 90),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u49 Z2499 49),(R Z7255 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3582⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5049 u76 76) u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1630,(R Z5781 u126 126),Z1630,Z1630⟩,⟨(R u113 Z2714 113),Z7612,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩,⟨⟨Z1029,Z5298,Z1029,Z1029⟩,⟨(R Z1967 u6 6),Z6406,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7832,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1215 8),Z5498,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2245 43),Z6883,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3335⟩,⟨⟨(R Z350 u72 72),(R (R (R Z4988 u76 76) u90 90) u124 124),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1428,Z5686,Z1428,Z1428⟩,⟨(R u113 Z2520 113),Z7422,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3632⟩,⟨⟨(R Z931 u90 90),Z5214,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,(R Z5854 u124 124),Z1742,Z1742⟩,⟨Z2787,Z7650,Z2787,Z2787⟩,Z3873⟩,⟨⟨Z1068,(R Z5324 u124 124),Z1068,Z1068⟩,⟨Z2044,Z6468,Z2044,Z2044⟩,Z3070,Z4344⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4921 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1299,(R Z5593 u90 90),Z1299,Z1299⟩,⟨(R u45 Z2309 45),(R Z7191 u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3489⟩,⟨⟨Z483,(R Z5005 u76 76),Z483,Z483⟩,⟨Z1480,Z5718,Z1480,Z1480⟩,⟨(R u113 Z2556 113),Z7448,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨Z988,(R Z5242 u90 90),Z988,Z988⟩,⟨Z1833,(R Z6176 u74 74),Z1833,Z1833⟩,⟨(R u56 Z2847 56),(R Z7689 u95 95),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u94 Z1126 94),(R Z5410 u126 126),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6698,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,(R Z3180 u30 30),(R (R Z4462 u90 90) u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4939 u76 76) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1329 u30 30),(R Z5616 u90 90),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7227 u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3536⟩,⟨⟨Z589,(R (R Z5026 u76 76) u124 124),Z589,Z589⟩,⟨Z1576,Z5755,Z1576,Z1576⟩,⟨(R (R Z2675 u120 120) u124 124),Z7511,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3756⟩,⟨⟨Z1006,Z5267,Z1006,Z1006⟩,⟨Z1876,Z6312,Z1876,Z1876⟩,⟨(R u113 Z2921 113),Z7759,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4104 u76 76)⟩,⟨⟨Z1151,(R Z5442 u90 90),Z1151,Z1151⟩,⟨Z2176,Z6806,Z2176,Z2176⟩,Z3265,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4604,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1187,Z5468,Z1187,Z1187⟩,⟨(R u107 Z2230 107),Z6866,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4969 u76 76),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1412 u95 95),(R (R Z5651 u90 90) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u113 Z2507 113),(R Z7282 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5056 u76 76) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1635 16),(R Z5788 u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2725 113),Z7628,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3843⟩,⟨⟨Z1033,(R Z5304 u124 124),Z1033,Z1033⟩,⟨(R u70 Z1979 70),Z6426,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u43 Z3005 43),Z7845,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1232,(R Z5507 u124 124),Z1232,Z1232⟩,⟨(R u43 Z2249 43),Z7114,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3357⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4992 u76 76),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1433,Z5697,Z1433,Z1433⟩,⟨(R u49 Z2526 49),Z7427,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨Z936,(R Z5219 u124 124),Z936,Z936⟩,⟨Z1756,(R Z5862 u126 126),Z1756,Z1756⟩,⟨Z2828,(R Z7664 u95 95),Z2828,Z2828⟩,Z3877⟩,⟨⟨Z1093,(R Z5337 u124 124),Z1093,Z1093⟩,⟨(R u8 Z2053 8),Z6494,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z3076,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4925 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1305 u90 90),(R Z5600 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2323 109),(R Z7198 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3496⟩,⟨⟨(R u43 Z519 43),(R (R Z5010 u76 76) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1497 94),Z5731,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u49 Z2576 49),Z7452,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨Z992,Z5247,Z992,Z992⟩,⟨Z1847,(R Z6220 u74 74),Z1847,Z1847⟩,⟨(R u56 Z2852 56),Z7695,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4072 u76 76) u90 90)⟩,⟨⟨(R u94 Z1132 94),(R Z5417 u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2086,Z6742,Z2086,Z2086⟩,(R Z3184 u30 30),Z4476⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4949 u76 76) u124 124),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1361,(R (R Z5623 u90 90) u126 126),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7233 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3557⟩,⟨⟨Z750,(R (R Z5033 u76 76) u124 124),Z750,Z750⟩,⟨Z1584,Z5762,Z1584,Z1584⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7570 u95 95),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3762⟩,⟨⟨Z1016,Z5272,Z1016,Z1016⟩,⟨Z1884,Z6332,Z1884,Z1884⟩,⟨(R u113 Z2937 113),Z7765,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4112 u76 76) u124 124)⟩,⟨⟨Z1155,Z5447,Z1155,Z1155⟩,⟨(R Z2202 u110 110),Z6819,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u56 Z3269 56),(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4624,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1196 u95 95),Z5480,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u107 Z2236 107),Z6870,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u8 Z309 8),(R (R Z4979 u76 76) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1416,Z5663,Z1416,Z1416⟩,⟨(R u113 Z2511 113),Z7398,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3606⟩,⟨⟨Z883,Z5203,Z883,Z883⟩,⟨(R u94 Z1666 94),(R Z5816 u126 126),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u56 Z2749 56),(R Z7635 u95 95),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3859⟩,⟨⟨Z1038,(R Z5311 u124 124),Z1038,Z1038⟩,⟨(R Z1990 u110 110),Z6436,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u43 Z3018 43),Z4280⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4698 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5578 u124 124),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u107 Z2269 107),Z7165,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3432⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4996 u76 76),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1439,(R (R Z5705 u124 124) u126 126),Z1439,Z1439⟩,⟨(R u49 Z2532 49),Z7433,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩,⟨⟨Z959,Z5230,Z959,Z959⟩,⟨Z1774,(R (R Z5872 u124 124) u126 126),Z1774,Z1774⟩,⟨(R Z2835 u120 120),Z7669,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3881⟩,⟨⟨Z1099,(R Z5360 u124 124),Z1099,Z1099⟩,⟨(R u8 Z2058 8),Z6554,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u45 Z3108 45),(R Z4430 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4929 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1311,(R (R Z5606 u90 90) u126 126),Z1311,Z1311⟩,⟨(R u45 Z2331 45),(R Z7215 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨(R u107 Z554 107),(R Z5014 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1518 u77 77) u95 95),Z5742,(R (R Z1518 u77 77) u95 95),(R (R Z1518 u77 77) u95 95)⟩,⟨(R u113 Z2604 113),Z7469,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3715⟩,⟨⟨Z998,(R Z5255 u124 124),Z998,Z998⟩,⟨Z1858,Z6296,Z1858,Z1858⟩,⟨(R u56 Z2859 56),Z7729,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4082 u76 76)⟩,⟨⟨(R u70 Z1137 70),(R Z5433 u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6763 u74 74),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,Z3235,Z4496⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4954 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,(R (R Z5630 u90 90) u126 126),Z1381,Z1381⟩,⟨Z2478,(R Z7238 u74 74),Z2478,Z2478⟩,Z3569⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z5039 u76 76) u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1588,Z5768,Z1588,Z1588⟩,⟨(R u49 Z2687 49),Z7584,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3773⟩,⟨⟨Z1021,Z5278,Z1021,Z1021⟩,⟨(R u109 Z1918 109),Z6342,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2962,(R Z7808 u95 95),Z2962,Z2962⟩,(R Z4204 u90 90)⟩,⟨⟨Z1163,Z5453,Z1163,Z1163⟩,⟨(R u43 Z2211 43),Z6825,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u56 Z3273 56),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1204 8),(R Z5491 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2241 107),Z6874,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3322⟩,⟨⟨Z346,(R (R Z4983 u76 76) u90 90),Z346,Z346⟩,⟨Z1423,Z5671,Z1423,Z1423⟩,⟨(R u113 Z2516 113),Z7412,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨Z906,(R Z5209 u90 90),Z906,Z906⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5827,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7644 u95 95),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3863⟩,⟨⟨Z1044,Z5315,Z1044,Z1044⟩,⟨Z2021,Z6448,Z2021,Z2021⟩,(R u107 Z3044 107),(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4706,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1276,(R Z5585 u124 124),Z1276,Z1276⟩,⟨(R u45 Z2299 45),Z7170,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3439⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z5001 u76 76),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5709,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2552 113),Z7442,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨Z982,(R Z5238 u90 90),Z982,Z982⟩,⟨Z1781,Z6007,Z1781,Z1781⟩,⟨(R u56 Z2841 56),Z7680,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3885⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(R Z5394 u124 124),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R u56 Z2063 56),Z6568,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3145 109),(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4934 u76 76) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1321,(R Z5611 u90 90),Z1321,Z1321⟩,⟨(R u45 Z2337 45),(R Z7222 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3522⟩,⟨⟨(R u16 Z576 16),(R (R Z5019 u76 76) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R Z5750 u124 124) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u56 Z2645 56),Z7484,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3722⟩,⟨⟨Z1002,Z5262,Z1002,Z1002⟩,⟨Z1864,Z6304,Z1864,Z1864⟩,⟨(R u56 Z2865 56),(R Z7746 u95 95),(R u56 Z2865 56),(R u56 Z2865 56)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R Z5437 u90 90),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3261 u95 95),Z4516⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4958 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R (R Z5636 u90 90) u126 126),Z1394,Z1394⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7247 u74 74),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3575⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5044 u76 76) u124 124),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1593,(R Z5776 u124 124),Z1593,Z1593⟩,⟨(R u49 Z2700 49),Z7593,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3823⟩,⟨⟨Z1025,(R Z5289 u124 124),Z1025,Z1025⟩,⟨Z1949,Z6364,Z1949,Z1949⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7814 u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,Z4220⟩,⟨⟨Z1172,Z5458,Z1172,Z1172⟩,⟨(R u43 Z2222 43),(R Z6840 u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u56 Z3278 56),(R Z4580 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4592,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1181,Z5465,Z1181,Z1181⟩,⟨(R u107 Z2227 107),(R Z6856 u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3283⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4964 u76 76) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1408 u95 95),(R (R Z5644 u90 90) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u49 Z2500 49),(R Z7256 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1631 16),Z5782,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2718 113),Z7613,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨Z1030,(R Z5300 u124 124),Z1030,Z1030⟩,⟨(R Z1969 u6 6),Z6410,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7833,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5500 u124 124),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u43 Z2246 43),(R Z7051 u74 74),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3337⟩,⟨⟨(R Z351 u72 72),(R (R (R Z4989 u76 76) u90 90) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1429,Z5693,Z1429,Z1429⟩,⟨(R u113 Z2521 113),Z7423,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩,⟨⟨Z932,Z5215,Z932,Z932⟩,⟨Z1745,(R Z5855 u126 126),Z1745,Z1745⟩,⟨(R u56 Z2795 56),Z7651,(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3874⟩,⟨⟨Z1089,(R Z5325 u126 126),Z1089,Z1089⟩,⟨Z2048,Z6476,Z2048,Z2048⟩,Z3073,Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4922 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1301 u90 90),(R (R Z5595 u90 90) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2312 45),(R Z7192 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3491⟩,⟨⟨(R Z484 u14 14),(R Z5006 u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1481,Z5726,Z1481,Z1481⟩,⟨(R u113 Z2557 113),Z7449,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩,⟨⟨Z989,(R (R Z5244 u90 90) u124 124),Z989,Z989⟩,⟨Z1837,(R Z6182 u74 74),Z1837,Z1837⟩,⟨(R u56 Z2849 56),Z7691,(R u56 Z2849 56),(R u56 Z2849 56)⟩,(R Z4063 u76 76)⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),Z5411,(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z2076,Z6700,Z2076,Z2076⟩,(R Z3181 u30 30),(R (R Z4464 u90 90) u126 126)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4942 u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1330 u30 30),(R Z5619 u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7228 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3543⟩,⟨⟨(R u45 Z634 45),(R (R Z5027 u76 76) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,(R Z5758 u124 124),Z1579,Z1579⟩,⟨(R (R Z2676 u120 120) u124 124),Z7563,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3759⟩,⟨⟨Z1007,Z5268,Z1007,Z1007⟩,⟨Z1877,Z6324,Z1877,Z1877⟩,⟨(R u113 Z2924 113),Z7761,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4109 u76 76) u124 124)⟩,⟨⟨Z1152,Z5444,Z1152,Z1152⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,(R u56 Z3266 56),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4612 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1190,(R Z5470 u124 124),Z1190,Z1190⟩,⟨(R u107 Z2232 107),Z6867,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z300,(R Z4974 u76 76),Z300,Z300⟩,⟨Z1413,(R (R Z5652 u90 90) u126 126),Z1413,Z1413⟩,⟨(R u113 Z2508 113),(R Z7288 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5193,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1647 u30 30),Z5789,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2726 113),Z7629,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3847⟩,⟨⟨Z1035,(R Z5305 u126 126),Z1035,Z1035⟩,⟨(R u70 Z1982 70),Z6428,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u43 Z3007 43),Z7846,(R u43 Z3007 43),(R u43 Z3007 43)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4684 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1249 u120 120),(R Z5508 u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u43 Z2250 43),Z7127,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3397⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4993 u76 76),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1434,(R Z5699 u124 124),Z1434,Z1434⟩,⟨(R u49 Z2529 49),Z7429,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3652⟩,⟨⟨Z941,(R Z5220 u126 126),Z941,Z941⟩,⟨Z1768,(R (R Z5866 u124 124) u126 126),Z1768,Z1768⟩,⟨Z2831,(R Z7665 u95 95),Z2831,Z2831⟩,Z3878⟩,⟨⟨Z1094,(R Z5342 u90 90),Z1094,Z1094⟩,⟨(R u56 Z2055 56),Z6526,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3077,(R Z4422 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4926 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1306,(R Z5602 u90 90),Z1306,Z1306⟩,⟨(R u109 Z2325 109),(R Z7200 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨(R u43 Z522 43),(R Z5011 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1499 94),Z5738,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u49 Z2579 49),(R Z7464 u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩,⟨⟨Z993,Z5248,Z993,Z993⟩,⟨Z1849,(R Z6227 u74 74),Z1849,Z1849⟩,⟨(R u56 Z2853 56),Z7696,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u70 Z1133 70),(R Z5418 u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6749 u74 74),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,Z3211,Z4480⟩⟩,⟨⟨⟨Z194,(R (R Z4950 u76 76) u126 126),Z194,Z194⟩,⟨Z1362,(R Z5624 u90 90),Z1362,Z1362⟩,⟨Z2435,(R Z7234 u74 74),Z2435,Z2435⟩,Z3559⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R (R Z5034 u76 76) u126 126),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1585,(R Z5765 u124 124),Z1585,Z1585⟩,⟨(R (R Z2680 u120 120) u124 124),Z7576,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3763⟩,⟨⟨Z1018,(R Z5274 u124 124),Z1018,Z1018⟩,⟨Z1887,Z6334,Z1887,Z1887⟩,⟨Z2946,Z7768,Z2946,Z2946⟩,(R (R Z4114 u76 76) u126 126)⟩,⟨⟨Z1159,Z5449,Z1159,Z1159⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z6821 u95 95),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,Z3270,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4626,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u95 95),Z5483,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u107 Z2238 107),Z6871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨(R u8 Z310 8),(R (R Z4980 u76 76) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1417,Z5666,Z1417,Z1417⟩,⟨(R u113 Z2512 113),Z7399,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3609⟩,⟨⟨Z894,(R Z5205 u124 124),Z894,Z894⟩,⟨Z1669,Z5818,Z1669,Z1669⟩,⟨(R u56 Z2750 56),Z7639,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3860⟩,⟨⟨Z1039,(R Z5312 u126 126),Z1039,Z1039⟩,⟨Z2017,Z6438,Z2017,Z2017⟩,(R u43 Z3019 43),Z4288⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4700 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R Z5579 u126 126),Z1254,Z1254⟩,⟨(R u107 Z2270 107),Z7167,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3433⟩,⟨⟨Z406,(R Z4997 u76 76),Z406,Z406⟩,⟨Z1444,(R Z5706 u124 124),Z1444,Z1444⟩,⟨(R u113 Z2549 113),Z7434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3658⟩,⟨⟨Z960,(R Z5235 u90 90),Z960,Z960⟩,⟨Z1775,Z5978,Z1775,Z1775⟩,⟨(R Z2836 u120 120),Z7671,(R Z2836 u120 120),(R Z2836 u120 120)⟩,Z3882⟩,⟨⟨Z1102,(R Z5370 u124 124),Z1102,Z1102⟩,⟨(R u56 (R u8 Z2059 8) 56),Z6556,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(R u45 Z3115 45),(R Z4432 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4930 u76 76),Z141,Z141⟩,⟨Z1315,(R Z5608 u90 90),Z1315,Z1315⟩,⟨(R u45 Z2332 45),(R Z7216 u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3517⟩,⟨⟨(R u107 Z556 107),(R Z5015 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z5744 u124 124),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u113 Z2605 113),Z7477,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩,⟨⟨Z999,(R Z5256 u126 126),Z999,Z999⟩,⟨Z1859,Z6298,Z1859,Z1859⟩,⟨(R u56 Z2860 56),Z7732,(R u56 Z2860 56),(R u56 Z2860 56)⟩,(R Z4083 u76 76)⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R Z5434 u90 90),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6781,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3236,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4955 u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1383,(R Z5631 u90 90),Z1383,Z1383⟩,⟨(R Z2482 u110 110),(R Z7242 u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3570⟩,⟨⟨(R u16 Z783 16),(R (R Z5040 u76 76) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1590,(R Z5772 u126 126),Z1590,Z1590⟩,⟨(R u49 Z2688 49),Z7586,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3794⟩,⟨⟨Z1022,(R Z5282 u124 124),Z1022,Z1022⟩,⟨(R u109 Z1924 109),Z6344,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2965,(R Z7809 u95 95),Z2965,Z2965⟩,Z4212⟩,⟨⟨Z1164,Z5455,Z1164,Z1164⟩,⟨(R u43 Z2213 43),Z6828,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u56 Z3275 56),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4640 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5492 u126 126),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2242,Z6876,Z2242,Z2242⟩,Z3324⟩,⟨⟨(R Z347 u72 72),(R (R Z4984 u76 76) u90 90),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1425,Z5681,Z1425,Z1425⟩,⟨(R u113 Z2517 113),Z7413,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨Z907,Z5210,Z907,Z907⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5830 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7645,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3864⟩,⟨⟨Z1063,Z5317,Z1063,Z1063⟩,⟨Z2032,Z6450,Z2032,Z2032⟩,(R u107 Z3045 107),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1278,(R Z5588 u90 90),Z1278,Z1278⟩,⟨(R u45 Z2300 45),Z7172,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3460⟩,⟨⟨Z469,(R Z5002 u76 76),Z469,Z469⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5711,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2553 113),Z7443,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩,⟨⟨Z983,(R Z5239 u90 90),Z983,Z983⟩,⟨Z1782,Z6008,Z1782,Z1782⟩,⟨(R u56 Z2842 56),Z7683,(R u56 Z2842 56),(R u56 Z2842 56)⟩,Z3886⟩,⟨⟨(R u94 Z1123 94),(R Z5400 u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6693,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,(R u109 Z3147 109),(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4935 u76 76) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1322,(R Z5612 u90 90),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7223 u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3527⟩,⟨⟨(R u16 Z577 16),(R Z5020 u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1573,(R Z5751 u124 124),Z1573,Z1573⟩,⟨(R u56 Z2646 56),Z7485,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3733⟩,⟨⟨Z1003,Z5263,Z1003,Z1003⟩,⟨Z1866,Z6306,Z1866,Z1866⟩,⟨(R u56 Z2866 56),(R Z7747 u95 95),(R u56 Z2866 56),(R u56 Z2866 56)⟩,(R Z4096 u76 76)⟩,⟨⟨Z1148,(R Z5438 u90 90),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6792,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3262 u95 95),Z4520⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4959 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,(R Z5638 u90 90),Z1395,Z1395⟩,⟨(R u49 Z2490 49),(R (R Z7249 u74 74) u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3578⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z5045 u76 76) u126 126),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1597,(R Z5777 u126 126),Z1597,Z1597⟩,⟨(R u113 Z2708 113),Z7595,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩,⟨⟨Z1026,(R Z5290 u126 126),Z1026,Z1026⟩,⟨Z1960,Z6384,Z1960,Z1960⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7817 u95 95),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,Z4224⟩,⟨⟨Z1175,Z5459,Z1175,Z1175⟩,⟨(R u43 Z2223 43),Z6842,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u56 Z3279 56),(R Z4582 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,Z5466,Z1184,Z1184⟩,⟨(R u107 Z2228 107),(R Z6857 u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4965 u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1409 u95 95),(R (R Z5645 u90 90) u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u49 Z2505 49),(R (R Z7265 u74 74) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3586⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5054 u76 76) u124 124) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1632,(R (R Z5786 u124 124) u126 126),Z1632,Z1632⟩,⟨(R u113 Z2719 113),Z7621,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3831⟩,⟨⟨Z1031,(R Z5301 u126 126),Z1031,Z1031⟩,⟨(R u70 Z1973 70),(R Z6418 u95 95),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2999,Z7842,Z2999,Z2999⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4664 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5501 u126 126),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u43 Z2247 43),(R Z7052 u74 74),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3339⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4990 u76 76) u90 90),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1431,(R Z5695 u124 124),Z1431,Z1431⟩,⟨Z2522,Z7424,Z2522,Z2522⟩,Z3637⟩,⟨⟨(R Z933 u90 90),Z5216,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,(R (R Z5860 u124 124) u126 126),Z1754,Z1754⟩,⟨(R u56 Z2796 56),(R Z7662 u95 95),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3875⟩,⟨⟨Z1090,Z5326,Z1090,Z1090⟩,⟨Z2049,Z6480,Z2049,Z2049⟩,Z3074,Z4352⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4923 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1302 u90 90),(R (R Z5596 u90 90) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 Z2319 109),(R (R Z7194 u74 74) u95 95),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3493⟩,⟨⟨(R Z485 u14 14),(R Z5007 u76 76),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1489 u30 30),(R Z5729 u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2558 113),Z7450,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩,⟨⟨Z990,(R (R Z5245 u90 90) u126 126),Z990,Z990⟩,⟨Z1840,(R Z6188 u74 74),Z1840,Z1840⟩,⟨(R u56 Z2850 56),Z7692,(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u94 Z1130 94),(R (R Z5415 u124 124) u126 126),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2077,Z6710,Z2077,Z2077⟩,(R Z3182 u30 30),Z4472⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4946 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1333 u30 30),(R Z5620 u90 90),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7231 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3553⟩,⟨⟨Z724,(R Z5028 u76 76),Z724,Z724⟩,⟨Z1582,(R Z5759 u126 126),Z1582,Z1582⟩,⟨(R Z2677 u120 120),Z7567,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3760⟩,⟨⟨Z1008,Z5269,Z1008,Z1008⟩,⟨Z1879,Z6326,Z1879,Z1879⟩,⟨(R u113 Z2928 113),Z7763,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4110 u76 76) u124 124)⟩,⟨⟨Z1153,Z5445,Z1153,Z1153⟩,⟨Z2178,Z6812,Z2178,Z2178⟩,Z3267,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4616 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1193,(R Z5471 u126 126),Z1193,Z1193⟩,⟨(R u107 Z2233 107),Z6868,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u8 Z305 8),(R (R Z4976 u76 76) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1414,Z5658,Z1414,Z1414⟩,⟨(R u113 Z2509 113),(R Z7289 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5195 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1662 94),Z5806,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨Z2734,Z7632,Z2734,Z2734⟩,Z3854⟩,⟨⟨Z1036,Z5306,Z1036,Z1036⟩,⟨(R u70 Z1985 70),Z6430,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u43 Z3009 43),Z7848,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4688 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5537,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u43 Z2251 43),Z7132,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩,⟨⟨(R u8 Z372 8),(R Z4994 u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1435,(R Z5700 u126 126),Z1435,Z1435⟩,⟨(R u49 Z2530 49),Z7430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩,⟨⟨Z957,Z5221,Z957,Z957⟩,⟨Z1771,(R Z5867 u124 124),Z1771,Z1771⟩,⟨Z2833,(R Z7666 u95 95),Z2833,Z2833⟩,Z3879⟩,⟨⟨Z1095,(R Z5346 u90 90),Z1095,Z1095⟩,⟨(R u8 Z2056 8),Z6532,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z3078,(R Z4424 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4927 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,(R Z5603 u90 90),Z1309,Z1309⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7201 u74 74),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3500⟩,⟨⟨(R u43 Z531 43),(R Z5012 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 Z1501 94),(R Z5740 u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u49 Z2588 49),(R Z7466 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3712⟩,⟨⟨Z995,Z5252,Z995,Z995⟩,⟨Z1853,(R Z6228 u74 74),Z1853,Z1853⟩,⟨(R u56 Z2855 56),(R Z7710 u95 95),(R u56 Z2855 56),(R u56 Z2855 56)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R Z5431 u90 90),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6758 u74 74),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,Z3232,Z4488⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4951 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,(R Z5626 u90 90),Z1365,Z1365⟩,⟨(R u16 Z2455 16),(R Z7236 u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3563⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R Z5035 u76 76),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1586,(R Z5766 u126 126),Z1586,Z1586⟩,⟨Z2681,Z7577,Z2681,Z2681⟩,Z3765⟩,⟨⟨Z1019,(R Z5275 u126 126),Z1019,Z1019⟩,⟨Z1890,Z6336,Z1890,Z1890⟩,⟨Z2958,(R Z7798 u95 95),Z2958,Z2958⟩,(R (R Z4116 u76 76) u126 126)⟩,⟨⟨Z1161,(R Z5451 u124 124),Z1161,Z1161⟩,⟨(R (R Z2204 u74 74) u110 110),Z6823,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,Z3271,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1199 u95 95),(R Z5485 u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u107 Z2239 107),Z6872,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3318⟩,⟨⟨Z340,(R (R Z4981 u76 76) u90 90),Z340,Z340⟩,⟨Z1419,(R Z5669 u124 124),Z1419,Z1419⟩,⟨(R u113 Z2513 113),Z7407,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨Z904,(R Z5206 u126 126),Z904,Z904⟩,⟨(R (R Z1676 u80 80) u95 95),Z5823,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨Z2754,Z7641,Z2754,Z2754⟩,Z3861⟩,⟨⟨Z1040,Z5313,Z1040,Z1040⟩,⟨Z2018,Z6440,Z2018,Z2018⟩,(R u107 Z3037 107),Z4294⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4702 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1255,Z5580,Z1255,Z1255⟩,⟨(R u107 Z2273 107),Z7168,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3436⟩,⟨⟨(R u1 Z414 1),(R (R Z4999 u76 76) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5707 u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2550 113),Z7438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩,⟨⟨Z962,(R Z5236 u90 90),Z962,Z962⟩,⟨Z1779,Z6005,Z1779,Z1779⟩,⟨(R Z2837 u120 120),Z7676,(R Z2837 u120 120),(R Z2837 u120 120)⟩,Z3883⟩,⟨⟨Z1108,(R Z5379 u124 124),Z1108,Z1108⟩,⟨(R u56 Z2061 56),Z6562,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u45 Z3121 45),(R Z4444 u90 90)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4931 u76 76),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1316,(R Z5609 u90 90),Z1316,Z1316⟩,⟨(R u45 Z2334 45),(R Z7217 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3519⟩,⟨⟨(R u107 Z557 107),(R Z5016 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R Z5745 u126 126),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u113 Z2614 113),Z7478,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3719⟩,⟨⟨Z1000,Z5257,Z1000,Z1000⟩,⟨Z1862,Z6300,Z1862,Z1862⟩,⟨(R u56 Z2861 56),(R Z7743 u95 95),(R u56 Z2861 56),(R u56 Z2861 56)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u94 Z1139 94),(R Z5435 u90 90),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6783,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3239,(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4956 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1388,(R Z5632 u90 90),Z1388,Z1388⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7244 u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3572⟩,⟨⟨(R u16 Z784 16),(R Z5041 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1591,Z5773,Z1591,Z1591⟩,⟨(R u49 Z2694 49),Z7591,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3797⟩,⟨⟨Z1023,(R Z5283 u126 126),Z1023,Z1023⟩,⟨Z1939,Z6348,Z1939,Z1939⟩,⟨Z2970,(R Z7812 u95 95),Z2970,Z2970⟩,Z4214⟩,⟨⟨Z1165,Z5456,Z1165,Z1165⟩,⟨(R u43 Z2214 43),Z6833,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3276,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4644 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1213 8),Z5494,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2243 43),Z6879,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3325⟩,⟨⟨(R Z348 u72 72),(R (R Z4985 u76 76) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1426,(R Z5684 u124 124),Z1426,Z1426⟩,⟨(R u113 Z2518 113),(R Z7415 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩,⟨⟨Z908,Z5212,Z908,Z908⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5835 u124 124) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2785 u126 126),Z7647,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3866⟩,⟨⟨Z1064,Z5320,Z1064,Z1064⟩,⟨Z2038,Z6456,Z2038,Z2038⟩,Z3063,Z4336⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4724 u124 124) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1279,(R Z5589 u90 90),Z1279,Z1279⟩,⟨(R u45 Z2301 45),(R Z7189 u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩,⟨⟨Z475,(R Z5003 u76 76),Z475,Z475⟩,⟨Z1466,(R Z5714 u124 124),Z1466,Z1466⟩,⟨(R u113 Z2554 113),(R Z7445 u95 95),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨Z985,(R Z5240 u90 90),Z985,Z985⟩,⟨(R u43 Z1789 43),Z6118,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2844 56),Z7684,(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4056 u76 76)⟩,⟨⟨(R u70 Z1124 70),(R Z5405 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u56 Z2066 56),Z6694,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z3153 u126 126),(R (R Z4458 u90 90) u124 124)⟩⟩,⟨⟨⟨Z165,(R Z4936 u76 76),Z165,Z165⟩,⟨Z1323,(R (R Z5614 u90 90) u124 124),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7225 u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3528⟩,⟨⟨Z579,(R Z5022 u76 76),Z579,Z579⟩,⟨Z1574,(R Z5752 u126 126),Z1574,Z1574⟩,⟨Z2648,Z7488,Z2648,Z2648⟩,Z3735⟩,⟨⟨Z1004,(R Z5265 u124 124),Z1004,Z1004⟩,⟨Z1867,Z6308,Z1867,Z1867⟩,⟨Z2893,Z7753,Z2893,Z2893⟩,(R Z4100 u76 76)⟩,⟨⟨Z1149,(R (R Z5440 u90 90) u124 124),Z1149,Z1149⟩,⟨Z2155,Z6800,Z2155,Z2155⟩,(R Z3263 u95 95),Z4524⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4960 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,(R (R Z5640 u90 90) u124 124),Z1400,Z1400⟩,⟨(R u49 Z2495 49),(R Z7251 u74 74),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3579⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5046 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1598,Z5778,Z1598,Z1598⟩,⟨(R u113 Z2712 113),Z7596,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3827⟩,⟨⟨Z1027,Z5291,Z1027,Z1027⟩,⟨Z1964,Z6402,Z1964,Z1964⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7825,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,Z4232⟩,⟨⟨Z1177,(R Z5462 u126 126),Z1177,Z1177⟩,⟨(R u43 Z2224 43),Z6844,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3280,(R Z4584 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4600,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1186,Z5467,Z1186,Z1186⟩,⟨(R u107 Z2229 107),Z6863,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3300⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4966 u76 76) u90 90),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1411 u95 95),(R (R (R Z5650 u90 90) u124 124) u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u113 Z2506 113),(R (R Z7270 u74 74) u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5055 u76 76) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1633 16),(R Z5787 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2720 113),Z7625,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3842⟩,⟨⟨Z1032,Z5302,Z1032,Z1032⟩,⟨(R u70 Z1976 70),Z6422,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u43 Z3002 43),Z7844,(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4668 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1228,(R (R Z5506 u124 124) u126 126),Z1228,Z1228⟩,⟨(R u43 Z2248 43),Z7081,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3351⟩,⟨⟨(R u8 Z359 8),(R Z4991 u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1432,(R Z5696 u126 126),Z1432,Z1432⟩,⟨(R u49 Z2524 49),(R Z7426 u95 95),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩,⟨⟨(R Z934 u90 90),Z5217,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,(R Z5861 u124 124),Z1755,Z1755⟩,⟨(R u56 Z2797 56),(R Z7663 u95 95),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3876⟩,⟨⟨Z1091,(R Z5327 u90 90),Z1091,Z1091⟩,⟨(R u56 Z2052 56),Z6488,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3075,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4924 u76 76) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u90 90),(R Z5597 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2322 109),(R Z7196 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩,⟨⟨Z512,(R (R Z5009 u76 76) u124 124),Z512,Z512⟩,⟨(R Z1491 u30 30),(R Z5730 u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2575,Z7451,Z2575,Z2575⟩,Z3707⟩,⟨⟨Z991,(R Z5246 u90 90),Z991,Z991⟩,⟨Z1841,(R Z6196 u74 74),Z1841,Z1841⟩,⟨(R u56 Z2851 56),Z7693,(R u56 Z2851 56),(R u56 Z2851 56)⟩,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u70 Z1131 70),(R Z5416 u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2080,Z6712,Z2080,Z2080⟩,(R Z3183 u30 30),Z4474⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4947 u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1360,(R (R Z5622 u90 90) u124 124),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7232 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3555⟩,⟨⟨(R u16 Z732 16),(R Z5030 u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1583,Z5760,Z1583,Z1583⟩,⟨(R Z2678 u124 124),Z7568,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3761⟩,⟨⟨Z1009,Z5271,Z1009,Z1009⟩,⟨Z1882,Z6328,Z1882,Z1882⟩,⟨(R u113 Z2934 113),Z7764,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4111 u76 76) u124 124)⟩,⟨⟨Z1154,Z5446,Z1154,Z1154⟩,⟨Z2179,Z6816,Z2179,Z2179⟩,Z3268,(R Z4544 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1195 u95 95),(R Z5478 u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u107 Z2234 107),Z6869,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u8 Z308 8),(R (R Z4977 u76 76) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1415,(R Z5660 u124 124),Z1415,Z1415⟩,⟨(R u113 Z2510 113),(R Z7292 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5199,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1664 94),(R (R Z5814 u124 124) u126 126),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u56 Z2748 56),Z7633,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3858⟩,⟨⟨Z1037,(R (R Z5310 u124 124) u126 126),Z1037,Z1037⟩,⟨(R u70 Z1988 70),Z6434,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u43 Z3015 43),Z7851,(R u43 Z3015 43),(R u43 Z3015 43)⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5539 u124 124),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u43 Z2252 43),Z7161,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3418⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4995 u76 76),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1437,Z5701,Z1437,Z1437⟩,⟨(R u49 Z2531 49),Z7432,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩,⟨⟨Z958,(R Z5222 u90 90),Z958,Z958⟩,⟨Z1772,(R Z5868 u126 126),Z1772,Z1772⟩,⟨(R Z2834 u120 120),Z7668,(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3880⟩,⟨⟨Z1096,(R (R Z5349 u90 90) u124 124),Z1096,Z1096⟩,⟨(R u56 Z2057 56),Z6552,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3105,(R Z4426 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4928 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1310,(R (R Z5605 u90 90) u124 124),Z1310,Z1310⟩,⟨(R u45 Z2330 45),(R Z7213 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3501⟩,⟨⟨(R u107 Z551 107),(R Z5013 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1510,(R Z5741 u126 126),Z1510,Z1510⟩,⟨(R u113 Z2603 113),Z7468,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3713⟩,⟨⟨Z997,Z5253,Z997,Z997⟩,⟨Z1856,(R Z6232 u74 74),Z1856,Z1856⟩,⟨(R u56 Z2858 56),Z7728,(R u56 Z2858 56),(R u56 Z2858 56)⟩,(R Z4081 u76 76)⟩,⟨⟨(R u94 Z1136 94),(R Z5432 u90 90),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6760 u74 74),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,Z3234,Z4494⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4953 u76 76) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1371,(R (R Z5629 u90 90) u124 124),Z1371,Z1371⟩,⟨Z2456,(R Z7237 u74 74),Z2456,Z2456⟩,Z3566⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z5036 u76 76),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1587,Z5767,Z1587,Z1587⟩,⟨(R u49 Z2682 49),Z7578,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩,⟨⟨Z1020,Z5276,Z1020,Z1020⟩,⟨(R u45 Z1892 45),Z6338,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2959,(R Z7802 u95 95),Z2959,Z2959⟩,(R Z4202 u90 90)⟩,⟨⟨Z1162,(R Z5452 u126 126),Z1162,Z1162⟩,⟨(R (R Z2206 u74 74) u110 110),Z6824,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u56 Z3272 56),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4630,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,Z5487,Z1201,Z1201⟩,⟨(R u107 Z2240 107),Z6873,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3320⟩,⟨⟨Z343,(R (R Z4982 u76 76) u90 90),Z343,Z343⟩,⟨Z1420,(R Z5670 u126 126),Z1420,Z1420⟩,⟨(R u113 Z2515 113),Z7410,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z905,Z5207,Z905,Z905⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5825 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7642,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3862⟩,⟨⟨Z1041,(R Z5314 u90 90),Z1041,Z1041⟩,⟨Z2020,Z6442,Z2020,Z2020⟩,(R u107 Z3042 107),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4704 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1275,(R (R Z5584 u124 124) u126 126),Z1275,Z1275⟩,⟨(R u45 Z2297 45),Z7169,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3437⟩,⟨⟨(R u65 Z446 65),(R (R Z5000 u76 76) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5708,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2551 113),Z7440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩,⟨⟨Z967,(R Z5237 u90 90),Z967,Z967⟩,⟨Z1780,Z6006,Z1780,Z1780⟩,⟨(R Z2838 u120 120),Z7678,(R Z2838 u120 120),(R Z2838 u120 120)⟩,Z3884⟩,⟨⟨(R (R Z1119 u6 6) u30 30),(R Z5387 u124 124),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨(R u8 Z2062 8),Z6564,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u109 Z3143 109),(R Z4448 u90 90)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4932 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1317,(R Z5610 u90 90),Z1317,Z1317⟩,⟨(R u45 Z2335 45),(R Z7221 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3521⟩,⟨⟨(R u107 Z558 107),(R (R Z5018 u76 76) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u94 (R u78 Z1559 78) 94),Z5746,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨Z2628,Z7479,Z2628,Z2628⟩,Z3721⟩,⟨⟨Z1001,Z5259,Z1001,Z1001⟩,⟨Z1863,Z6302,Z1863,Z1863⟩,⟨(R u56 Z2864 56),(R Z7744 u95 95),(R u56 Z2864 56),(R u56 Z2864 56)⟩,(R Z4088 u76 76)⟩,⟨⟨(R u70 Z1140 70),(R Z5436 u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6787,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3260 u95 95),Z4514⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4957 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1389,(R (R Z5635 u90 90) u124 124),Z1389,Z1389⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7246 u74 74),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3574⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5042 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1592,Z5774,Z1592,Z1592⟩,⟨(R u49 Z2699 49),Z7592,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3799⟩,⟨⟨Z1024,Z5286,Z1024,Z1024⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨Z2972,(R Z7813 u95 95),Z2972,Z2972⟩,Z4216⟩,⟨⟨Z1166,Z5457,Z1166,Z1166⟩,⟨(R u43 Z2216 43),Z6838,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3277,(R Z4578 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4648,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1214 56),(R Z5496 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u43 Z2244 43),Z6880,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3326⟩,⟨⟨(R Z349 u72 72),(R (R Z4986 u76 76) u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1427,(R Z5685 u126 126),Z1427,Z1427⟩,⟨(R u113 Z2519 113),Z7421,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩,⟨⟨(R Z930 u90 90),Z5213,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(R Z5837 u126 126),Z1731,Z1731⟩,⟨(R (R Z2786 u120 120) u126 126),Z7648,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z3868⟩,⟨⟨Z1065,Z5322,Z1065,Z1065⟩,⟨Z2043,(R Z6462 u95 95),Z2043,Z2043⟩,Z3067,Z4340⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4728 u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1293,(R Z5592 u90 90),Z1293,Z1293⟩,⟨(R u45 Z2306 45),(R Z7190 u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨Z479,(R Z5004 u76 76),Z479,Z479⟩,⟨Z1477,Z5716,Z1477,Z1477⟩,⟨(R u113 Z2555 113),Z7447,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩,⟨⟨Z986,(R Z5241 u90 90),Z986,Z986⟩,⟨(R u107 Z1815 107),(R Z6174 u74 74),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2845 56),Z7687,(R u56 Z2845 56),(R u56 Z2845 56)⟩,(R Z4061 u76 76)⟩,⟨⟨Z1125,(R Z5409 u124 124),Z1125,Z1125⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6696,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,Z3179,(R (R Z4460 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4937 u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1327,(R (R Z5615 u90 90) u126 126),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7226 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3531⟩,⟨⟨(R u16 Z582 16),(R Z5023 u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1575,Z5754,Z1575,Z1575⟩,⟨Z2652,Z7500,Z2652,Z2652⟩,Z3739⟩,⟨⟨Z1005,(R Z5266 u126 126),Z1005,Z1005⟩,⟨Z1875,Z6310,Z1875,Z1875⟩,⟨(R u49 Z2902 49),Z7758,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4102 u76 76)⟩,⟨⟨Z1150,(R (R Z5441 u90 90) u126 126),Z1150,Z1150⟩,⟨Z2175,Z6805,Z2175,Z2175⟩,Z3264,Z4528⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4961 u76 76),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1401,(R (R Z5641 u90 90) u126 126),Z1401,Z1401⟩,⟨(R u49 Z2496 49),(R Z7253 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3581⟩,⟨⟨(R u16 Z796 16),(R (R Z5048 u76 76) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1625,(R Z5780 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2713 113),(R Z7608 u95 95),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3828⟩,⟨⟨Z1028,(R Z5296 u126 126),Z1028,Z1028⟩,⟨(R Z1966 u6 6),Z6404,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7828,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,Z4234⟩,⟨⟨Z1178,Z5463,Z1178,Z1178⟩,⟨(R u43 Z2225 43),Z6846,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u56 Z3281 56),Z4586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20653 ok20653)
