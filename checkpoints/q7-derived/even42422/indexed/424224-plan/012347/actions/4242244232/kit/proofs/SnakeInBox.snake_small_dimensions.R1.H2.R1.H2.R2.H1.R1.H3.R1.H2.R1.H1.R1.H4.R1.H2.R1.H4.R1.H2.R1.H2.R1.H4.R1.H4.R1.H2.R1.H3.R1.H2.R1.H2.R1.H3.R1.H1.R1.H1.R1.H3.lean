import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25956 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198981) (lf 3589) (lf 3589)) (node (lf 30249665183) (lf 15418152481820) (lf 30249665183) (lf 30249665183)) (node (lf 21998972991536) (lf 7262025213843520) (lf 21998972991536) (lf 21998972991536)) (node (lf 54887) (lf 16790411339818) (lf 54887) (lf 54887))) (node (node (lf 27022144137) (lf 221561) (lf 27022144137) (lf 27022144137)) (node (lf 14642600491) (lf 7894102402167838) (lf 14642600491) (lf 14642600491)) (node (lf 20748875) (lf 28361959444) (lf 20748875) (lf 20748875)) (node (lf 65919723) (lf 6697973865543730) (lf 65919723) (lf 65919723))) (node (node (lf 7259959083209862) (lf 8950044010512400) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25950507665) (lf 47737900) (lf 25950507665) (lf 25950507665)) (node (lf 30253883085) (lf 7330599735944200) (lf 30253883085) (lf 30253883085)) (lf 31780457)) (node (node (lf 14430743) (lf 27420301336) (lf 14430743) (lf 14430743)) (node (lf 33738290859) (lf 17480549957684) (lf 33738290859) (lf 33738290859)) (node (lf 25473561) (lf 7331287467587596) (lf 25473561) (lf 25473561)) (lf 206095))) (node (node (node (lf 3412485) (lf 216399) (lf 3412485) (lf 3412485)) (node (lf 59854980) (lf 14595931543580) (lf 59854980) (lf 59854980)) (node (lf 11428729413) (lf 15420037840968) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 16245755795536) (lf 27576901) (lf 27576901))) (node (node (lf 53287563) (lf 34142485556) (lf 53287563) (lf 53287563)) (node (lf 14911036943) (lf 15414400696350) (lf 14911036943) (lf 14911036943)) (node (lf 5984586550283113484) (lf 14526160865322) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 31871060172) (lf 8601229849581628) (lf 31871060172) (lf 31871060172))) (node (node (lf 19499129481) (lf 13214557419544) (lf 19499129481) (lf 19499129481)) (node (lf 32529542323) (lf 27411912748) (lf 32529542323) (lf 32529542323)) (node (lf 42515) (lf 5991120222297100) (lf 42515) (lf 42515)) (lf 64346813)) (node (node (lf 19253271211016) (lf 12528165338140) (lf 19253271211016) (lf 19253271211016)) (node (lf 8740166173) (lf 17484844941364) (lf 8740166173) (lf 8740166173)) (node (lf 42571) (lf 6626088460504078) (lf 42571) (lf 42571)) (lf 212253))) (node (node (node (lf 10228231) (lf 218459) (lf 10228231) (lf 10228231)) (node (lf 6587436553) (lf 34124394524) (lf 6587436553) (lf 6587436553)) (node (lf 20746823) (lf 30120394836) (lf 20746823) (lf 20746823)) (node (lf 31252071) (lf 8386822127777830) (lf 31252071) (lf 31252071))) (node (node (lf 4830534739116168196) (lf 11976528377872) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 32128197295) (lf 25008567336) (lf 32128197295) (lf 32128197295)) (node (lf 8318658068973708) (lf 11013942417416) (lf 8318658068973708) (lf 8318658068973708)) (lf 17486886587566)) (node (node (lf 28097987217) (lf 22588444696) (lf 28097987217) (lf 28097987217)) (node (lf 10915272581729302) (lf 17478134032430) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8599858840176788) (lf 11703822603276) (lf 8599858840176788) (lf 8599858840176788)) (lf 17557085600958)) (node (node (lf 41760395) (lf 25786603548) (lf 41760395) (lf 41760395)) (node (lf 17062196791) (lf 27696602166) (lf 17062196791) (lf 17062196791)) (node (lf 8811378329097370) (lf 15964432289812) (lf 8811378329097370) (lf 8811378329097370)) (lf 197931))) (node (node (node (lf 9808654857) (lf 207209) (lf 9808654857) (lf 9808654857)) (node (lf 87595) (lf 23395327006) (lf 87595) (lf 87595)) (node (lf 14114132489) (lf 14519710525452) (lf 14114132489) (lf 14114132489)) (node (lf 12674634408300584) (lf 8317003675764778) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 10615537167) (lf 12526286301200) (lf 10615537167) (lf 10615537167)) (node (lf 8737021485) (lf 34135407656) (lf 8737021485) (lf 8737021485)) (node (lf 7825252091006094) (lf 12116138418184) (lf 7825252091006094) (lf 7825252091006094)) (lf 15729994293)) (node (node (lf 7121154581) (lf 12527377345560) (lf 7121154581) (lf 7121154581)) (node (lf 25817600152) (lf 8951422426589230) (lf 25817600152) (lf 25817600152)) (node (lf 108231) (lf 6626363069977612) (lf 108231) (lf 108231)) (lf 209815)) (node (node (lf 10069198377856014) (lf 24979728412) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 34276212383) (lf 27429214266) (lf 34276212383) (lf 34276212383)) (node (lf 65119) (lf 8175713477752852) (lf 65119) (lf 65119)) (lf 214327)))) (node (node (node (node (lf 69253) (lf 209221) (lf 69253) (lf 69253)) (node (lf 30249665169) (lf 13769684058140) (lf 30249665169) (lf 30249665169)) (node (lf 50691745) (lf 7895893671979072) (lf 50691745) (lf 50691745)) (node (lf 124645) (lf 14317315465264) (lf 124645) (lf 124645))) (node (node (lf 7048439728771718) (lf 210303) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8200149517) (lf 7190827272011806) (lf 8200149517) (lf 8200149517)) (node (lf 53843595) (lf 22858999338) (lf 53843595) (lf 53843595)) (node (lf 62772939) (lf 6909218880781372) (lf 62772939) (lf 62772939))) (node (node (lf 10876100109) (lf 7895337473710096) (lf 10876100109) (lf 10876100109)) (node (lf 25816289424) (lf 15418152481836) (lf 25816289424) (lf 25816289424)) (node (lf 30253883025) (lf 8175711867140104) (lf 30253883025) (lf 30253883025)) (lf 33355323)) (node (node (lf 14429703) (lf 28494047256) (lf 14429703) (lf 14429703)) (node (lf 8809175004832922) (lf 26875039796) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59093717) (lf 8316587332369420) (lf 59093717) (lf 59093717)) (lf 216337))) (node (node (node (lf 18098693) (lf 214357) (lf 18098693) (lf 18098693)) (node (lf 5298136284355380230) (lf 17482160576540) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5840189336398889988) (lf 27702369356) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 6626366559638566) (lf 62247653) (lf 62247653))) (node (node (lf 44906123) (lf 48788515) (lf 44906123) (lf 44906123)) (node (lf 8468059663) (lf 44062760) (lf 8468059663) (lf 8468059663)) (node (lf 31863445133) (lf 16795916888106) (lf 31863445133) (lf 31863445133)) (lf 17074789935)) (node (node (lf 21647138441) (lf 20432566296) (lf 21647138441) (lf 21647138441)) (node (lf 15719492147) (lf 15421642156076) (lf 15719492147) (lf 15719492147)) (node (lf 108179) (lf 11015017211916) (lf 108179) (lf 108179)) (lf 33618516156)) (node (node (lf 42283669) (lf 14177439071260) (lf 42283669) (lf 42283669)) (node (lf 97855) (lf 7049680686969910) (lf 97855) (lf 97855)) (node (lf 63003) (lf 6626775655276558) (lf 63003) (lf 63003)) (lf 220445))) (node (node (node (lf 37556871) (lf 213345) (lf 37556871) (lf 37556871)) (node (lf 46486183) (lf 7259546749259806) (lf 46486183) (lf 46486183)) (node (lf 52792967) (lf 34146942036) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 6908254392180778) (lf 61197991) (lf 61197991))) (node (node (lf 27552717445) (lf 6766276462525456) (lf 27552717445) (lf 27552717445)) (node (lf 25681548943) (lf 13216719601704) (lf 25681548943) (lf 25681548943)) (node (lf 14919441935) (lf 7327988395808776) (lf 14919441935) (lf 14919441935)) (lf 124531)) (node (node (lf 7330465535302796) (lf 17475181238296) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 50163367) (lf 8949360842271790) (lf 50163367) (lf 50163367)) (node (lf 61017) (lf 13490529011724) (lf 61017) (lf 61017)) (lf 33354337)) (node (node (lf 12803069781130) (lf 22556) (lf 12803069781130) (lf 12803069781130)) (node (lf 8470158879) (lf 14592988194870) (lf 8470158879) (lf 8470158879)) (node (lf 25475613) (lf 6696458010512404) (lf 25475613) (lf 25475613)) (lf 198961))) (node (node (node (lf 4758337233298133510) (lf 203117) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7931188747) (lf 41445406) (lf 7931188747) (lf 7931188747)) (node (lf 5912387943877871624) (lf 14523468636172) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31333140648) (lf 6697286402335792) (lf 31333140648) (lf 31333140648))) (node (node (lf 27821153931) (lf 6767925729979408) (lf 27821153931) (lf 27821153931)) (node (lf 8737021457) (lf 24979728428) (lf 8737021457) (lf 8737021457)) (node (lf 107089) (lf 6626087655197704) (lf 107089) (lf 107089)) (lf 64342741)) (node (node (lf 4974933053048890372) (lf 7471889128649752) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8471737899) (lf 45674542) (lf 8471737899) (lf 8471737899)) (node (lf 114327) (lf 8596687921632268) (lf 114327) (lf 114327)) (lf 216327)) (node (node (lf 21381328527) (lf 26652) (lf 21381328527) (lf 21381328527)) (node (lf 34275686063) (lf 7895892866672698) (lf 34275686063) (lf 34275686063)) (node (lf 130783) (lf 11704633152550) (lf 130783) (lf 130783)) (lf 212283)))) (node (node (node (node (lf 71303) (lf 214345) (lf 71303) (lf 71303)) (node (lf 15418974878864) (lf 50364444) (lf 15418974878864) (lf 15418974878864)) (node (lf 50684577) (lf 30115151936) (lf 50684577) (lf 50684577)) (node (lf 118467) (lf 16791216646192) (lf 118467) (lf 118467))) (node (node (lf 19667467) (lf 221567) (lf 19667467) (lf 19667467)) (node (lf 89647) (lf 13215377424414) (lf 89647) (lf 89647)) (node (lf 105037) (lf 31730778220) (lf 105037) (lf 105037)) (node (lf 8812479994762410) (lf 7331843665856572) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6581131785) (lf 28491950096) (lf 6581131785) (lf 6581131785)) (node (lf 7933290003) (lf 50364460) (lf 7933290003) (lf 7933290003)) (node (lf 30253879953) (lf 8175849306094600) (lf 30253879953) (lf 30253879953)) (lf 128699)) (node (node (lf 41758355) (lf 15413595389976) (lf 41758355) (lf 41758355)) (node (lf 96829) (lf 27411912756) (lf 96829) (lf 96829)) (node (lf 59093657) (lf 8319473550413836) (lf 59093657) (lf 59093657)) (lf 199957))) (node (node (node (lf 51712645) (lf 210263) (lf 51712645) (lf 51712645)) (node (lf 5299825684776764422) (lf 55617564) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 28641168005) (lf 53538892) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 8315628749348902) (lf 62245573) (lf 62245573))) (node (node (lf 10339228171) (lf 61507) (lf 10339228171) (lf 10339228171)) (node (lf 14914706983) (lf 8948810281147432) (lf 14914706983) (lf 14914706983)) (node (lf 31864494733) (lf 15350796159024) (lf 31864494733) (lf 31864494733)) (lf 12886153763527726)) (node (node (lf 21647137417) (lf 6555171302161432) (lf 21647137417) (lf 21647137417)) (node (lf 10844766129644564) (lf 30096277548) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 6128138514200037396) (lf 6273007517968396) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 32811104444)) (node (node (lf 7610840062175368) (lf 21237873692) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17062723131) (lf 12806281786422) (lf 17062723131) (lf 17062723131)) (node (lf 128733) (lf 7331287736023054) (lf 128733) (lf 128733)) (lf 217375))) (node (node (node (lf 52252295) (lf 220075) (lf 52252295) (lf 52252295)) (node (lf 90793) (lf 12803044300830) (lf 90793) (lf 90793)) (node (lf 10890808901) (lf 17484844953696) (lf 10890808901) (lf 10890808901)) (node (lf 64868007) (lf 6697285597029418) (lf 64868007) (lf 64868007))) (node (node (lf 27418237578) (lf 22586347536) (lf 27418237578) (lf 27418237578)) (node (lf 32123997839) (lf 7473128226723880) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485730830) (lf 6624438387743752) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 64874163)) (node (node (lf 4938833749578622995) (lf 11977621527576) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8668436843023510) (lf 8949635720180782) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 36375) (lf 16789063919628) (lf 36375) (lf 36375)) (lf 197891)) (node (node (lf 9998691925767188) (lf 12530312829980) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25954186935) (lf 47771702) (lf 25954186935) (lf 25954186935)) (node (lf 59095765) (lf 8315214016566292) (lf 59095765) (lf 59095765)) (lf 199987))) (node (node (node (lf 27017941639) (lf 199029) (lf 27017941639) (lf 27017941639)) (node (lf 31590276779) (lf 7049402587835422) (lf 31590276779) (lf 31590276779)) (node (lf 31327621769) (lf 15349981412364) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 7331292299425840) (lf 120427) (lf 120427))) (node (node (lf 27824824975) (lf 8949356815739920) (lf 27824824975) (lf 27824824975)) (node (lf 8737018385) (lf 26668) (lf 8737018385) (lf 8737018385)) (node (lf 13040393801) (lf 7330049980126216) (lf 13040393801) (lf 13040393801)) (lf 31780407)) (node (node (lf 14588969297028) (lf 8949632767390744) (lf 14588969297028) (lf 14588969297028)) (node (lf 5660817894048293914) (lf 47737908) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8670640303869078) (lf 7330462833860620) (lf 8670640303869078) (lf 8670640303869078)) (lf 206089)) (node (node (lf 7824008820896910) (lf 13768341875740) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 34275683999) (lf 30113579066) (lf 34275683999) (lf 34275683999)) (node (lf 30255981217) (lf 12117486886954) (lf 30255981217) (lf 30255981217)) (lf 209815)))) (node (node (node (node (lf 99979) (lf 216397) (lf 99979) (lf 99979)) (node (lf 26147) (lf 14595394670620) (lf 26147) (lf 26147)) (node (lf 101059) (lf 27432884296) (lf 101059) (lf 101059)) (node (lf 16661580728514) (lf 16243339876414) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 4794436536768141323) (lf 30115938332) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 14911036971) (lf 28495620126) (lf 14911036971) (lf 14911036971)) (node (lf 14651005453) (lf 14523476500522) (lf 14651005453) (lf 14651005453)) (node (lf 12814616116631596) (lf 8317830725410876) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 9575649051678728) (lf 34129116176) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420955041973266) (lf 52465708) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15421268398224) (lf 8317823746088968) (lf 15421268398224) (lf 15421268398224)) (lf 65918651)) (node (node (lf 19244814706696) (lf 17475181277208) (lf 19244814706696) (lf 19244814706696)) (node (lf 8202775085) (lf 55617588) (lf 8202775085) (lf 8202775085)) (node (lf 47691) (lf 11428945218574) (lf 47691) (lf 47691)) (lf 217369))) (node (node (node (lf 76421) (lf 221527) (lf 76421) (lf 76421)) (node (lf 15828877659782) (lf 30096277532) (lf 15828877659782) (lf 15828877659782)) (node (lf 8036082504795268) (lf 15420843147342) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117445) (lf 6909078489036838) (lf 117445) (lf 117445))) (node (node (lf 6047408653) (lf 7469551592681488) (lf 6047408653) (lf 6047408653)) (node (lf 32124526251) (lf 44066856) (lf 32124526251) (lf 32124526251)) (node (lf 7754883078391948) (lf 14526165583932) (lf 7754883078391948) (lf 7754883078391948)) (lf 34288291503)) (node (node (lf 28097979021) (lf 21246262296) (lf 28097979021) (lf 28097979021)) (node (lf 10911423350197270) (lf 34124394540) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 32939281045) (lf 7328538688497676) (lf 32939281045) (lf 32939281045)) (lf 6885977045520137278)) (node (node (lf 7616011) (lf 44060700) (lf 7616011) (lf 7616011)) (node (lf 17062723119) (lf 26891292726) (lf 17062723119) (lf 17062723119)) (node (lf 108187) (lf 12116141563924) (lf 108187) (lf 108187)) (lf 200999))) (node (node (node (lf 3359904261) (lf 207203) (lf 3359904261) (lf 3359904261)) (node (lf 119465) (lf 21237880862) (lf 119465) (lf 119465)) (node (lf 14112034313) (lf 14522662278152) (lf 14112034313) (lf 14112034313)) (node (lf 16267907625) (lf 7331291494119466) (lf 16267907625) (lf 16267907625))) (node (node (lf 6316368399) (lf 17474107496464) (lf 6316368399) (lf 6316368399)) (node (lf 8386960926004366) (lf 30108860456) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 32132931215) (lf 7328538151626760) (lf 32132931215) (lf 32132931215)) (lf 16271074901)) (node (node (lf 47003283) (lf 20432578584) (lf 47003283) (lf 47003283)) (node (lf 50680473) (lf 27426068526) (lf 50680473) (lf 50680473)) (node (lf 114393) (lf 7329775639088140) (lf 114393) (lf 114393)) (lf 201987)) (node (node (lf 81439) (lf 45636636) (lf 81439) (lf 81439)) (node (lf 25954184863) (lf 25818595386) (lf 25954184863) (lf 25954184863)) (node (lf 113365) (lf 7330463907602452) (lf 113365) (lf 113365)) (lf 219445))) (node (node (node (lf 27017941637) (lf 214393) (lf 27017941637) (lf 27017941637)) (node (lf 31455794826) (lf 12528182651934) (lf 31455794826) (lf 31455794826)) (node (lf 8177644761352328) (lf 15972885909516) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152843) (lf 8316592164207664) (lf 29152843) (lf 29152843))) (node (node (lf 7258857692533894) (lf 7190825392963600) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 10700453749739536) (lf 13768341875756) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 10891858449) (lf 7330462296989704) (lf 10891858449) (lf 10891858449)) (lf 66973427)) (node (node (lf 77335) (lf 13214572118040) (lf 77335) (lf 77335)) (node (lf 25685227163) (lf 24995984436) (lf 25685227163) (lf 25685227163)) (node (lf 31765077) (lf 8175025209238540) (lf 31765077) (lf 31765077)) (lf 199949)) (node (node (lf 25946308249) (lf 47737884) (lf 25946308249) (lf 25946308249)) (node (lf 98881) (lf 34140126266) (lf 98881) (lf 98881)) (node (lf 15491736379552) (lf 13491876431914) (lf 15491736379552) (lf 15491736379552)) (lf 217409))))) (node (node (node (node (node (lf 9733) (lf 200005) (lf 9733) (lf 9733)) (node (lf 25946305169) (lf 48788508) (lf 25946305169) (lf 25946305169)) (node (lf 50691773) (lf 27430787136) (lf 50691773) (lf 50691773)) (node (lf 6381115388755739682) (lf 12942925920304) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 5921439234722948) (lf 199555) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8199099917) (lf 25005945886) (lf 8199099917) (lf 8199099917)) (node (lf 20223499) (lf 14522665423892) (lf 20223499) (lf 20223499)) (node (lf 62248651) (lf 8175717504284722) (lf 62248651) (lf 62248651))) (node (node (lf 74257) (lf 7472850127589392) (lf 74257) (lf 74257)) (node (lf 13217941770384) (lf 24459111468) (lf 13217941770384) (lf 13217941770384)) (node (lf 28105874065) (lf 6697968228399112) (lf 28105874065) (lf 28105874065)) (lf 31779433)) (node (node (lf 14429715) (lf 14039205845016) (lf 14429715) (lf 14429715)) (node (lf 25684698795) (lf 14045636759604) (lf 25684698795) (lf 25684698795)) (node (lf 31765065) (lf 8175712404011020) (lf 31765065) (lf 31765065)) (lf 211217))) (node (node (node (lf 5509637) (lf 221519) (lf 5509637) (lf 5509637)) (node (lf 116868) (lf 15420568410140) (lf 116868) (lf 116868)) (node (lf 11427678725) (lf 52490312) (lf 11427678725) (lf 11427678725)) (node (lf 30726757) (lf 16386415975528) (lf 30726757) (lf 30726757))) (node (node (lf 40705675) (lf 47737891) (lf 40705675) (lf 40705675)) (node (lf 8468059687) (lf 41480222) (lf 8468059687) (lf 8468059687)) (node (lf 5984586550283110412) (lf 14527771484202) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 122479) (lf 8317006360119358) (lf 122479) (lf 122479))) (node (node (lf 21647138445) (lf 14039194286104) (lf 21647138445) (lf 21647138445)) (node (lf 32528492178) (lf 17482160576556) (lf 32528492178) (lf 32528492178)) (node (lf 109267) (lf 6202226456402956) (lf 109267) (lf 109267)) (lf 64338621)) (node (node (lf 19253271209992) (lf 13215362726940) (lf 19253271209992) (lf 19253271209992)) (node (lf 8201198109) (lf 61492) (lf 8201198109) (lf 8201198109)) (node (lf 42523) (lf 6204150870201358) (lf 42523) (lf 42523)) (lf 215325))) (node (node (node (lf 10231303) (lf 221531) (lf 10231303) (lf 10231303)) (node (lf 14105727527) (lf 6133646834028574) (lf 14105727527) (lf 14105727527)) (node (lf 5876288089845695494) (lf 15421648453716) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 29150791) (lf 8316590822030374) (lf 29150791) (lf 29150791))) (node (node (lf 4830535838627795972) (lf 13213483677712) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 32124526223) (lf 7190828614189096) (lf 32124526223) (lf 32124526223)) (node (lf 106063) (lf 5990982246471688) (lf 106063) (lf 106063)) (lf 16455422287022)) (node (node (lf 6203464102779016) (lf 15413589071896) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 50163379) (lf 7893829671742510) (lf 50163379) (lf 50163379)) (node (lf 8600133718083732) (lf 12116139466764) (lf 8600133718083732) (lf 8600133718083732)) (lf 17557083503806)) (node (node (lf 49102491) (lf 26862442524) (lf 49102491) (lf 49102491)) (node (lf 8471207455) (lf 14180671331382) (lf 8471207455) (lf 8471207455)) (node (lf 113245) (lf 16239310198804) (lf 113245) (lf 113245)) (lf 199979))) (node (node (node (lf 4757210232804084740) (lf 209257) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 7931189803) (lf 11978426833950) (lf 7931189803) (lf 7931189803)) (node (lf 5912387943877872708) (lf 14522126453772) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333388969) (lf 8319477576945706) (lf 31333388969) (lf 31333388969))) (node (node (lf 4865508142411944966) (lf 37775376) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589012497) (lf 17477328760872) (lf 6589012497) (lf 6589012497)) (node (lf 8389164252632206) (lf 12940772145160) (lf 8389164252632206) (lf 8389164252632206)) (lf 13096848487663700)) (node (node (lf 11416121877) (lf 8949357889481752) (lf 11416121877) (lf 11416121877)) (node (lf 50417816) (lf 30110433326) (lf 50417816) (lf 50417816)) (node (lf 126675) (lf 6907838048785420) (lf 126675) (lf 126675)) (lf 218023)) (node (node (lf 5155429569463331854) (lf 25786607644) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684700831) (lf 14043769247802) (lf 25684700831) (lf 25684700831)) (node (lf 48671) (lf 8316450967156756) (lf 48671) (lf 48671)) (lf 219447)))) (node (node (node (node (lf 71301) (lf 206151) (lf 71301) (lf 71301)) (node (lf 13215790084240) (lf 14044563013660) (lf 13215790084240) (lf 13215790084240)) (node (lf 25954181793) (lf 28504533056) (lf 25954181793) (lf 25954181793)) (node (lf 117443) (lf 15966582919216) (lf 117443) (lf 117443))) (node (node (lf 7048439728771716) (lf 211867) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14645748269) (lf 7261196016713758) (lf 14645748269) (lf 14645748269)) (node (lf 61710027) (lf 28364587050) (lf 61710027) (lf 61710027)) (node (lf 62772907) (lf 7331431348993084) (lf 62772907) (lf 62772907))) (node (node (lf 6581132809) (lf 27418204176) (lf 6581132809) (lf 6581132809)) (node (lf 7933291059) (lf 48788524) (lf 7933291059) (lf 7933291059)) (node (lf 30253882057) (lf 8316449356544008) (lf 30253882057) (lf 30253882057)) (lf 130811)) (node (node (lf 41759383) (lf 14588961663000) (lf 41759383) (lf 41759383)) (node (lf 8809175004828826) (lf 17481623703604) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 56994505) (lf 7331837223405580) (lf 56994505) (lf 56994505)) (lf 220433))) (node (node (node (lf 37032581) (lf 217429) (lf 37032581) (lf 37032581)) (node (lf 5299825684777029154) (lf 14596199980060) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840189336935760900) (lf 28507678796) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 8315216432485414) (lf 64344805) (lf 64344805))) (node (node (lf 53302923) (lf 58820192) (lf 53302923) (lf 53302923)) (node (lf 14914706987) (lf 6556272961281064) (lf 14914706987) (lf 14914706987)) (node (lf 31864494789) (lf 14525088692272) (lf 31864494789) (lf 31864494789)) (lf 12886153764588590)) (node (node (lf 23798817423) (lf 17475181230104) (lf 23798817423) (lf 23798817423)) (node (lf 15717393941) (lf 55617580) (lf 15717393941) (lf 15717393941)) (node (lf 109141) (lf 5850795049756684) (lf 109141) (lf 109141)) (lf 33618507964)) (node (node (lf 40184457) (lf 14589757504540) (lf 40184457) (lf 40184457)) (node (lf 8740697655) (lf 7471893155181622) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 7330463102296078) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 210207))) (node (node (node (lf 43848327) (lf 215393) (lf 43848327) (lf 43848327)) (node (lf 86695) (lf 22590017566) (lf 86695) (lf 86695)) (node (lf 54365831) (lf 17483234340948) (lf 54365831) (lf 54365831)) (node (lf 64872167) (lf 8174891796815914) (lf 64872167) (lf 64872167))) (node (node (lf 19364385924) (lf 21244165136) (lf 19364385924) (lf 19364385924)) (node (lf 32128196267) (lf 8950047231737896) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853485732934) (lf 8313150821636104) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 30729779)) (node (node (lf 7330465535302792) (lf 6415533324393496) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 50163351) (lf 7894104549651502) (lf 50163351) (lf 50163351)) (node (lf 45591) (lf 15964430192652) (lf 45591) (lf 45591)) (lf 33354305)) (node (node (lf 8194894349) (lf 31479836) (lf 8194894349) (lf 8194894349)) (node (lf 17062194735) (lf 8951423500331062) (lf 17062194735) (lf 17062194735)) (node (lf 24422989) (lf 8314939138657300) (lf 24422989) (lf 24422989)) (lf 201009))) (node (node (node (lf 4758337233298133508) (lf 197999) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 5370334616419582986) (lf 21237884958) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 28104298181) (lf 14523737072652) (lf 28104298181) (lf 28104298181)) (node (lf 16042568028328) (lf 8315767530480688) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21378702983) (lf 7471613176998928) (lf 21378702983) (lf 21378702983)) (node (lf 8737020457) (lf 26862446636) (lf 8737020457) (lf 8737020457)) (node (lf 10892384841) (lf 7329775102217224) (lf 10892384841) (lf 10892384841)) (lf 32946899156)) (node (node (lf 28628560531) (lf 7894101596861464) (lf 28628560531) (lf 28628560531)) (node (lf 8471209515) (lf 34136980526) (lf 8471209515) (lf 8471209515)) (node (lf 126663) (lf 6274931663331340) (lf 126663) (lf 126663)) (lf 198921)) (node (node (lf 25677346447) (lf 31483932) (lf 25677346447) (lf 25677346447)) (node (lf 34275686047) (lf 28502960186) (lf 34275686047) (lf 34275686047)) (node (lf 114335) (lf 12116950016038) (lf 114335) (lf 114335)) (lf 215355)))) (node (node (node (node (lf 75399) (lf 216393) (lf 75399) (lf 75399)) (node (lf 15418974875792) (lf 25801293852) (lf 15418974875792) (lf 15418974875792)) (node (lf 13288409751712) (lf 50393152) (lf 13288409751712) (lf 13288409751712)) (node (lf 124651) (lf 14318926078012) (lf 124651) (lf 124651))) (node (node (lf 7085579) (lf 20432569880) (lf 7085579) (lf 7085579)) (node (lf 6589011495) (lf 26885001246) (lf 6589011495) (lf 6589011495)) (node (lf 14649955909) (lf 31985818707) (lf 14649955909) (lf 14649955909)) (node (lf 121453) (lf 8176268602279996) (lf 121453) (lf 121453))) (node (node (lf 10876099081) (lf 8951418400057360) (lf 10876099081) (lf 10876099081)) (node (lf 15449482771) (lf 14045636759596) (lf 15449482771) (lf 15449482771)) (node (lf 15421268400328) (lf 8316586795498504) (lf 15421268400328) (lf 15421268400328)) (lf 66975475)) (node (node (lf 41758343) (lf 8952244107526168) (lf 41758343) (lf 41758343)) (node (lf 8740173365) (lf 54041652) (lf 8740173365) (lf 8740173365)) (node (lf 56988313) (lf 8600948529221644) (lf 56988313) (lf 56988313)) (lf 211225))) (node (node (node (lf 39131781) (lf 213335) (lf 39131781) (lf 39131781)) (node (lf 24607806119) (lf 28485658652) (lf 24607806119) (lf 24607806119)) (node (lf 30791801541) (lf 34144844876) (lf 30791801541) (lf 30791801541)) (node (lf 121573) (lf 6626916315456550) (lf 121573) (lf 121573))) (node (node (lf 6047406603) (lf 99960) (lf 6047406603) (lf 6047406603)) (node (lf 14910508559) (lf 13766462826536) (lf 14910508559) (lf 14910508559)) (node (lf 29715958413) (lf 15971284734000) (lf 29715958413) (lf 29715958413)) (lf 34288293583)) (node (node (lf 28089588361) (lf 6766277536267288) (lf 28089588361) (lf 28089588361)) (node (lf 21181183846932) (lf 17484844941356) (lf 21181183846932) (lf 21181183846932)) (node (lf 6128983214411523092) (lf 6624851241478156) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 130687)) (node (node (lf 79387) (lf 17475986537500) (lf 79387) (lf 79387)) (node (lf 8740695599) (lf 8949636793922614) (lf 8740695599) (lf 8740695599)) (node (lf 113307) (lf 8175712672446478) (lf 113307) (lf 113307)) (lf 218399))) (node (node (node (lf 70153) (lf 221537) (lf 70153) (lf 70153)) (node (lf 46486153) (lf 14589757511710) (lf 46486153) (lf 46486153)) (node (lf 14112034373) (lf 66649208) (lf 14112034373) (lf 14112034373)) (node (lf 60657319) (lf 8315766725174314) (lf 60657319) (lf 60657319))) (node (node (lf 27417449604) (lf 12526286297104) (lf 27417449604) (lf 27417449604)) (node (lf 32128196239) (lf 27424495656) (lf 32128196239) (lf 32128196239)) (node (lf 32132931275) (lf 7328125834763272) (lf 32132931275) (lf 32132931275)) (lf 65922739)) (node (node (lf 40708755) (lf 13214557431832) (lf 40708755) (lf 40708755)) (node (lf 50687657) (lf 7261198164197422) (lf 50687657) (lf 50687657)) (node (lf 60951) (lf 5992769489751052) (lf 60951) (lf 60951)) (lf 199555)) (node (node (lf 9998691925767180) (lf 12805191785500) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25954186927) (lf 34139077686) (lf 25954186927) (lf 25954186927)) (node (lf 59095757) (lf 6626776460582932) (lf 59095757) (lf 59095757)) (lf 211253))) (node (node (node (lf 20573393541) (lf 203659) (lf 20573393541) (lf 20573393541)) (node (lf 25010198154) (lf 7471615056047134) (lf 25010198154) (lf 25010198154)) (node (lf 8177645701663940) (lf 14526153000972) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29153899) (lf 8175717235849264) (lf 29153899) (lf 29153899))) (node (node (lf 23529856647) (lf 6768200607888400) (lf 23529856647) (lf 23529856647)) (node (lf 10700453750265896) (lf 31483948) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 10892382737) (lf 8174474916549640) (lf 10892382737) (lf 10892382737)) (lf 31254071)) (node (node (lf 28494080658) (lf 7190826466705432) (lf 28494080658) (lf 28494080658)) (node (lf 5660817894048289818) (lf 24459111476) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111193) (lf 8174887770284044) (lf 111193) (lf 111193)) (lf 208137)) (node (node (lf 7824008820894862) (lf 14043220831260) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 34275679903) (lf 15418158792762) (lf 34275679903) (lf 34275679903)) (node (lf 15491736383696) (lf 12254925841450) (lf 15491736383696) (lf 15491736383696)) (lf 211265)))) (node (node (node (node (lf 99987) (lf 210255) (lf 99987) (lf 99987)) (node (lf 60117637) (lf 52465692) (lf 60117637) (lf 60117637)) (node (lf 102083) (lf 27701320776) (lf 102083) (lf 102083)) (node (lf 117349) (lf 16380778830910) (lf 117349) (lf 117349))) (node (node (lf 37558923) (lf 99868) (lf 37558923) (lf 37558923)) (node (lf 8468586023) (lf 14589766969374) (lf 8468586023) (lf 8468586023)) (node (lf 14649952781) (lf 14523744937002) (lf 14649952781) (lf 14649952781)) (node (lf 12814616116631596) (lf 8319479992864828) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 9575653213215756) (lf 17474107535376) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 5516420955310408722) (lf 26875039788) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 15421267873936) (lf 8388192490790920) (lf 15421267873936) (lf 15421267873936)) (lf 65923821)) (node (node (lf 9857674860046344) (lf 21217950748) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8202775069) (lf 28485658676) (lf 8202775069) (lf 8202775069)) (node (lf 63069) (lf 12116139991054) (lf 63069) (lf 63069)) (lf 218393))) (node (node (node (lf 51718789) (lf 210267) (lf 51718789) (lf 51718789)) (node (lf 15829951401606) (lf 17484844941340) (lf 15829951401606) (lf 15829951401606)) (node (lf 8036632260609156) (lf 54063182) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118375) (lf 7331290957248550) (lf 118375) (lf 118375))) (node (node (lf 10342375949) (lf 20438855696) (lf 10342375949) (lf 10342375949)) (node (lf 25682075303) (lf 24471694376) (lf 25682075303) (lf 25682075303)) (node (lf 8317833031813260) (lf 15971287879740) (lf 8317833031813260) (lf 8317833031813260)) (lf 32138698415)) (node (node (lf 23798817417) (lf 10878109891608) (lf 23798817417) (lf 23798817417)) (node (lf 10915272581735462) (lf 15416541866030) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 8600134121530564) (lf 8172963624921100) (lf 8600134121530564) (lf 8600134121530564)) (lf 34291441343)) (node (node (lf 15481371) (lf 22580056092) (lf 15481371) (lf 15481371)) (node (lf 17062723103) (lf 13768354467894) (lf 17062723103) (lf 17062723103)) (node (lf 128715) (lf 12253580518420) (lf 128715) (lf 128715)) (lf 202023))) (node (node (node (lf 5509489161) (lf 209251) (lf 5509489161) (lf 5509489161)) (node (lf 61166217) (lf 17475986544670) (lf 61166217) (lf 61166217)) (node (lf 14114132549) (lf 14523467587592) (lf 14114132549) (lf 14114132549)) (node (lf 12674634408839208) (lf 8175716430542890) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10611335695) (lf 6767375974161424) (lf 10611335695) (lf 10611335695)) (node (lf 8386960926002318) (lf 15415742873640) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32132404935) (lf 8313700577454088) (lf 32132404935) (lf 32132404935)) (lf 15733664309)) (node (node (lf 7400970914441363) (lf 17475181242392) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50425000) (lf 27694505006) (lf 50425000) (lf 50425000)) (node (lf 111303) (lf 8314938064915468) (lf 111303) (lf 111303)) (lf 203659)) (node (node (lf 10069194215795726) (lf 23385365532) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 34276212407) (lf 26892341306) (lf 34276212407) (lf 34276212407)) (node (lf 113357) (lf 8174888844025876) (lf 113357) (lf 113357)) (lf 220469))) (node (node (node (lf 27022135941) (lf 215971) (lf 27022135941) (lf 27022135941)) (node (lf 16105367754378) (lf 8949358694788126) (lf 16105367754378) (lf 16105367754378)) (node (lf 8177645701663880) (lf 16795909023756) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29152811) (lf 8317004481071152) (lf 29152811) (lf 29152811))) (node (node (lf 7259957204161670) (lf 7261194137665552) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25950510761) (lf 14043220831276) (lf 25950510761) (lf 25950510761)) (node (lf 13040392721) (lf 8174887233413128) (lf 13040392721) (lf 13040392721)) (lf 66973415)) (node (node (lf 6565395) (lf 7472851201331224) (lf 6565395) (lf 6565395)) (node (lf 25416263339) (lf 15418957791284) (lf 25416263339) (lf 25416263339)) (node (lf 23374361) (lf 8315762698642444) (lf 23374361) (lf 23374361)) (lf 203021)) (node (node (lf 30241275545) (lf 24459111452) (lf 30241275545) (lf 30241275545)) (node (lf 8740698673) (lf 17479744679994) (lf 8740698673) (lf 8740698673)) (node (lf 15491735330976) (lf 15965777612842) (lf 15491735330976) (lf 15491735330976)) (lf 219457))))) (node (node (node (node (node (lf 5639) (lf 202053) (lf 5639) (lf 5639)) (node (lf 30241272465) (lf 24995984412) (lf 30241272465) (lf 30241272465)) (node (lf 25954187953) (lf 14044574554176) (lf 25954187953) (lf 25954187953)) (node (lf 118501) (lf 13080364874800) (lf 118501) (lf 118501))) (node (node (lf 7047339141565572) (lf 201607) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645746219) (lf 12803060560926) (lf 14645746219) (lf 14645746219)) (node (lf 54368971) (lf 14523470733332) (lf 54368971) (lf 54368971)) (node (lf 62248619) (lf 8316454993688626) (lf 62248619) (lf 62248619))) (node (node (lf 2285640201) (lf 26881331216) (lf 2285640201) (lf 2285640201)) (node (lf 25816292520) (lf 17479207775276) (lf 25816292520) (lf 25816292520)) (node (lf 30253883081) (lf 6909074462504968) (lf 30253883081) (lf 30253883081)) (lf 13237654830239832)) (node (node (lf 8138247) (lf 27688737816) (lf 8138247) (lf 8138247)) (node (lf 25684694683) (lf 14595394670644) (lf 25684694683) (lf 25684694683)) (node (lf 23368217) (lf 8316449893414924) (lf 23368217) (lf 23368217)) (lf 213265))) (node (node (node (lf 18092549) (lf 211285) (lf 18092549) (lf 18092549)) (node (lf 7394316839) (lf 53516316) (lf 7394316839) (lf 7394316839)) (node (lf 11428727301) (lf 34143796296) (lf 11428727301) (lf 11428727301)) (node (lf 28625477) (lf 6204154091426854) (lf 28625477) (lf 28625477))) (node (node (lf 44899979) (lf 47744566) (lf 44899979) (lf 44899979)) (node (lf 6319525391) (lf 34132786206) (lf 6319525391) (lf 6319525391)) (node (lf 31864494795) (lf 15971283161130) (lf 31864494795) (lf 31864494795)) (node (lf 14926257711) (lf 8319480261300286) (lf 14926257711) (lf 14926257711))) (node (node (lf 23794622093) (lf 15413589063704) (lf 23794622093) (lf 23794622093)) (node (lf 32529540754) (lf 54041644) (lf 32529540754) (lf 32529540754)) (node (lf 108227) (lf 6624438924614668) (lf 108227) (lf 108227)) (lf 62241469)) (node (node (lf 42283671) (lf 13765120637980) (lf 42283671) (lf 42283671)) (node (lf 50690747) (lf 66649140) (lf 50690747) (lf 50690747)) (node (lf 63051) (lf 6626363338413070) (lf 63051) (lf 63051)) (lf 217373))) (node (node (node (lf 18619911) (lf 207763) (lf 18619911) (lf 18619911)) (node (lf 14103629321) (lf 7048440515153950) (lf 14103629321) (lf 14103629321)) (node (lf 54366919) (lf 8952252160589908) (lf 54366919) (lf 54366919)) (node (lf 29150759) (lf 6274935689863210) (lf 29150759) (lf 29150759))) (node (node (lf 4830535840238408708) (lf 37763088) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 23533014671) (lf 7894516061208616) (lf 23533014671) (lf 23533014671)) (node (lf 14919441995) (lf 6202088480577544) (lf 14919441995) (lf 14919441995)) (lf 17486886575278)) (node (node (lf 7329364009621640) (lf 39868440) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 48064167) (lf 24473267246) (lf 48064167) (lf 48064167)) (node (lf 48729) (lf 12940773193740) (lf 48729) (lf 48729)) (lf 17556546632894)) (node (node (lf 49100435) (lf 28476200988) (lf 49100435) (lf 49100435)) (node (lf 17062196783) (lf 7895892329801782) (lf 17062196783) (lf 17062196783)) (node (lf 25475669) (lf 6203876797598740) (lf 25475669) (lf 25475669)) (lf 203051))) (node (node (node (lf 4758337232222555140) (lf 199021) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6320051723) (lf 12528165349406) (lf 6320051723) (lf 6320051723)) (node (lf 5911824443228325896) (lf 15346760174604) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31332864681) (lf 8601227433662506) (lf 31332864681) (lf 31332864681))) (node (node (lf 4866635141830415366) (lf 19358836752) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8737021481) (lf 45636652) (lf 8737021481) (lf 8737021481)) (node (lf 8389164252630158) (lf 15964429144072) (lf 8389164252630158) (lf 8389164252630158)) (lf 13096848487663668)) (node (node (lf 11422413333) (lf 7049676660438040) (lf 11422413333) (lf 11422413333)) (node (lf 95803) (lf 15416548180014) (lf 95803) (lf 95803)) (node (lf 108183) (lf 8174475453420556) (lf 108183) (lf 108183)) (lf 220075)) (node (node (lf 21650814607) (lf 27669325852) (lf 21650814607) (lf 21650814607)) (node (lf 34275686071) (lf 27697650746) (lf 34275686071) (lf 34275686071)) (node (lf 115423) (lf 8597925945964564) (lf 115423) (lf 115423)) (lf 220471)))) (node (node (node (node (lf 75397) (lf 211273) (lf 75397) (lf 75397)) (node (lf 15414813339792) (lf 14594320924700) (lf 15414813339792) (lf 15414813339792)) (node (lf 50690737) (lf 14594330372160) (lf 50690737) (lf 50690737)) (node (lf 120551) (lf 16241460828208) (lf 120551) (lf 120551))) (node (node (lf 3938827) (lf 217471) (lf 3938827) (lf 3938827)) (node (lf 14642600461) (lf 7472302250819614) (lf 14642600461) (lf 14642600461)) (node (lf 54367883) (lf 25543353918) (lf 54367883) (lf 54367883)) (node (lf 65918635) (lf 8316593774820412) (lf 65918635) (lf 65918635))) (node (node (lf 10876100105) (lf 14038132103184) (lf 10876100105) (lf 10876100105)) (node (lf 15449483827) (lf 24995984428) (lf 15449483827) (lf 15449483827)) (node (lf 28105347729) (lf 8386818101245960) (lf 28105347729) (lf 28105347729)) (lf 128755)) (node (node (lf 40185479) (lf 8951419473799192) (lf 40185479) (lf 40185479)) (node (lf 8809037429298330) (lf 14595931543604) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 56994457) (lf 8316999649232908) (lf 56994457) (lf 56994457)) (lf 210195))) (node (node (node (lf 39129733) (lf 218453) (lf 39129733) (lf 39129733)) (node (lf 5299825134215644166) (lf 54041628) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 28642218693) (lf 30118297676) (lf 28642218693) (lf 28642218693)) (node (lf 119525) (lf 6274935152992294) (lf 119525) (lf 119525))) (node (node (lf 72205) (lf 30115950688) (lf 72205) (lf 72205)) (node (lf 14910510607) (lf 23397948456) (lf 14910510607) (lf 14910510607)) (node (lf 28105345677) (lf 15349722413104) (lf 28105345677) (lf 28105345677)) (lf 12885122300288046)) (node (node (lf 28093784719) (lf 6132958833949720) (lf 28093784719) (lf 28093784719)) (node (lf 15719492117) (lf 17483234322476) (lf 15719492117) (lf 15719492117)) (node (lf 15725791765) (lf 5991532539160588) (lf 15725791765) (lf 15725791765)) (lf 33616410812)) (node (node (lf 42283657) (lf 15414394371100) (lf 42283657) (lf 42283657)) (node (lf 8740697647) (lf 7894105623393334) (lf 8740697647) (lf 8740697647)) (node (lf 113363) (lf 6697969033705486) (lf 113363) (lf 113363)) (lf 213279))) (node (node (node (lf 43851399) (lf 217441) (lf 43851399) (lf 43851399)) (node (lf 44387977) (lf 21220055070) (lf 44387977) (lf 44387977)) (node (lf 8106588688450694) (lf 58781792) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770887) (lf 8315629286219818) (lf 62770887) (lf 62770887))) (node (node (lf 14038137640068) (lf 6766963657297936) (lf 14038137640068) (lf 14038137640068)) (node (lf 32123999887) (lf 7472853348814888) (lf 32123999887) (lf 32123999887)) (node (lf 6020121941324106766) (lf 11014210853896) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 64875251)) (node (node (lf 7330465535301768) (lf 6556270813797400) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 64847543) (lf 25010140206) (lf 64847543) (lf 64847543)) (node (lf 42567) (lf 16239308101644) (lf 42567) (lf 42567)) (lf 33342017)) (node (node (lf 9996488740972556) (lf 34124355612) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17062194719) (lf 30112530486) (lf 17062194719) (lf 17062194719)) (node (lf 24422941) (lf 6204151675507732) (lf 24422941) (lf 24422941)) (lf 203057))) (node (node (node (lf 20573393543) (lf 209263) (lf 20573393543) (lf 20573393543)) (node (lf 5372024291182269986) (lf 6556821374921758) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28104297097) (lf 14525079255052) (lf 28104297097) (lf 28104297097)) (node (lf 31333126312) (lf 6697973597108272) (lf 31333126312) (lf 31333126312))) (node (node (lf 27821153927) (lf 24465402896) (lf 27821153927) (lf 27821153927)) (node (lf 6588486161) (lf 28476205100) (lf 6588486161) (lf 6588486161)) (node (lf 13040393805) (lf 6204150064894984) (lf 13040393805) (lf 13040393805)) (lf 126583)) (node (node (lf 28628560517) (lf 25004373016) (lf 28628560517) (lf 28628560517)) (node (lf 5658706694147429402) (lf 17478134067246) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 102039) (lf 6626775386841100) (lf 102039) (lf 102039)) (lf 200969)) (node (node (lf 7821947101064334) (lf 34124359708) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25683648159) (lf 14593525065786) (lf 25683648159) (lf 25683648159)) (node (lf 115297) (lf 12941583743014) (lf 115297) (lf 115297)) (lf 219451)))) (node (node (node (node (lf 99975) (lf 211277) (lf 99975) (lf 99975)) (node (lf 20003) (lf 17480549957660) (lf 20003) (lf 20003)) (node (lf 35395) (lf 34141699136) (lf 35395) (lf 35395)) (node (lf 120515) (lf 15968193531964) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 20432586264) (lf 11279883) (lf 11279883)) (node (lf 8468586027) (lf 27421874206) (lf 8468586027) (lf 8468586027)) (node (lf 14651005509) (lf 14522670142502) (lf 14651005509) (lf 14651005509)) (node (lf 14657821229) (lf 8317006091683900) (lf 14657821229) (lf 14657821229))) (node (node (lf 10884489741) (lf 30102568976) (lf 10884489741) (lf 10884489741)) (node (lf 5516420955310679586) (lf 14595394670636) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 14390073069712) (lf 7331836686534664) (lf 14390073069712) (lf 14390073069712)) (lf 66975467)) (node (node (lf 48053911) (lf 39907352) (lf 48053911) (lf 48053911)) (node (lf 8740173357) (lf 27680349236) (lf 8740173357) (lf 8740173357)) (node (lf 48733) (lf 8601223407130636) (lf 48733) (lf 48733)) (lf 213273))) (node (node (node (lf 72325) (lf 214359) (lf 72325) (lf 72325)) (node (lf 12530342776454) (lf 17483234322460) (lf 12530342776454) (lf 12530342776454)) (node (lf 8036632798268098) (lf 28508203086) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342725) (lf 6697285060158502) (lf 64342725) (lf 64342725))) (node (node (lf 10342373899) (lf 66684542) (lf 10342373899) (lf 10342373899)) (node (lf 23802500775) (lf 14041341782056) (lf 23802500775) (lf 23802500775)) (node (lf 31863442061) (lf 15972895346736) (lf 31863442061) (lf 31863442061)) (lf 34288293551)) (node (node (lf 23798817421) (lf 7469964983286808) (lf 23798817421) (lf 23798817421)) (node (lf 93751) (lf 61484) (lf 93751) (lf 93751)) (node (lf 6128982939130169364) (lf 6695219986180108) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 33355375)) (node (node (lf 8141339) (lf 13216704909340) (lf 8141339) (lf 8141339)) (node (lf 8740695583) (lf 25817546806) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 8316450161850382) (lf 108235) (lf 108235)) (lf 220447))) (node (node (node (lf 3359904263) (lf 197987) (lf 3359904263) (lf 3359904263)) (node (lf 61170345) (lf 15414394378270) (lf 61170345) (lf 61170345)) (node (lf 9816541705) (lf 14518635730952) (lf 9816541705) (lf 9816541705)) (node (lf 8671741968485542) (lf 6697972791801898) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27418237572) (lf 37771280) (lf 27418237572) (lf 27418237572)) (node (lf 6697148857535630) (lf 27692932136) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28105873039) (lf 11015016163336) (lf 28105873039) (lf 28105873039)) (lf 8813030826419378)) (node (node (lf 47000211) (lf 15413589075992) (lf 47000211) (lf 47000211)) (node (lf 50687641) (lf 25815449646) (lf 50687641) (lf 50687641)) (node (lf 6165082517612825622) (lf 6203875723856908) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 199939)) (node (node (lf 5119330265992800268) (lf 14591904996380) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25954186911) (lf 17479207809078) (lf 25954186911) (lf 25954186911)) (node (lf 115421) (lf 6697145205284884) (lf 115421) (lf 115421)) (lf 212277))) (node (node (node (lf 22720877189) (lf 211321) (lf 22720877189) (lf 22720877189)) (node (lf 31455796395) (lf 7893827524258846) (lf 31455796395) (lf 31455796395)) (node (lf 7614145052117128) (lf 15350786721804) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28628523) (lf 8316454725253168) (lf 28628523) (lf 28628523))) (node (node (lf 27829026447) (lf 25002275856) (lf 27829026447) (lf 27829026447)) (node (lf 10699422554935312) (lf 34124359724) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 13040393745) (lf 8315212405953544) (lf 13040393745) (lf 13040393745)) (lf 33353319)) (node (node (lf 28493292676) (lf 7472301445513240) (lf 28493292676) (lf 28493292676)) (node (lf 25685227187) (lf 15418152481844) (lf 25685227187) (lf 25685227187)) (node (lf 25473621) (lf 8315625259687948) (lf 25473621) (lf 25473621)) (lf 216331)) (node (node (lf 7824008685366414) (lf 14592978742300) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 6768549873409182) (lf 8952248670928954) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 7931769028452512) (lf 12942120613930) (lf 7931769028452512) (lf 7931769028452512)) (lf 213313)))) (node (node (node (node (lf 13351210519684) (lf 213327) (lf 13351210519684) (lf 13351210519684)) (node (lf 86148) (lf 26875039772) (lf 86148) (lf 86148)) (node (lf 104131) (lf 14183087250504) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 15969267273796) (lf 28627557) (lf 28627557))) (node (node (lf 40704651) (lf 99892) (lf 40704651) (lf 40704651)) (node (lf 6589009423) (lf 8951420279105566) (lf 6589009423) (lf 6589009423)) (node (lf 5984586550283113540) (lf 14525087119402) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248653) (lf 8389848737566780) (lf 62248653) (lf 62248653))) (node (node (lf 9575653213215752) (lf 10878086297624) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32664022707) (lf 17481623703596) (lf 32664022707) (lf 32664022707)) (node (lf 43603) (lf 8599298724896776) (lf 43603) (lf 43603)) (lf 65923773)) (node (node (lf 19253271211028) (lf 11978407427100) (lf 19253271211028) (lf 19253271211028)) (node (lf 8202770973) (lf 58769460) (lf 8202770973) (lf 8202770973)) (node (lf 47643) (lf 12940773718030) (lf 47643) (lf 47643)) (lf 220441))) (node (node (node (lf 100997) (lf 212315) (lf 100997) (lf 100997)) (node (lf 15829952974470) (lf 61468) (lf 15829952974470) (lf 15829952974470)) (node (lf 8036632797480068) (lf 34145369166) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29151847) (lf 8175715893671974) (lf 29151847) (lf 29151847))) (node (node (lf 10346570253) (lf 10464719286288) (lf 10346570253) (lf 10346570253)) (node (lf 32124526247) (lf 7049678807921704) (lf 32124526247) (lf 32124526247)) (node (lf 8318658068976780) (lf 5005819820644360) (lf 8318658068976780) (lf 8318658068976780)) (lf 34288279215)) (node (node (lf 28093784713) (lf 8947708622027800) (lf 28093784713) (lf 28093784713)) (node (lf 10915272581735446) (lf 45639726) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 7755433910044820) (lf 8313701114325004) (lf 7755433910044820) (lf 7755433910044820)) (lf 34290392767)) (node (node (lf 15482395) (lf 13654044) (lf 15482395) (lf 15482395)) (node (lf 8471211567) (lf 27428165686) (lf 8471211567) (lf 8471211567)) (node (lf 104091) (lf 12940775290900) (lf 104091) (lf 104091)) (lf 207143))) (node (node (node (lf 9804456457) (lf 199017) (lf 9804456457) (lf 9804456457)) (node (lf 61170345) (lf 6767377853209630) (lf 61170345) (lf 61170345)) (node (lf 10890807817) (lf 15348101308424) (lf 10890807817) (lf 10890807817)) (node (lf 12673603213496360) (lf 8316453919946794) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10615529999) (lf 7893275889392656) (lf 10615529999) (lf 10615529999)) (node (lf 90673) (lf 8952246255009832) (lf 90673) (lf 90673)) (node (lf 32132404879) (lf 11428943645704) (lf 32132404879) (lf 32132404879)) (lf 16271067733)) (node (node (lf 76309) (lf 7893826718952472) (lf 76309) (lf 76309)) (node (lf 50424984) (lf 28499814446) (lf 50424984) (lf 50424984)) (node (lf 126681) (lf 6204150601765900) (lf 126681) (lf 126681)) (lf 206083)) (node (node (lf 10069198377858070) (lf 17478134029340) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25954180767) (lf 13768891338810) (lf 25954180767) (lf 25954180767)) (node (lf 49759) (lf 8315626333429780) (lf 49759) (lf 49759)) (lf 210231))) (node (node (node (lf 22722978441) (lf 217465) (lf 22722978441) (lf 22722978441)) (node (lf 8200149547) (lf 6768202486936606) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701662856) (lf 14522663851022) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28087851) (lf 8319478382252080) (lf 28087851) (lf 28087851))) (node (node (lf 7259959083474570) (lf 7894512839983120) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 23802499729) (lf 14180660309036) (lf 23802499729) (lf 23802499729)) (node (lf 13040390673) (lf 8315624722817032) (lf 13040390673) (lf 13040390673)) (lf 66973367)) (node (node (lf 8139287) (lf 26883428376) (lf 8139287) (lf 8139287)) (node (lf 25416263323) (lf 50364468) (lf 25416263323) (lf 25416263323)) (node (lf 25473609) (lf 6697968765270028) (lf 25473609) (lf 25473609)) (lf 200975)) (node (node (lf 25946308241) (lf 17479207775260) (lf 25946308241) (lf 25946308241)) (node (lf 17071677) (lf 7472856570040384) (lf 17071677) (lf 17071677)) (node (lf 52837) (lf 16240655521834) (lf 52837) (lf 52837)) (lf 220481))))) (node (node (node (node (node (lf 4650039322884967428) (lf 206149) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30249665177) (lf 17479744648220) (lf 30249665177) (lf 30249665177)) (node (lf 50691761) (lf 27699223616) (lf 50691761) (lf 50691761)) (node (lf 120549) (lf 13492681738288) (lf 120549) (lf 120549))) (node (node (lf 7048439726935172) (lf 213919) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14641550861) (lf 7050089782607902) (lf 14641550861) (lf 14641550861)) (node (lf 61709003) (lf 15348104454164) (lf 61709003) (lf 61709003)) (node (lf 65920747) (lf 8316592432643122) (lf 65920747) (lf 65920747))) (node (node (lf 6581132813) (lf 13763254194192) (lf 6581132813) (lf 6581132813)) (node (lf 25816292496) (lf 14593515615276) (lf 25816292496) (lf 25816292496)) (node (lf 28105872017) (lf 7331286930716680) (lf 28105872017) (lf 28105872017)) (lf 128635)) (node (node (lf 14433815) (lf 7895888303269912) (lf 14433815) (lf 14433815)) (node (lf 33738815147) (lf 52465716) (lf 33738815147) (lf 33738815147)) (node (lf 31765017) (lf 8386818638116876) (lf 31765017) (lf 31765017)) (lf 215313))) (node (node (node (lf 18094597) (lf 212309) (lf 18094597) (lf 18094597)) (node (lf 13838868007) (lf 27411912732) (lf 13838868007) (lf 13838868007)) (node (lf 5840188786643076100) (lf 17481623728200) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722629) (lf 6274522836128806) (lf 30722629) (lf 30722629))) (node (node (lf 53288587) (lf 51211318) (lf 53288587) (lf 53288587)) (node (lf 14910510631) (lf 17475986583582) (lf 14910510631) (lf 14910510631)) (node (lf 27567950477) (lf 16246161070122) (lf 27567950477) (lf 27567950477)) (lf 14925209135)) (node (node (lf 28089589389) (lf 39860248) (lf 28089589389) (lf 28089589389)) (node (lf 8201201173) (lf 17482429013036) (lf 8201201173) (lf 8201201173)) (node (lf 124627) (lf 7328126371634188) (lf 124627) (lf 124627)) (lf 33618516188)) (node (node (lf 21649238665) (lf 14039999593500) (lf 21649238665) (lf 21649238665)) (node (lf 50428602) (lf 34124394548) (lf 50428602) (lf 50428602)) (node (lf 38427) (lf 6696732083115022) (lf 38427) (lf 38427)) (lf 218397))) (node (node (node (lf 4722237929827078151) (lf 211297) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 14105727497) (lf 7189178004557854) (lf 14105727497) (lf 14105727497)) (node (lf 60658375) (lf 55636052) (lf 60658375) (lf 60658375)) (node (lf 62771943) (lf 6626779413372970) (lf 62771943) (lf 62771943))) (node (node (lf 27552717451) (lf 19358824464) (lf 27552717451) (lf 27552717451)) (node (lf 32123999911) (lf 25813876776) (lf 32123999911) (lf 32123999911)) (node (lf 10892381711) (lf 6624300948789256) (lf 10892381711) (lf 10892381711)) (lf 17486885526702)) (node (node (lf 7330463521249416) (lf 20432574488) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 48064151) (lf 12530330135598) (lf 48064151) (lf 48064151)) (node (lf 45639) (lf 13078212148236) (lf 45639) (lf 45639)) (lf 8989227831901374)) (node (node (lf 49100427) (lf 30089959452) (lf 49100427) (lf 49100427)) (node (lf 17062196767) (lf 28501911606) (lf 17062196767) (lf 17062196767)) (node (lf 25475661) (lf 6626089265810452) (lf 25475661) (lf 25475661)) (lf 208171))) (node (node (node (lf 4758337233296296964) (lf 200045) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14373640747) (lf 13215362738206) (lf 14373640747) (lf 14373640747)) (node (lf 5912387943877872648) (lf 14522663326732) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31333140680) (lf 6626917657633840) (lf 31333140680) (lf 31333140680))) (node (node (lf 21378702987) (lf 17474107500560) (lf 21378702987) (lf 21378702987)) (node (lf 6589010449) (lf 24441808940) (lf 6589010449) (lf 6589010449)) (node (lf 8389164117101710) (lf 16376746007560) (lf 8389164117101710) (lf 8389164117101710)) (lf 64349909)) (node (node (lf 11422415381) (lf 7190414149841944) (lf 11422415381) (lf 11422415381)) (node (lf 8471737907) (lf 8952247060316206) (lf 8471737907) (lf 8471737907)) (node (lf 114375) (lf 8315212942824460) (lf 114375) (lf 114375)) (lf 222127)) (node (node (lf 25677872783) (lf 30089963548) (lf 25677872783) (lf 25677872783)) (node (lf 25684696735) (lf 14181208202298) (lf 25684696735) (lf 25684696735)) (node (lf 114383) (lf 8319474624155668) (lf 114383) (lf 114383)) (lf 210235)))) (node (node (node (node (lf 99973) (lf 213321) (lf 99973) (lf 99973)) (node (lf 15418974878872) (lf 15418957791260) (lf 15418974878872) (lf 15418974878872)) (node (lf 50690721) (lf 8951424842508352) (lf 50690721) (lf 50690721)) (node (lf 124647) (lf 16378899782704) (lf 124647) (lf 124647))) (node (node (lf 11278859) (lf 219519) (lf 11278859) (lf 11278859)) (node (lf 14645746189) (lf 25811255326) (lf 14645746189) (lf 14645746189)) (node (lf 8247326714725514) (lf 31180509267) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 8386962519522364) (lf 61707947) (lf 61707947))) (node (node (lf 10884489743) (lf 27686640656) (lf 10884489743) (lf 10884489743)) (node (lf 15450532403) (lf 17479744648236) (lf 15450532403) (lf 15450532403)) (node (lf 30253882001) (lf 7331424369671176) (lf 30253882001) (lf 30253882001)) (lf 128747)) (node (node (lf 48050839) (lf 30104666136) (lf 48050839) (lf 48050839)) (node (lf 8809174868251802) (lf 53516340) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 59093705) (lf 8177086793555980) (lf 59093705) (lf 59093705)) (lf 198933))) (node (node (node (lf 70277) (lf 221525) (lf 70277) (lf 70277)) (node (lf 5299825683971458054) (lf 15421642156060) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 27567426181) (lf 15420574711884) (lf 27567426181) (lf 27567426181)) (node (lf 64346853) (lf 6626778876502054) (lf 64346853) (lf 64346853))) (node (node (lf 3896777227) (lf 61475) (lf 3896777227) (lf 3896777227)) (node (lf 8468057615) (lf 11979769011240) (lf 8468057615) (lf 8468057615)) (node (lf 31867642573) (lf 14526162438192) (lf 31867642573) (lf 31867642573)) (lf 12886153764576302)) (node (node (lf 28097979023) (lf 6414433812757528) (lf 28097979023) (lf 28097979023)) (node (lf 21173665817620) (lf 58769452) (lf 21173665817620) (lf 21173665817620)) (node (lf 6128983214411523140) (lf 6202638773266444) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17212680288444)) (node (node (lf 56967833) (lf 41434140) (lf 56967833) (lf 56967833)) (node (lf 8740697631) (lf 25012237366) (lf 8740697631) (lf 8740697631)) (node (lf 113355) (lf 6909075267811342) (lf 113355) (lf 113355)) (lf 215327))) (node (node (node (lf 43855495) (lf 218465) (lf 43855495) (lf 43855495)) (node (lf 61166247) (lf 12528165345310) (lf 61166247) (lf 61166247)) (node (lf 102985) (lf 34150087776) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 8597104265027626) (lf 62770855) (lf 62770855))) (node (node (lf 14038137640068) (lf 7470651104317456) (lf 14038137640068) (lf 14038137640068)) (node (lf 25681546895) (lf 26887622696) (lf 25681546895) (lf 25681546895)) (node (lf 6020685853485732878) (lf 6202225919532040) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 64349875)) (node (node (lf 13380115) (lf 23393754136) (lf 13380115) (lf 13380115)) (node (lf 48058007) (lf 12805208044590) (lf 48058007) (lf 48058007)) (node (lf 60999) (lf 16376747056140) (lf 60999) (lf 60999)) (lf 31769153)) (node (node (lf 9998687764228108) (lf 23367539740) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062190623) (lf 15417621921846) (lf 17062190623) (lf 17062190623)) (node (lf 24418845) (lf 6626364143719444) (lf 24418845) (lf 24418845)) (lf 197939))) (node (node (node (lf 27015844487) (lf 218023) (lf 27015844487) (lf 27015844487)) (node (lf 5372023466279846922) (lf 6767927609027614) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31329723081) (lf 14525347691532) (lf 31329723081) (lf 31329723081)) (node (lf 31332602024) (lf 6909079831214128) (lf 31332602024) (lf 31332602024))) (node (node (lf 23529857679) (lf 12526303603728) (lf 23529857679) (lf 23529857679)) (node (lf 8737020433) (lf 30089963564) (lf 8737020433) (lf 8737020433)) (node (lf 10892384785) (lf 6626362533106696) (lf 10892384785) (lf 10892384785)) (lf 33354359)) (node (node (lf 20440228996) (lf 12802255254552) (lf 20440228996) (lf 20440228996)) (node (lf 5660817894048293930) (lf 15417615608884) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126615) (lf 6908250365648908) (lf 126615) (lf 126615)) (lf 201993)) (node (node (lf 7824008820896918) (lf 13218583964700) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 34275684015) (lf 8951424037201978) (lf 34275684015) (lf 34275684015)) (node (lf 12391577405141072) (lf 16377557605414) (lf 12391577405141072) (lf 12391577405141072)) (lf 220475)))) (node (node (node (node (lf 75403) (lf 212301) (lf 75403) (lf 75403)) (node (lf 22051) (lf 14045636759580) (lf 22051) (lf 22051)) (node (lf 36419) (lf 7473132521691208) (lf 36419) (lf 36419)) (node (lf 124611) (lf 16243071440956) (lf 124611) (lf 124611))) (node (node (lf 19682827) (lf 26212364312) (lf 19682827) (lf 19682827)) (node (lf 6589011471) (lf 7895889108576286) (lf 6589011471) (lf 6589011471)) (node (lf 10891856397) (lf 14525086070822) (lf 10891856397) (lf 10891856397)) (node (lf 25028547102764) (lf 8177093236006972) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 10884489737) (lf 37810192) (lf 10884489737) (lf 10884489737)) (node (lf 5516420680164066322) (lf 15420031537196) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15421268400272) (lf 8177086256685064) (lf 15421268400272) (lf 15421268400272)) (lf 66975419)) (node (node (lf 78361) (lf 34131213336) (lf 78361) (lf 78361)) (node (lf 8740173341) (lf 17482429013044) (lf 8740173341) (lf 8740173341)) (node (lf 47699) (lf 6202639041701902) (lf 47699) (lf 47699)) (lf 214297))) (node (node (node (lf 51714693) (lf 217431) (lf 51714693) (lf 51714693)) (node (lf 15829952975015) (lf 58769436) (lf 15829952975015) (lf 15829952975015)) (node (lf 7473132551373956) (lf 30118821966) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 125669) (lf 6697972254930982) (lf 125669) (lf 125669))) (node (node (lf 3896777221) (lf 7047339124469776) (lf 3896777221) (lf 3896777221)) (node (lf 23802500751) (lf 14591099693096) (lf 23802500751) (lf 23802500751)) (node (lf 8318658068976836) (lf 14525360274492) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288291535)) (node (node (lf 28093784717) (lf 7892177451498520) (lf 28093784717) (lf 28093784717)) (node (lf 8470160935) (lf 66649132) (lf 8470160935) (lf 8470160935)) (node (lf 32940337861) (lf 6906326220285964) (lf 32940337861) (lf 32940337861)) (lf 33349183)) (node (node (lf 7616019) (lf 15415736553500) (lf 7616019) (lf 7616019)) (node (lf 8740691487) (lf 13218598649910) (lf 8740691487) (lf 8740691487)) (node (lf 128723) (lf 11703824700436) (lf 128723) (lf 128723)) (lf 197927))) (node (node (node (lf 9802355207) (lf 200035) (lf 9802355207) (lf 9802355207)) (node (lf 86665) (lf 41441310) (lf 86665) (lf 86665)) (node (lf 10890808841) (lf 15343269451784) (lf 10890808841) (lf 10890808841)) (node (lf 119401) (lf 6909079025907754) (lf 119401) (lf 119401))) (node (node (lf 73231) (lf 19358832656) (lf 73231) (lf 73231)) (node (lf 8386960926004390) (lf 28498241576) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 32132931271) (lf 6202638236395528) (lf 32132931271) (lf 32132931271)) (lf 125557)) (node (node (lf 47001235) (lf 39872536) (lf 47001235) (lf 47001235)) (node (lf 48059033) (lf 26889195566) (lf 48059033) (lf 48059033)) (node (lf 111315) (lf 6626088192068620) (lf 111315) (lf 111315)) (lf 201607)) (node (node (lf 9998691925764108) (lf 15416541862940) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 34276212411) (lf 7050093540704314) (lf 34276212411) (lf 34276212411)) (node (lf 58043085) (lf 6908251439390740) (lf 58043085) (lf 58043085)) (lf 214325))) (node (node (node (lf 27015844485) (lf 213369) (lf 27015844485) (lf 27015844485)) (node (lf 31452649098) (lf 24469072926) (lf 31452649098) (lf 31452649098)) (node (lf 8177095005538440) (lf 15971275296780) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32300651) (lf 8386823469955120) (lf 32300651) (lf 32300651))) (node (node (lf 6132957785691270) (lf 12801181512720) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 10700453750263824) (lf 12806265531436) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 13040392777) (lf 6626774849970184) (lf 13040392777) (lf 13040392777)) (lf 33353271)) (node (node (lf 28494080644) (lf 25809682456) (lf 28494080644) (lf 28494080644)) (node (lf 25685227179) (lf 48788532) (lf 25685227179) (lf 25685227179)) (node (lf 23374409) (lf 8597100238495756) (lf 23374409) (lf 23374409)) (lf 198925)) (node (node (lf 21650813585) (lf 15417615608860) (lf 21650813585) (lf 21650813585)) (node (lf 8950050333482142) (lf 48820282) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 15491736383648) (lf 13079559568426) (lf 15491736383648) (lf 15491736383648)) (lf 215361)))) (node (node (node (node (lf 68101) (lf 215375) (lf 68101) (lf 68101)) (node (lf 116904) (lf 17481623703580) (lf 116904) (lf 116904)) (node (lf 100933) (lf 28506630216) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 16381584137284) (lf 30724709) (lf 30724709))) (node (node (lf 44898955) (lf 51179572) (lf 44898955) (lf 44898955)) (node (lf 14911036967) (lf 30106239006) (lf 14911036967) (lf 14911036967)) (node (lf 5984022775292528652) (lf 14525355555882) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62245581) (lf 8390123615475772) (lf 62245581) (lf 62245581))) (node (node (lf 9575653213214728) (lf 12527360030744) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25012299410) (lf 53516332) (lf 25012299410) (lf 25012299410)) (node (lf 58963) (lf 11014211902476) (lf 58963) (lf 58963)) (lf 65919677)) (node (node (lf 9857674860046344) (lf 21220047900) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740170269) (lf 30096277556) (lf 8740170269) (lf 8740170269)) (node (lf 48667) (lf 16376747580430) (lf 48667) (lf 48667)) (lf 211229))) (node (node (node (lf 3936775) (lf 217435) (lf 3936775) (lf 3936775)) (node (lf 86569) (lf 66649116) (lf 86569) (lf 86569)) (node (lf 101959) (lf 17482429034574) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 8316453383075878) (lf 27577895) (lf 27577895))) (node (node (lf 10346576397) (lf 10877012555792) (lf 10346576397) (lf 10346576397)) (node (lf 25682075279) (lf 7260785042027560) (lf 25682075279) (lf 25682075279)) (node (lf 8318657665534092) (lf 5216926054750216) (lf 8318657665534092) (lf 8318657665534092)) (lf 17486886587598)) (node (node (lf 28097979017) (lf 7470652178059288) (lf 28097979017) (lf 28097979017)) (node (lf 10915271640894486) (lf 23385368622) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 8600134121530516) (lf 11428944694284) (lf 8600134121530516) (lf 8600134121530516)) (lf 17557085609182)) (node (node (lf 41760403) (lf 24979724316) (lf 41760403) (lf 41760403)) (node (lf 8471211551) (lf 14043232376886) (lf 8471211551) (lf 8471211551)) (node (lf 128667) (lf 13078214245396) (lf 128667) (lf 128667)) (lf 208167))) (node (node (node (lf 9808650761) (lf 201065) (lf 9808650761) (lf 9808650761)) (node (lf 61166217) (lf 7893277768440862) (lf 61166217) (lf 61166217)) (node (lf 14112033289) (lf 14525078206472) (lf 14112033289) (lf 14112033289)) (node (lf 12674634408824872) (lf 8386822664648746) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 6316367371) (lf 23391656976) (lf 6316367371) (lf 6316367371)) (node (lf 6589012521) (lf 44101672) (lf 6589012521) (lf 6589012521)) (node (lf 8389164252632262) (lf 11703821554696) (lf 8389164252632262) (lf 8389164252632262)) (lf 16271059509)) (node (node (lf 11415071251) (lf 24467500056) (lf 11415071251) (lf 11415071251)) (node (lf 47796376) (lf 14591914453038) (lf 47796376) (lf 47796376)) (node (lf 111255) (lf 6274519346467852) (lf 111255) (lf 111255)) (lf 208131)) (node (node (lf 10069198377858062) (lf 24441808924) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34276212399) (lf 8950599403475002) (lf 34276212399) (lf 34276212399)) (node (lf 48719) (lf 6697969839011860) (lf 48719) (lf 48719)) (lf 213303))) (node (node (node (lf 27017945737) (lf 219513) (lf 27017945737) (lf 27017945737)) (node (lf 6588487181) (lf 7471889933956126) (lf 6588487181) (lf 6588487181)) (node (lf 104011) (lf 14525079779342) (lf 104011) (lf 104011)) (node (lf 62773995) (lf 8601228238968880) (lf 62773995) (lf 62773995))) (node (node (lf 7259959083474566) (lf 25807585296) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25950510737) (lf 15417615608876) (lf 25950510737) (lf 25950510737)) (node (lf 28105874121) (lf 6626912288924680) (lf 28105874121) (lf 28105874121)) (lf 17487962426550)) (node (node (lf 6565383) (lf 13764327936024) (lf 6565383) (lf 6565383)) (node (lf 25416259227) (lf 25801293876) (lf 25416259227) (lf 25416259227)) (node (lf 31769177) (lf 6909074999375884) (lf 31769177) (lf 31769177)) (lf 203023)) (node (node (lf 30241275537) (lf 14593515615260) (lf 30241275537) (lf 30241275537)) (node (lf 17071665) (lf 26893914176) (lf 17071665) (lf 17071665)) (node (lf 51779) (lf 16378094476330) (lf 51779) (lf 51779)) (lf 222127))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5846267c84f23429a321468635115c5960019a3a1159a023b09a0e3ad865a6788cb666c445712c9a2e30f84966758c7e11f85960018462187861619599b201c84463198c7268c9a2a20a8cb66789e0233a84563018f7244290ad32ddd5601c859600186ca13c813e7888cb53b0c59600186ca786859600186ca1a9874d3adc6ca1b49a1e1a1864218f8d9e0aa9a3a19699b13abd1063db459710a99d612585961c184d9165c432680842e6788dc610e400711899f2001859610f843a319806a68c8d931469991165c0061658707319843d165c006136da3278b843a68a806a165443731b843d001c00610d9a02136806a01e807266c864e1959a0e1c19a39062c18a24d8e4268c4707390863718d9a29136c00612c9a2e12599d631f870610d9a0211f846267c84463038c363198c7231b9a3268a9a3a20a8d961949a0e13699e232d813e13c81961bb820668785ea19b8f9a1158d2b3ad8f7532dc44631c9a2a319863768c8597664897624d963d136c4da33a8f8e3018ec242d400711899f20018d92678400712c9a2e12599d631f870610d9a0211f846267c9e220019a3616584463038c363198c7231b84f268c9a2a68e8516339882a3659a0e30186ee42b9a1e3ab866e3dc8455165c436680846267c806a01c999266c851a144865668c9a0e114ce4268e40077888496675870610d9a0211f8d1613b859a16599a6687808619b84523db8f723a98eae40090ba3aa8fa242b8006111803e01a807a01c999268a99b2046882a0a7800d001c4b268b84966758c7e10d9a0211f8c363198c7231b9a3268a9a3a20a8d9632d8c0618d8dbe34a80062155e2311899f2005813e1119992319851a68c470711887061259e011c1c52211899f21259e22675443710d99b201c844630487067535383140851678999e11c1c2aa1c144db33a84d9432cd023418b813e1cf6e4418f911c1c6ae0b7443710d99e21c18c0e3048c6e68e865a68386f6192802e13c4707111801600687063e0c64a30984f11c1c446371806a664846267c87061bd9a1e683839619687f668e9e4a1a99381371c06a664801611899f2144851a6839a321bd9e3910dc46267c8436364c4fe140999268c84d701a84c3319844510dcf8619a84b268b84c21188496780847e67c84d63048c6631c8436432864668c9a2a248802e33a893613699923e0819e3a982063e485e9135de4a68e8c3e11899f2111801a01a807a191999268a8d921358a5a3e08ea64388e063715e4b31b8d9e111801a1914f87130847e11899f212584b26759e0268b8c7e1158f723ab8f86135999201a84463199a3233a850213644d704784fe1355e473dc89834428f8515ac49215a9e461108c0a3038981791c012005847230684ed790c83201e8c7221c5e3f20c807a31c887578ecd0a13c5e374418f8118ac45618a8f724428fa1260c47200884ed25dc9822d789753bdcef678cd0e64024d373678649118c4a278b9a2a78c843e01c99b201a999200f801a005882a3038c1230d8c5a3198c6e68b9a3268e89362968856400900a3a98eb63db90aa43484626788cea1438d35118c4ee148857215b856a68d99a66758ce631e808610a8c061188d9619a86466805e33128843978bc07a31c844178acd1e05584f1789c6f66834eef31b8d9e192801a111418b047818a3a98f6e3e08456135866a18586ca18f9a01062ceee400818a0b38855788c53a14f99a668d814a787cd1613b50cb30d8c6668c8cea1368d323e091064325e1b18f86420068c121115e1710b80861528459784cf06783d1163d541ff3188e4d07ec1fa00881fd782cd9e3755853782985248589d64875e0b48298322779835614c9f2279985143fd1ca4ac80ba5c450fb0208c7e11650270558b813b2c14a34284f5337ccde5494ec743e90fe3b18eca4098f362338aa20cf5e074379025780d9d667c85266785dff2f28b1e2888be9337d49632c9545336ccde3028cd977ec5d24a75df7171962177ccbca2918b122b85def2f28a0224289c176fcbce76f4d133458d8523ec38200e48ef23e8ab623b4cc33448d0e2e04cbf443904d2feccc22fe8cbd77acb9a2989de70e79de34149ddf43d8f45776cb920e78bde775cf424439091774c73e2005dcf240893d772c4a27035dc71289a85770cb1e2f28a0a76e8b5e2f949172c78a0a2229dba77088f62458c8e36049ff2f3888a24289fe2705dc32f28a0a76fc88a2725dbb2229db72f28a0a2705db338b8e8576bcbca2858ba62f94d8f34584f5362cd8e3068d8976ac342769cf564458f25768cf66428911d767c3761cd86e1766cd1e2e05d971bf815213c5d931109d8f00584ed762c3220df83e9168c5a211e5d873158ccd760cd3a75fcd3e30c5d7b2f1836a7595d770e183dd75cc75675bc61619e5d6b0c082ca0cf41032b58aba04088f1759c76a7574b2b0d880fa1ad4a8b28e8a8a2ca8a65758c9f648b5d5f0c383b9756c13a0508b81755cc0e754c0721115d4f0aa8645) (ReplayFast.packedGroup 6 0x8d602342b9615807ce9e59a601b0ae8331800c3fe28894ae8009631805d622804dfc259b5e673878e1a30c502343d9021298ca3a0b19e9e7788a613d9cf6679988017f2dfca2004f533ff8f51803c0c2802cb9a0b183327a59e9d801c72239560032c280c20be83427699e517ffc3160fb80fe0d85ffb3d19ed60cc5ff71d38e557fcce121e09d9d7fbd0261b05eb32f5888a2839eb1409cbd61f890257fac19200e5fe728e8a617f8c1760e95fdf0be9fdb0b08b9a7f5cdbe7805fd32e69fcf0b19e0108fc0be08f5fcb3d08fe97f1ccfe7c650af7ea8bca7f1966e42b86b567dd5520d18cda58c91aa32c80be0d699f57f1d6227f0ce9659a5fbf32c96317eec7220e85f532e79f5168bcb9a68b5fb70b39a2d7ecc2ce0e85faf19586520e85fab7e8965d7e9cf5e3f086817e8dfa259a4ebb003908a3ae5fa33a796217e7c2fa0ce4a7f2918bb229f5f9b0e389122e05f9702d834157dd1a605d95f5757cbc61e69d5d7e4cbd242b5f8f2f187927575f8b3d08f09416d0a24164f173ff8f153c3ded63c3503744590357e1cdae382434717891a90ccc3462a583311e5c7967d85f832ea9f272f283f67c95f7f2d48b360e85f7b28e8af20b38dbe2e68a6529dca4629d5f7705d89de08d50b729190b57dcccb22c180be22089e62335f6f2ed8e4d7dac3660e85f6707784257c2caf67c25f631128681777de960ce4f2f0cd8b9e05d8f2e777839d7d7cdae3955f5b2f5832a0e183e97d5c3761cd82c20e85f5305d839d7d3c90a2e05f4b3cf83a57d1c2ce2e68dbe68b5f4337e9e79795cbd67955f3f2f29f257cec9b207e40e732f90ed036c0e603680397cdcbd23858dfa1ed8e817ccc37a7cbc67a1b88fbf3ef8fd34438fd17caca3a2108a5d3eed1163ee5f272c88bed7c8cd6a7c65f1f220906344590622aa5f1b37c8df630c5f173958e5a33f9f133178d4129fcb1a29f4ffb3ff8ff9446d11a410d0de4105f0f02e83417c2c2c60ce5f072f29a0175bcde275b5f031eb874a2095d9f1859d9d7bfcbd61f59d757b4c74a7b45efb02e83357bdcc5a10f5eeb2f59ee97bcc37e00e5eef2be89fa2f75eeb1ea9d753b3ca463b34f6b3ff8f697b9cba62878be97b8cb7e3954fc343d8fc17b7c33a7b6d0967b5d0f63cb5ed33888e557b3c6524458fba19e5ecb2f487c20f78b7e3a05e770c0877e7b24f5779d8f557b2cb022ee837a7a483b97b1ce2a3898c317b0c8066de5ebf00b81a57aeca4e3898da97adcbd238b87d63a35eb307889c17abca4629f4a772168a757aaca0624289717a9ca4629d509f428909d7a8c2fa2bd83390aac2aa18f5e9f0dd872e0e85e9b0e89e973d08f29675c36a0be99d60ee5e937698339045c2fa794411304480120455e8f3859e8b2ea8e557a1cd6a35c8c317a0c0ba2325e7f0b19a2f28e9a2d79ecbd23858e81740c6167405e77445908d79ccbd61ec832a0f75e6f0e081ce0f65e032bd8a3a7804fcb3ff8fc979ad09e799d0a23fd5e6328e8af60be82ca0ce8f263ca91164438f5641383ba2ce8a65797cd0a13b51134459111796c20a0e75e571f1832a75d50af1f290ad794cbc61d7837a0ee5e4f1858661234c8d2789d04e788d10e407505343d9051780ca660ce9a3b413910e3ca5a372f487ae3a05a33413910e3d65a2f299905243d8f460e85a2b3238e7d687d0a23d94f434438f41680cbaa2fb59f33d591163f959e30da9d7a675c3a266ccf564458f3d669c31675d599322088c94e0cb022f750d30e083dd42dcbae2168a793dbc91a76e4ca70328f6e4418ed5328cca63288ae142bce2e409cdfa3a040a332980a1403dd9640984ed3e8c0660694f374288f353e7cc523344f7739b8d55092c24a0654f3b0548b8106acd0a13a41a3068801606a4f1f3858e553bccc8a3554ecf2e88a7d3adc14a3ad4ec3422900d3adc56e13b4eab30486453a9cc123098d413a8c32e114494f2538b81181c80e1814e632248039394c82a296885134bcce634b40a30288475364c38e0e2803918ad10a3bc44633a8800d062ceaa0034007062800657844531fc86b9062c18a11f800611899f21148c0e3168c6631b9a2e68c9a3a146850214599926789a0e04f84ee13c85221b293821bb9a02687843236584966758c7e19b8629114c46267c845268385123644453114803e111445311899f21149a321468d91371d0e643444531148d93664887b01a8445215cf8617b463320c896a21e445375499b2114846267c84fe6788d0a111846267c84fe6788006005807a37184f268a9a021b2882a3138a5a10c8d960a786323e78ea63c790020b4817e2154cb74418f9d196cece3ce46373198441187ce522d88e61165c83221e44db01a8439115c09a11c4007001818b11899f210f843a319806a68c8d92136400711f859600186ca11899f212584b26759a2e31f845631b8446006803e01a807a01c8d366649a2a66c9a0220a8c421939a0e18799e278084fe062461f16580061b28c6e111806a664807a)) (q (ReplayFast.packedGroup 6 0x2b783e985fc79285ec1b20f0617705284ed85cc7860ef616f0be82ca0ce9e023c98b3a7839d5d7f1ce5a3179e7a7f18e8585acc5e37561673a495e9858cc5e33f8c31857dda2832615b38b8711839c1b6839899d855cb4e250615306d8231853c1b60ed60cb0dea0c9852c0b67b6614735b8d6630c61437ab9ea639382da84fcc6221c5f5f1c89f5d84ec8420b390b184dc2ce413612f39f8e82351875284b89a184cc36a757605f0da83b9251ca5e817894584bd0463da83bd84acf3e783903683ce0f20ed5d771d49d75849c136065612338b8e8d847c88a26f611b0da83a1845c59a34461132409015843caba2b7836121bc06e21b610b31a8875841c88275a497b21d8c6225e45a302685a1437c8824375f6b1c89f69840cf561a360ff383a0fb3498e4d165cc72165509b410909983dd0921a360f32a8899983bc9da75a60eb1df837a80c60e72d383b5838cbaa82d60df3d0839d836c0ba0cc60d73888e59834cad6273486305d8861833c7e20f748d32108b962349fe57b7dede1a360cb1e3a015831c2fa06d8336830ded681f60bf04d819d82ecade0f75a3b68e8a6582dcb1e2fb607b2c28dae2a1883e81e88c982ccb7625f60af250a0ab40c8f49437c1b643760a71f5a0a338b8e81827ce8239f875235183c2267a09b4108f61825de662e0609325b806e21d608f80183a1218cb9e3d0902e0e78b4e24f40f703d886223a608b2aa9e0623360870e183e9042c05a042608300b82dd81fcf5e40f90dd81ecaa20d0607733089ba2474913244897181cc3020d0606f2208999018c06221b606b43c810938fce3e2e0606778383b5818d9b20ed605f40c9055413cb96210904e7f9511f419911d816cb127c160570c88039814c8aa7f9604f31a8871812c90a26f60472ea8bf1810cb4e266603f3308d8580ecd2618760233858e85675cb9e0b199d57edceba41b5eef37e8e8179fcb1e2f95a3b68e8335798cba22c48be577dcd1613c5deb01e8c721115ddb3858e7d75ac9022654bdf2e48bdd675c842445dfe6417865a7c2510f2528b81442cba62f951070c09f0943ecb9a2f7909643dded67c250f3016806229e50e722288e924ec93a265903640a50df2efa021436ccfe35050d72e69fb5433cbc667550c72e69e7d3b1cb0a3b150b328e9de942acbba776479737b8795428cbc67984f7731e8f75422caf675a43471758345421cbba7bb4d2f30e8d2d420c5d277d4fff12290f90efcbc60ef462f10c862d116c42a11644df10b84dd213c82a213485320a885129aca3a29a499b2ef8999299ca3a2994a5f28e8a5d0f1cbc60f143b72f183b50f0cbc60f04e732f08e71268cbbe26849972ef8995267cbbe2674fdf3ff8fdd3edcffe3ed506742890653d3d0a23d34eb34398eb13b7d0e63b7418b4428189401d10a4014f234428f2141fd10a43341334378131023d0de023503343790313c4d0de3c44ed343d8ed141ed0f643c4faf43d8fad3c6d10e3c6502f443902d3ead10e3ea501744590150a8d1160a84fcf4458fcd3f8cfe243650773f890c5404cfe2404488742288853c0d08a3c04ee34228ee1301d1063014463441846141cd1064354c0742a8c0541bd0b23014b574218b5541ad07e2d550674208b55405d0762d54f1b41e8b552aad06e2aa4eeb41c8aa93b4d06a2aa4ebf4198aa9221d01622142a33c682a104cceea04c408f3b4808d003cebe0034eb33ac800d80dcc7e117c42a11760330c383bb2f183b92f7cb021a3cbba2f742af36782ae1a3864529dcb162eb8a75759cbc67595a2b2f49a297b9cbca7b95fff2c99ffd434cbd64345a032f49a0180bcc6e7825db32f49db121ac83221a487720c887536aca4e36a42b729482b52fccbca2fc4bef2f28bed2facbca2fa4be72f28be52a1ca462a14a7b2918a792a0ca462a0491f20e891d21bc83221b487320c8871270cbce2704bf72f28bf5226c83622649c72f389c526fcbce26f49cb2f389c9273cbce2734e8f2f48e8d39fcbd239f4e872f48e850f9cbd60f943db2f583d975dcbd675d43df2f583dd0f8cbd60f84e832f48e813a2cbd23a25f5b1f19f597aecdf27ae5daf2c79dad762cbd676243eb2f583e980acb8a78060270de875280560230ed8b4e2665edb0c093832c08bba0d09eda4e0600f242897968acdf668a5fd7385902579bc2ca7f55e272f3888a2b8500b2f59e6d371c3027804d3334c8dc64025e232209dce2329e2240b4cd73168cd5413de2623141d74138aa64438f2a0cf40e70398e09073c1ce07580397fbc3167bf59f77a68331669cbca0fd99a542bdfa267d962242b95525859fee5978b1e2c4a00d805cbc60be83b9800cb9a0b19e9d7fbd55242b962280599f67e896163858bd2597928a2ea9a022f9a0027fb8415803d28a595a00e58c601f0b1965567dd62267d8b22807965d67dd622808872e805a01e2f4955259a965e2ea9a020fd840a2f994ae0d1861246a89d21d799f62009dae2828ff258f964a437817606d8f12) (ReplayFast.packedGroup 6 0x82d8af628e83125ee8a6a67597c529ae0b65ee8dee0c08bf22808a6a5f34db737b8bc20c08af628e9ed64148ed281490890c4cdee0c4466337b830287b83065428313185a08d0c1c2c62bd836a7a441234c592524b0812288b92524ac93160b38b9a44b8baa7c19e5a2af8ae64cc9eea29992767f19049048d2b24b092de18587360dd82ce2e68a3a449912a1988dae36d8dc22ea9f0682d8aba2b992fe53893322f08dee7fc8e121e08fde3f58fda41991224178fc23d38e727f9867619e83aa3228cf221183060c481227ed46634b786161cd82ce2e686623ec905a2998ae67c144bb1ac86a612e8fbe88891e24c482ce36f9f7a4178fb64b6873619886164af51e31ac8fbe4789f062af9eea49c51e33ef86b24c4a22212e9f7a4129e0e1ac8fbe1a991e24afa1324cb62372848bf188ccaf22c192f588bcdae88acbaa7b462277ba8abe7c162233efa21f1ac924d478ce2e1eb8e822ae9f053efcfbe4789461538ce1688751e31a984ba3ef8dbe0b291e251f97be53861370c082fa4d054e32c393f24d78de20c08bc60cf943682d8b8678051e32ea8dde2f08b0e82d93f250d83020cf4fbf53891e212e86a65ef978e62483027c18abe7ba8fbe5f5608b1ee9ecb07783e55efdb822fb8aba2af9ec9538d1e254c836a2c384ba0b09f9e3c99e0e805875247886a67c18aba79e978e84c9891478c4ba0b08b0e1a99f7a417865a4789f9e44194ed478c4ba1a997be2279f7a417865a36f82c22c38baa2fc8bee2ae8abe7b29eea47894e20c0a2120cf8bc22ef92322849879538df7a4178f52196904a2e68dbe28e94e247697a65d78a1e2848bc20dd8e125dea1125e051e3274889e7de905e3d4865a36f8b0e2a78de23778e0253891e284d8a1e5de57bf12e82c21a98baa7de905e3ed904a3f38dbe82d8bee2ae8abe7b29eea5dca08a5efa0bb1858736198608b7fc97b56e0cb662d887c282e97531f08e81538cb9a0b095f60cc9f5602e97527ba94e13efe1b23ef9ff15cbcbbe7c7571740888c738188c52fdcb1e2888bf512ec4ba4f455fb2ef888282244bb2ea973288086b21a9a2225b892ae2e69f062ae8baa82d8bf20c082c657e97164419e023ca96ee3818f420dd9b820e784ba12f9b7208899a95c5c2c62e68af228e97165d2972e3818a655cbc302378a22a41257170c08de22748af228ea2267f9904a4159e0688a971647388c628488825cb622b2f090625c391c62208a125c962275c391c62108a1e5c740e72bc80e629955fb0b18b9a3859e7a20195fa39562237b48dae5b892ae7f3cb9a0c09fcd887ce56886c80679e62172878bf1884cb0e02ea071883c63e6dd61ff0c3a1fd3f1da1e3f1620b070a1a1881d4d64aca1e643f9daa83a61a386883c5251cb962108945880c6b20b961ff1df9d6d7a4c30e7a4a03187ee1b619861f75f486165e261f32af8bed87bc7821e6950987acc1e37561e301c976731b84455b7d67a5bb84c657852e35e28dbe5b7527b2bfa1e143bd7d2229ce925f7433f28e88a6412905e32f906219690ee0cf88b2382526f49e8e9249b52c74b58e924b850eb4ae8e924b14fcb5d68e925d94a8b0be9e928054a6b2f088823ba8fca19e88ab18597ed229ca3a2a28a6a22a833e3c9865a418910222948ab22a88be41890ea38261e70c3830249d61e32bc8b0e4c361df2e58a65876cb8a2995e4f1cc9e4d875cc6e37561d3871974586acc5686a61cf4cb97a63719891872c30280a61c75ce8e925d261c30c0833986fc8427f961bb0be94f186dd05a3ec61b31e09d6d3cdcfc63cd8339864c302831c6161e08dee823dff23ef8679260c9823e5603b4ac91065b95f1768f999a0889b350bbc2ee5954f1f0b083390bbd28a58882ee4e48af60b184021048b9a46a94ae0da82fa57d8dae2ea9ed25858f1e8328f5a3d78f427b5839e0cd817602e963e76b96313c7d66e7cd8f1d0bbdf164a242e70bb801a0b95fc7783a1317c5df16864965d7c5d39258882c62e6966e7cd96020c0966a7808dbe5785e5b385874a1eb9fc67b45a3b38588122079f1679e8e563968d3a3179f1957dc2fa0da8af60b18b9a68e8a66412905e7838f5279683b557cd0163cf51a736ba0393c7c2c62e684023c7949e0c094b27808dbe5264f1f2bd82c62ea8b9a104836a0be91a63c7960a57d8e1657c80ba68e8dae395872267d4f1f0be836a0b18b9a4419e023c98f2a36b9e0e3d09ed283a83a258787223c751a70b18b9a46991b27808f2a385a08d57ecdae78055f70be836a2c78be657d8a0a0e7a0c657e608f36b8f4282360c706da06168cc3ba68c8a6557dd5f62e99dae2f995f22748a0202e95fa220a0c5404c176057884e003d01200361af01a8195469d10646961ab314861d869cd1616384ed868e09a268619f2d78be5782cc5e782619b7b58335865c13e13b61933a49669863cfba3c9483b20e8b8185ec1c20ed48a72298e091e7c79e85e618b2e2868d861cdae7b45f1738588122079f163a16183))) (q (q (ReplayFast.packedGroup 6 0x5f986163f28dae19783764568fa63ec8fce3d39ff20ea98a205f9e7a3859b823a1985e37d8df23938cfe75f4fcb299a1b67934ecb4048806206881e22986b20c48a6a88086a62c087226dc91e21d28eca4778fca47b4ecb3b282f20c0912282290d258197625a384e61319b6d3b2db722c08b92475833a542961a3ca9ed63d090960eb8bde05684fe14689d20a49b6e6e181de3b250130c4954622981220c486b229a901246983fa62683022c08f1e7b590962f791d65fb9d6262398624498bb686151a788083121ac8a6a43adb7a1d19669404c6a688081220c486b229a88a65e797922ba90121d19605404db7a20883fa6e991e247748a70c488a53edcaea2e689f605d868e42a90922d3902e32f89424698a65229c6b24ca44bf05b90110c4c6b2048927a1a9831212f88a61f087ae3ed952e53f94e63f2c3024754fb72e69f7a417865a3d49f5644194d9229c6a61ac81220c484be204880649ea2023f287aa2298b9a7de8fb6417865a3d49f564419759229c8a65e292265f448a70b09b7a1cd88a53f2c1223f2953a3a4952d3f2c6a61ac81220c484be2049f7a417865a3ed910653a4fb77de905e19691063f244bf49784be1ea926d12fc4be36f9f7a0b390ea41792c63eda0b9497c7c21eb926a497926249dcdbe7de82ce1cd861687e523f32e80ca422cee243043130c487221a986b28808122207881a42291cf0b38dbe7de90ef4178fb61994fcb7de905e3d482ce2e68dbe4499f563a482f23f29eea53d508b473908a12f927a489874a43b52270c091d68319889475c2c22e4912d473c72249e9e7a1d28df219093120b091ce87d9b75473c2c23858e8679e8ade6df9b726dd91e247394e64759756434a08a1b58d8e6db51cf18597d544bddde7d5431344b83121ac93110c4c12244b98821a986b2048831244b82c249e8b924738fde2ed922548ec9b228b52275e398560c089f67b751cf44b91ce48883fa54c51e32e491e20cc822e088868e77583ad478cb923ca9ed63d090960eb822a2f751cf44b831288086b247382c26de916f1d1965544bc31288086a645b912e88086b236f82ce1fc9e7a37ca1d6478516f0c486b2048a20236f8b9a0b391ce7de8cbe42487f23f79e7a2ae8ad63768df2039916e478d05a6f2516f32b8bb649e8dd631a931e86292724c089d227b83fa27d88e645b51cf49c9b823f7512f7de905e19691060b39b7a1d196010c4c6b204886a60c4908a36f82ce2e6979a3a4a1cd422d78a3a497950c4c6b20488311419ce924cb431349e83120c08f1e3ca8cbe7de98923a4988112fd30e3a493190c4d32e3a4931d048e2021ac86a604888222078812100831212f908a41994ee49c8b0e0c08f1e3ca8cbe7de9531419d0660c4912e4af91c32c382fa0b0833a3ca8cbe7de978d44bc31244b836a1fc91c284c8f5a32f9f7a4c451c34c68af236f82ce4169a2d44bc30e0da84121fc8b0e3c782c27a48f2a1e68f4232f9f7a48982ee1d181720e6508b12f86a61aca202048882220788120c48402422912e48e93564d093662c3a13636f82ca3788bc2780833e2e5934a76b934d44bcbc644b93ea48f93fa2bc8dbe0b2a1363779e020cf8b964f89dae4f9512f44a91c244b924d470cdae36fa22a4ff512f2c3830e3788bc651882ca85b9e020cf8b9650f9dae514512b87f8fc683a44bf4f486b212f92ad198cb763a144bf1a98122100866212f9731422c122204881e419cbaa3f746630c082fa53244bf0b18b9a1a986b28808122208881e20483122c384020ce9e023c98f2a7838f4253486a61aca202048882220788120c484120da83b60e784be470a1322ea8fde47344bf082820e66b8e0612f9bb50c4c41210083124ac97364f5a03a53591ca4488b9a0b18f263ca836a7838f420ed839e06d821205d820e5ca97222809bb10c4c4021fc8a6a2ea8fde0c494664fd9252520936284d8af637b879a0cea16e6ef9ece3c9431342291224198e220c48b9a7c28f2a3d09f565d886625fd43135e4989654d97da1e68311419d1223958dae4499792625906654d51272e69e01448c30286e508b4b092764cc90671e69bbe416c7460bb4fdf79e8e1637c8e5685a8e5929aca6a51982ca4944a6b0b082ce4c544bb0c9a055048c4ba51e86a61ac84ba0488a6a3f7905a8388af60b18b9a299905e1968dc65dda0da477505b1a986b212e81223f78af60b18a6a2e68a66417865a7e7904a28e8bf641695465ef97a20c08bbe629984637b9f1d416e04628498753f7c4ba6234fd7284a04529ac4ba29a988d3efc1de0f84a6b1a986b288084ba29a812136dcba68854a6b0b18b9a36b8baa7c1a0b67b48aba2af94e229a97aa5dd97625b983761cd99f63ef80ba1e2878e477968e82294f129acdae5d18baa7c18aba5388abe7b482c629a97f61cd861636d8fbf7b09b7d36dd7f61d4877e55383de0dfa20d29adf062af8baa7b4a0b60b18b9a1988a6a1d487820f797ba0d98b7e36d8e563d19fb929ac302) (ReplayFast.packedGroup 6 0x2286b205a8036007883244f8e9245087c279e8bb22ae82de29e416b05a97450c1c99e2cc868d05ad0de5ce8e9205a87c25d2416b43786a602296e28748bb279e8e162ae8e8605a8cfe7c68dd23189ea505ace163a18bb205a9e5a79e83063969f1a2078d6a34596de59e877a6fb48b31319bed0c1cdd20c148af1f081cd19fc06e82f467b02e90b5188c13e06644d34308cb911ec0722a142d301c807a29e41bf11e8df63278e8d04cc132437a1d104cc8ae22c808a2ec90fe5d190de5ce847e04c816b44e9e5a5bb41332e3830e3788afe2959e761df837a83a82ba3d78f62783907a7b58fc2423834219f868219e868e011808218889f627b80ca3b58eda3b98eae3c890760b48fa636b8e0a31f8ffe32e8bfe11881be134816a241813122cc6b24ab48af1ac92ae437973a0228bb243f830e5d18de244e971e79696ee79d877e83a82ba3d79e0e42388ae3f7970d22bcafe7b5834241e8bb244e9e5a3858bba22b8e5a3958d3e34e8dae3739a3a7c68c323828e7e35c88b25b784ea6448ed122bded60d08bba207880664693d23b488ae2f750ff1a996e119fc42a10c867d437c08a1ac86a62e88b1244c8812100841279889d247892b25b993d65359122472836a4379dae28292265c8972a20f81b629e83b60ae9249437d1ca53592b25c490fe2c283428818f265bc9e0e40da17e75790de59f974e4979729489c36a2749dae28297225ca81762e7890224f81b68199029478d13210094d247886a61ac808a44c84122e88b1248982ba29e883e5b89e6220492624718f5e7b58f5a40b830e49a970e2c19f0e4ab4b433d890423d78bc62d0526b2749dae282971e4f4972605d8b9e77352637579261489d132104840220486b21a992252d0c1b62208ed22d08999489d6e248994d24ab830e2c3833a3c99e0e478926383a830e7e383b649881b647152635bb974a59e9726497cd7a76c522753492264ab524b3d681762e7a0dd489c79a2c39e92478c36a4f451a72c3833944ce05a0224da77a991327ab4da31908da63688e8145bc7120e1841944cc0760b751272d88b661c551176a384d670c50eb3e485ed434cbb27ab50b705d89f208c505b28c8fde28b50132de83e93f7cb1642d4fcb14e9bdd3eccc1a3334fa72ec94e22ae9ead23ec06601b8a79073ca6a073832729a83e60f8832623e4efb7c68e893b2dec6371ce827c88e850c4ce2e68d408b0c486b202292ad36ec3fa1ea88252e1c83e44541230e183e1022c08a04883125ce498f1f0a1c5228cabe2b688f1022c3125d1808a0c49731197d0962f7408b0c486a602296e10c1ce163b2861d022c3121978dba2e193d20c08de22e28a3a2c08bba0b191060da83063c98f2a7b5879278390623d08cbe42583b60e79fe6862898e022811a0138212228892e072884e4018ef92e1cdc62e183125344b870c48b8a1f08b860b191063ca8f423e9881e0fe8fde2ed91c63ed971d3e9ce165d48ade1f09b820f79f6a3f74ecb393881e6e041db22581da2704dc70c48122874465f19782c62e1c3124f4465f0c486a687296e10c4c65e2e18eca36f8b8a3e982ca37186a60c493f13e9c3128874f373098dd53b2c3125184b870c4947929ac37e0c883dd229cbb67b4465f0c4812251c831204886b24928312048a2021ac86a61978a6a5178dbe0b28e221d293ee4d683021ea838678087122e188a67b44a6b51782ca49e8a6a3b2833a3c98fba4fb947686c94013b2c3024fb4a6b36f82ca29a87521f094ea54083023cd9d6d29ac2ca79e93ee5008df20c086161909e026dd8b862078fdd197c1220c486a619793ee44a9401197c1221a986b20c4865e51748a77828e59197d3ee0b282fa36f9e0249e8b8685b947644c9e590c4c1221ac86a60c4836a197927a2298fb23e98a6a0c38eca0b0833a7a48f2a1e68cbe7de98893b2c30e4c9930e2e682ce3b24fb329a830e44a92d67f697d13e9c7ae229865e0c481221ac86a61d28fde2e1927a0da8a6a3e9930e36f90d61d192853e9c30e0da82c20ce8f2a3d08cbe0e89f7a1d1965129ad2ba5e292e20be82c244948a71ac865e229831229a812249e836a4c490d61d1928929acdbe4c448a70c48b921ac8122197927a0da82fa0b0833a3ca8f4232f83a27de916d197c3120da86b21a98a6a1978b9222992c25e482fa2c091d60cea02a5d88f2a7b58dae7b48f4232f90962ed839e7f98bde24b977d229c6b20c483b2879865e2e48a6a0daa2022298fa62c0833a3ca90ea3d09fb93e9c8a61ac83120eca1e61978b9229a836a4c58aea3b293323858fb23d68fa63d08cbe4c183a22998bb67d74fb31aca0ea7e392de4a885f67c048a71ac88a64ca4fa72ba8b923d69e0e3d08cbe423839e7f9892e1a34ecb0da8dee1e6a1323d68f5e3d08cbe3f08a667eb8679229c3120ec86b2879865e2e48a6a0da87f22c0833a3ca8f4241683a1197c122626431304886b21a9831229a88a6404872220788063b295425e798862e68af61d29662)) (q (ReplayFast.packedGroup 6 0x72440d31c1843e31b8e4d000c0d200080d5038c31a0388361604c7ce04857db0f883e62d9a1f15f4ce163a08dc62ae81fd5f1cdfa37c86455efc32a1f683e52faca122fa8ab62af89c22de83d95eacb9686f529b12192995e5cb9e7f84f1f0c08f1d234caee234504f2bb904d03dcb1603d4a432c3a071221cb9284642a329082a120bc82e22157933238f9d41ecba641e43f30c583f1475c13e475483301788315e2cb0e88c577f0fea0895ddc32a8334b532c48b513c8cb223c8575b10097bd265c9e22208995053cb82053a07524ec90224e57570e18bd63888bb62e057370e183d95c8c9024a1516b3a491695c4cb122e89ea55bac4a611056e72df8e591c2c70a2e043ab3d483a954bcb9a54b562737e96255b7c0fe2c988e91b5cb8a1b592b95a9c37643156270c78ae156dc7360dd83a154ec7c200a55372f79dd67d5552f0b3836a68c54f71cf82ce2e699e153cdfca800491b1e98825074c1d224689c12d4cba229e46df1f4a0a11b6c6de2d486d9431caf643154eb3238d0e30c54e72c89a014a8c14a34592a1067c022067463301b8c6218c4cab60798123a49819007c01e32a54e33a49821536ce9255154d7004801608054cb5b596c6519ce925b44cab32a8c313e1c0863e14fff10a8ffd30ac4f230a8039517c06a18d543f04f84e5500cc5a01a84414ffce9a56d53fb0dea0154fdc0fa10744b731684b601784414fbcc1a35053e34e68e964e545eb13f85e94e9c936589536350794263a494294d6cd960a7862d4ced47e51b8e9251e53275a981b646d531b02584714c5c07e03240c7082807e031530f7688e714c1cafa5fe52df02092dd4bfc0821174c7b31e8cb94b8c08615992df32284594b5cbce2f48d894b1c14a36352c30da8b920e752bb2baa18919dccba41d8f7d115cc9e115467319d8aa619c4ef7013884e3bd81813adcd0a3ad45eb04785e9260c8da79045eb33d853217a8982137529b02192994a8c59a13b529b31f8f8714e85ea3e184593efc7ba3ef52972c8840a7b9528722089e22664fbf0fe8fbd49ec1ea7d6526f2eda09549ac9de85452632999de27d449472bb89453d5ca8e2a8868e3d583b9496c32a1ec83fa0f9522734291e33198d41475c06a069402b00a8c170078c1611148e72b58aba2394c6b3188c6a18748e723c88e609e8a2d450cd16865513f2ed8d3e396513b5549fbe59a402b44e8c6600a8c6e187513b00a9e7a37c8e163a19f1a33f8e5a1878bb237550ff25881a1241cc662418441437c05e18d43f30fc83dd435c736435507b2808be53c8c40e7c14e8f86a8cd135ac08a1af48fb04c86bd22cd5e618596191deccfe3198fa500ac81e00a41ff2ec8dd207f9ea51b5ddd60e941bf3d0a0f500adf3679e802a06f429778a8d167658b8100ac29623e9e7a1d28e163a19f3600a86d61ac808a4538d6a33f8d167029bee1409c311b5c5f6253975e22c968900adf3679e829604c802a1d28e163a186b2022914e5d793f24af8d6a1b582c23038d167549b6d0a5c77a04c8295369d67613196e9253cd1613a477b1de802a1859e7a1d28aba7c197e11dec02a1d2877a2534d6b2ec8e167c68dd23698e4d253c616501477b79e9f3606f877a2bf802a185874a1c89e7a2b786b22e492da0c082c23c78f2a3d083a284683660f7950523ec8fa1d2961523edf3600a960218595e122ac3a67e282351dedf361d2877a00a483312984391ded7a222a974500ade7a1d28ac63858e862f4802a78a8d1613c9d960058b822ec808a10e452b0c083af2c091d50a5de7a7cd81bf06f86bd05ac02e0ba402b00a9e7a05a81bf2b78aba10e805e01c836105ac02a7cd86bd00acf2279e8aba7cd874a3688e163a1881a1ac808a2ec8e4e374802a7289c8a1259c4e14d816a20c88fa111402b7cd8e163a1874a3689e7a3c88ade206808a2ec8e4e37486b20a5852214a83ae06f83e600980222b18bd200a8392330452b1de852a1519c591dedcd21499c690a5df363858e861d28da279e8aba7c18f22206808a2ec8e4e37481321ac87222b18bd241e816a20c9d5a253802a30a8d6633088fa0a59cd21409d0d0a5c36606981ce0e480260a9820229e895a0a580a61de94be5a1877e5a5477b35a93a21de929535acd6a1de933a1df93a535ad25a1df92991decb920b099f500acaba2418e8e7c6802a1de494f2f48ac67568ade2aea08a35a89063a381a60b783922538a7905acdd22ec8aba5728d6a2418e8e7c682de05a507b7cd8e161d28da279e8aba3c8881a0228bb23938dd22b18bd242d883241e95c942ddd5a23e819541ede7a3858e8635a8fa72418445369caba3694f233928e423858e8633f9e7a2ae87061ac808a369cda67a98c623a34ee72bc9f453a3c0367c64bff36f80e5241c01e7c648332419abe6b5850220c9af5241c90613f850e20c9cd5241dc8a1469ca620ccc660b48445168cb9e05f83a90ebcc9e168439b0e68b3a0eb477b0b7803a05ac83229e413304c94d2437973a) (ReplayFast.packedGroup 6 0x84ac3fe2fd43c3070830e0f05e7f2889e7d815c40a7cf5f0f2c29f0d7a0c1b62a39e8168ec40e7cf4f5740d9e0e0daa195398cb9e3b397120ae883e81583992b6ca122b64913070876e0ef8f5668e42d703f8b262eb885a3f78a1a84a88ea0b58e620638911053ce160538e7d18fc68618f488f22388f189ec02600b81f589dd8266268e9a62954e389d94e260a62773a58e9e62740e300480260ba80e10eac3aa4174b8b2e28b8e2e4944189cc30e83160630daa0624b0626f05284f506fcafe2e481be221626b56f95b356c8e9257062670ff9dfd898c7d60e1a0a276c8ade4a883e9871cc5a110498f263802a871616785995dd897cfd21b65b8305284e538fca5229182e9367ce4a38f42db2c682da6e046433678641896c07e010820a0324f733108ffe21390063dc625708899c5894df7a0b3905e3d48399860c14e860624f0e18e2e7ad92a21c5624b2c582d1891cd1a13c6243008847188fc936061c11a061623b021853a1164097025849a043623334684e988bc2c243361b740d9e0e83c5f632ec8e1639342a70a982dd2facde27d848fb23e86b92b6c1e22fa83fe2d78b662708ada0f6612327aa1220c1908e86d622b38b8e7d167c692167418b03382ca214416320a8f723de90060628ee221381620324f8300680161bd8f81888c04230e8936887c8be213459f167849611a50d70dd90d5885cd1e13b6177342a175883c2c62a2620b0b190cd876c37a1d783bd86dc3c20ef8a9686d4a8f40d9e0e83943073d883064108a8e2684d6b35a86b92fac3fe2fa61432baa1d95eacaee5ea40e32c980e1765cd1e765433f2c2833d498cb9a49850b729190b584ecbb28504b432798b41675caf667560d32bba139788c9d67884e8b8348e89881c9ea61d5d837608e5982ac1b682a899d880e2021c4609f3a0875206d89ea2ce8a962a3a09e2d3a1a1848c9ea810606b001889681a5b571f4a121467d19e02e9599219d7662198445693da4e0889b55880ca52293864587fd782070968981de076372595f6578b81810d03678381b60f083be2a8a04187ec5d24765eef06c9eed87dc06a18861f32af86a120eca4a20e463b18e871187bc97e25d890a28c61df2938dd5873c5de58061cb27a97817d3cbce7d361bf40190bd839c1b68398aa226861730dea17186ec7d2371509b36f9fb92cece7e3a08d461d483060ef8b3a2d3868e426899d86dcb3a1a361b337e87b63a26197240a0f306da0f10c1cf627839042423830585cc1b285c618b220837a88261871d185a1768dda20f1617f1ce962185bc2c629955977ab8a862c59e41562d58a3a4959585ac0720ba50a336f90a121dcc7221d604f3f88f7d29eca7a8139ead4b3c07210e4c6b31a92cd83ecdae83e61530c3876a0f0612b2c982d1846c7d2841da022ae9e7983dc36a0b08a89837c4824b760cf7839e5182fd3da0b2946982ec1da36460af3d485a1232c88227588c950ac7d276c53df50a9f924f75f630c387927d85fa70c387927e3844a7e960ab4118f6a0ed609b7a59f9d825c2fa76a83b5823c17621090b125ec97a25c608b2cc83a521bc95a21b607730190e17a4de920ef5b7f37e91a31f78e81219c8662a143470d19b7e468607305c83a54e8c76e1da93a1297c842297a067275a105815c90282a893d814d83232c95a575fca1e75f603b06d890284a83a580acf524115fe332c95ad7f1caf236f9fc57f6c17682b97957f1c36a0b3873e68b527f1da975d297d27e2975fbb2108a5d7ebc9027b75f8b28297fd297caf22e58a5d7d7c1b62409f5d68acdfa1f2a121333da2a3335f6b2c79e4d7d7c3c28269edd7c8cd1e2475f1f2779dcd7bbc5d208d5ee774889366c05edf27789997b3cac639f5ec73028d853b3cb123b35ec32c7888a28288e9398c83639844e338887161388d4108ecf0608e5e833c1823527cc9f27a04edb18a8ed97a4de1208d5e6f2f19e6d79dcdfa39f5e6f24081b62779b760ed8a9a3c68f59793ca0a2f94c533148ccd782cffe0208ca5780d6c6170965d172d6c617295b176fcdd27ab5c3b3ae8f79644ca0e76f527f410905541ad04241a4c2f1db875e5a54c233088c2e37f991145cd27e02f9171165c07a16552d32109c3931ac8424b4486b31a88693a3da2a3a34f0f3c38239777c0721105dd701c84c1328c46a11b809e3285d9705584f575fca12247410706d8999024c0920415d631ed9eed757caf22c39311743cab22e05cd331b8441730ce16396482f3498945134c82e1345ca31eb9db11e1c7864fe463b18e8dd571ad14e00e5c5b06da12d713c0ba81e4f373038f3570cc1b20ef5bbf1ef80296ecc4c61b95b8343c836107bc01200581ed6dfc34617795516ddc90206d83b668ee09a2665a372e59e6d68cc7de7d059af52d964e06d91b1646c4f23038445644c8362928ae1625d43632c9371621cf9e31493ed607caba2b78dfa2ca581b2ab8aca0d850ef43ba1dd0c6daee2969a5d035c0d614684fe73040d773d850e)))) (q (q (q (ReplayFast.packedGroup 6 0x2392be2e48b021a390967b584263e3973549fc9ca5e38f8a5d793f202392be2e48b021a390967b587aa8218f8f0bc9f093e2d3f202392be0b18b020dd810642a45db5e685da39e97693bcd77202ea01a81e4e7b54e889133cd77a29d97712cccbb22e045db5e691da27293f202392be2e48b021a390967b590224248f421fc8426176975e0e183e21f59811176cdae4fc808e4af83761cb9e9e5e582ba5de8a762eb9c4e5dc408f176808e36497a5272cb3227e9771176d76a0c289c908fc5da08f4b3327da1ca27f9779224c8925e949cf04193f122ac2ba7d448933a497a10c2d7a2224808f023830a54e97690c2c1be5d4979906fc08e05bc3f6539408f06f979a0239d82476408f06f979a2c8808e274815f2ea8be5023d3f239e976a77f975e1cb94ee49f81be5e68b220da808e057968a442977a2e781760e9a03a3cf97827838d7a0ef81ae86789c5057d3f20da9e1205d9ffd023d3f239e976a53b836a0239e12041c172580408f4fc8e7a5da9dfe5d7872e53b927e06f979a0da8e66452914622a816e05c8176057977a2858a025dc978222081b6810a1da3cf8f5a3d88fd241089a20418cf22d28b321b986e27a784de0a78f8a3e38eb23f880ae0c28ef202348ab5a2960239e976a17782064fc9dfe5d7872e53b927e06f979a2c88bd24538e162ea88aa873978e07f90b61d38e5a6b6858215f8e7e6928ad67c681b634189ce5e061cf17793f21cb836a2e69eef7f283a522ace164fc836a4538e865f48d7a5e397822e681b622a5dff4fc94ee39e976a06f979a2c8836a4538e2e77f91da2ea8be6274960205c9e125a2a1ba07f97a25e39fc65b85e1370c9e127bb609f3c49eed22ad3f2580a1ce05c88a980ec36a05d89de80e5fff2f98ba65de5eb376b977977fc1be5e69d8310294e539ec1be272cf225e641bf53b81be272a2c936ac4c66fa4b3b85c89f684049cb7768e7a5b89bbe4fc836a4538d460c497a22bf8e167d1978e2c681fe36aa1465e0a1fe8278b3a27291d936acbb23738daa0aa9ead272c9e22724e7b5b893f21cda2765d749cb27697720b5977912ec73e5b842a71469a1506fd4ee5e89dfe5e382a627291da06f93f22e4836a5b8a27612e975e3d69e0e1cd8f4242383a642181765dc8fde5de49cb5e88e9e5da9d8206fc2ba5b897a22b593f20da802a89d87521ef8e7a5d7873622181be3cf89d278383be06b89ca87f5d832ae8ade5e88e9e5da840637c8df6453836203f8e162ec802a29e88067605dff53b97a22b593f20da8e9e5da802a1d487be39e9dfe3d690920ef92ba06ba1fe27489c977fd3f232f9f7a5b85c331db9c3112ec02a89d84b967cc80267c8115604ce9a5e94d933a597a12e1c1de60448933a497a512ed75e1efa1725a242a73a79769038c85e0a984ba4af92965e680e253b837e0ba9ffd12ed14e0a9978e2e6885e0d98a1a0b18af6224979a03894ee0e0838612e975e03ba2ba2a990f5224caf60b18b9a2d9914e77fa2662c7841253b976a0be9eb236480de2248b8623a5eb32e6975e49f872e88240e30a980e25e342a72178fde0b582a5038c0e20b396e1038c0e24af82fa7ac90f743d8f457accb920d983a258087465b840e3295885e038a2c922bc6f21d340e3101978e2ba914e5b880e2364975e4358dbe5e8485f2de8b66286885e22b40ef4fc8b920e1975e2de83667ac97828b1868e27489da5dea2ba3cf911203ba2cb5da97533a797a122bc19225c40ef2de9eb25e083865d78b7e453977e0fe968a8b097a65d488ae2ae8ad621780ee23a62bb8ae83a18b1c3865d793f242390924448f427a7976a5df953a5a297a68b0c78a3548e1239c62bf3d088868aec73a580467f256867d8adc9b236262b331b9ddd887cc4288762af0e18e2e1f58715002cc8a33d854e00262ab0da81b682562a781683523b3615705da15642a62a378a8d0a3ce84f18a7ca2e29d8a318a6cde20c3877e2c181b60de83c72d083c58a5d6d2174922d87ee1fa5a243470d1962256385da47f62936a1820a670527f1d7927d589cbd25894eeb28ea0023d48ee97cfcbaa7cf628f7e4a2322538e7d496c1e2496628b0688bb67564e8f3858e8d12ac4aa7bd62873ad861d868c88227981b686860cf2a5a0ce3cf5fb32e69fb18a0c3ee7fb59e31cf8b92678434b0d7834a2b84d5b14f8d5989fc8822c38eea1969f0d89dc7ae00a405b01682e9865cde27e9617f204802980cc3761ce9bb180acfc275c5f6775ba18e3c75c1f80a9f550f0c76620099f20f0512f0b0912d4bdcf6680c4a7b43c8a790fac3de7d983e9481c4ee1e984f1467c72e85f517345c919e03080b6481517345c92f55d0c92a22e884d1a7cabe1a7809d538d4e289d40a30048441027c0a211d809e2b857035d397023a797416cfcaba2b783621af5b335a0967e3a496753f2db327078fca6cf5b336cc85421599bd56ccdb3614f9b314f3d3da4f58e924f342b70df82b5237c8de336462f365862d002c45a00284dd) (ReplayFast.packedGroup 6 0x225d3f2003808e4af91da816978e5e88b9a85b9056781808a7dc9575198cba6280833b00391da02392be4fc9e622fc978e10095f653b40f74fc833a5d78376041800e02392be476977a05d83725e380f62258f3e3d29e0e3c4823271381ae53b88aa805878683297821d4968a5e98d7a1988e89225d3f22e7808e4af865f7d596e103dd3f202392be02a8106476808e4af80ba5dc93f2003833a5d783765de83725e39c4e53b889603d43730b18af6498433b0dc810602392be0ce94ee0be89f22459daa1974917476808e4af80ba24549f302392be2c2891776b9771197c1064fc91da02392be00395f65e38ba22c4836a0bea14e0ed978206b8a0227fa06a77b43734fc91da02392be0ce94ee0da82fa5de83725dc8b0a02e865e3cb43730ce94ee476977a4fc808e4af800e57d978e0418ba22c4837222a9e4e5e048ab05d8f563c19269218cba22c49e4d0dcc33a53b8896476808e4af93f202d95760dc80f702392be47680b655d80a65de93f200395f65e3810621881760da9f523cf8f565e08a0a3db9ec222280f60668a7269c489747693f25de808e4af836a0be81ae0ed8f5a3d080aa7d4433b041800e4fc808e4af84027ba82f20ce9fd25e3433b713810700393f202392be476979a2e48b022f790923d08cbe85b978e225977a22a833a5b882c254d975e0e187aa245977229d8fde04187223738e227538711245cbde4259ed6836433b22a808e5e691da5da84265b8808e4af93f22f790a63fe90967b590923d08b022e4873e0b095360e6975e0ce833208882f275d880122ac8965de808e4af93f25e68bde4259ed64239e0e47694ee0be836a85383b65e081ae27f9f0e5dc489702392be4fc979a2f790923d091da05d889602a92c1225c08e4af93f25e68bde4248f4247694ee225975e0dd8e7a5e5872e5da489702392be4fc979a2e48b022f79092476817640b8f42197a1560e68d261c8a0d64fc808e4af979a2f790922c08b920038cbe85b8bb25e3465f02392be4fc80ab0b096e1003d3f202392be4768dae00394ee0be836a02a865e02e9772225979a2e48bde42390927838f420ed820a176839e5e382ba2c590d1225d1da02392be19780ba5dc80a602a800e53b8dae7ac93f20da808e4af8176218978e0b18af642c85da20f8f3e7b08f565e048634fc81762e7836a02392be0be97123b3883e0ae88627d48f5a3d295f20ed90325e081ae24f88fe76e465f02a93f200394ee0da808e4af82fa36b91da22a978e197977a2e7817622597123b3883e0ae88627d48f5a4078f2a3d295f20ed833640c978206b8b0a24f89f25dc88fe76d48974fc865e5de8b9e02a800e53b808e4af82fa4e09799197d1da00394ee02a88aa5e3808e4af82fa36b93f229d97722c288960cd82ba3b389165e690221974897476800e53b80aa22a978e36b8a764fc836a02392be0be8f267b59e0e425a14e0ed8bde5e081ae5e69dee2808ece225810a00148ab4fc836a02392be0be8b9a0b18af60cd8f263ca9ed67838f4232f909685385da7d49fe62f79782056977a20f979a2428ba6280897102ad3f200394ee0da808e4af82fa36b91da22a80aa5e382c62bd83363c98f2a7838f420ed821217640ab4768dae27480aa798979922ad3f20da808e4af82fa02e822608697720ed8f5a3d085da5e380aa29d979a5de88aa3b345db2e682c60e7400f0038f8912ec08e4af9f0a4fc40b305d839a1c88fb5003c5da06b8dae4fc808e4af91da12e979a39881ea5a280aa2f7800e42590a65da90227b58f1687e891608d81765de40ab27e89f633c400f02392be2c08a564fc914a4518bde424909642990227b58f16245977a05d823608c85ce02c80ba02a957600383730b08131003d02e3d08b9285588627d48c46214836e0dc800d398c08e4af979a36b93f24769782872a29e2f790967b58e620ae8ef25de8a766644ef302392be4fc8bde4298f16424902e423903605d89025399ede5c8823220f887e5dc80a62c588e9398c08e4af93f28728bde4259ed6408909240b908e40d978236b89165de94e65c8883e5dc8b162a0491736b808e4af8a762eb8ef112ecb1224584ba2739769245cdae5c48ece0ae883e2e88b1217681ae4fc91da245839a3d295f23c4978207a9c4e5daa1fa08d89d22f949cf1009f05245c9ce47645db36b91da1768f8a5e88e625d789163b382ba2e893f24768e22273a0060e6491702392be398975e3b382ba5c4883e3d195f27b5978246983320bc80a602ea0865dc87d61f38915398d7123b380762e88b124fc9c4e5da872e3a597a67d88be6255a13e274977a28281763989781713c40281659938369771041c1060e644bb12e93f127cc08e4af887e22297722c289f157ccf4a40c8f46408808e4af93f2539977a29d97722c280ba2799991539cb9e05d9f1d3e2cf8a5e8527f2f08b9a28e83768008e1257c4f8b3e2978d3e3c0ba8024f8b36f96e1176d1da5e685da5e3927e476979a2728f8a5d793f2)) (q (ReplayFast.packedGroup 6 0x2968876117c6566f9864619a868a6f4808231f848a11748775c2970611ecbae11e4867349891623a806a10e8d2624588ea01a97667008c4639899be2199d523168c726fd9bf23b082eb01288be214a21e29589220ba802e3e84867349891623a806a39899be6db8e7a6fc9e4221d89662194e7b349891623a806a5d99c023118e7a3b0cec24308e893accc5a21e4e8b11f849612c9bd26fd8c7e22f8cb939ec046349891623a806a5d99c023118e5222f84b26fd4e6312b8db1090c2428494db30178439092c1360924d9310d8c6e21e8d921288915364c4a223a49f327c9a8a6a0850a6a64d4f2f494e1352c05e5ba4cf3485817e4624cef1288705320cd4a05c817a51349f327c9bfa1419c2d27cc51e1439be9265c99606889a23208c6627c9d5201e805e33c84fe6db9bf266f82223909c022968cee4884d4b486817e4634cf306889a2320899633c8e426a84cf306889a232089f201e9a922658c667549a52296870633c9222177808a6054cf336b8cef3928479320cb4a1448bfb13f9be92d2da8a13e9a8127cc4c226549a306889966f89a8626885063929c05272e1be2fe49a36a185067018e423199d526dc84c2708847a01e9c0e296922205c817a510499724581a223a4917245851a1439be1245dbfa13f9c1923ada866a685026a048cb06d836a05c85de08d8f063c2a1b63d0a089229c3fe19748930ff9e551cac72a6ec484b2c78a0a867a11d211d3fe571447b01e8479199d7762df9025197c1de5ef44bb10984220c5a0850f1cb9a0b1875e1cb90cd08cc0ba27982310bcc30e37b879a0f1412722089e626841073a68e965cf40f73a496fd03bc7ce66940e31da877e5ec40df1d085c220040ab0b19fe5023c08e4af93f202a800e4fc80de5e68baa038976a1049e7e7c1a05a2fc8db65e897722b9978e2748a125de8b9a5e097aa2108902220904a415904e40d9e0640c8cb226688ca773957606b80a605686020a140e3037979a2ea800e02392be4fc8d925e99e7e5dc80e253b83fe841a05a36d87d65e3977a5d797aa778a001038cd925e9808e4af93f245380e21d4876e5a297a25f491c25b840e34fc836a02392be037979a2ea800e79f97722c28a89037e2ca037978e0388f3e78380ee5d7889202392be54e802a80994ed038c08e4af93f22e480e2037978e03bcbb24539e5a22440df02392be2c093f22e480de3ca9ed63d08cbe425a1427f98bde36b80ee53b92c25d4892e5daa2be5de88a65d740ef0378f2a32fa14236b800e5d4976a0fe80ee5d79ed21d287aa36e83860f8a28644940ef4fc8b920378f2a3d089f1037c08e4af93f22e4800e0378f4612e82f20be94ee5d4976a0fe9eea038c65e5d740df02392be4fc905203797827c28bce4fc8b9202392be2c09fe620f800e45382fa53b81e203897725ea977a2ed8a0624289c627081da25c896e3268ac2064818e34f9e667bc8b81038c00e02392be0be94ee0788aa60bc8b0203b83da0fea2c9037d3f22e4808e4af8b024149fe620fa14236b8a3a2ee800e03d977203780e25e981065da84ba0bc8aa60be94ee0fe977e7ba968a5d78376384911e8b0410760480e303d9772414a14236b93f22e4808e4af8b027f9883e03890923d0908e40d80de31386665de89da21290fa2a882f60bfa0ee2668126041466738593f22e4914e2ed8e4e3958d3e34e87227c683a2221837619994ed038ce164fc8b9202392be4538bde276977a2ed8e4e3958d3e34e87227c68e821d4a20a53b953a8b240df02392be4fc800e2d38b4a23f89025de8bb628680e225c815a064818e58085da3cf9e0e3f388465e98bd23858b822ab8ac229488ea0379c69211c08e4af93f20038e9a5da9ed25d7a0ca53b8fbe5a283371e2a03103dd3f22e4808e4af90528508dae5ea89e25de8bde2ed90923d080f62d383a258087421ce976a7b4975d03dc08e4af93f22788bde4248f4242390362208b922c090527f988468508c4e265928603d812604182f643e41270468126176410728e93f2003820602392be45291463ac8efe04183367ed8db25e843372e48bba33b8d4a405836a07141072c08bba3538c8207182fa3b440f701f82fe0cd400f47680f6274800e798979a27289fa27da1ca5dc977a242888a2168b162eb88ea25c90f2849400f03d91da5e381065e689f65dea1ca24293f202392be00395f653b82c633c975e0e197560b98916109990133cc08e4af8af600393f22e682c6299905e3d489f30dda2b9245ce225d5874a1eaa201041c08e4af8af600393f22e682c6299905e3d491da57d94ee03d89d22ea81065e88be65da8e962aea0025e98667829975d0cecb9a85b41072ea80f6274833903dd6e2476808e4af80f65da93f2041977a05d800e1cf82c20e68f463eb866522ac2c2225dffa0e6410703d976a041800e4fc808e4af91da76b97725b880ba1cf82c20cc86633ca8faa19940f704193f202392be47680f627c86625e09dae5dc80ba22584028aa94ed) (ReplayFast.packedGroup 6 0x36f8e090d0c40252b42ef1f886aa4a293920bb83421f8966a06f95520ed8e9237784a65788dde0be8b0e0b091a619691025858baa7b48dae44e8e09129c2fa2c395de584962e0b09fde32c91a6594865a2ec91027e19ed10edc2fa59a8b0e1f89f3606f955257a963a58782c27f78cb203091a65968f321968bb278191027b48dae3828a9e23389d279884d10bbd39259a8b0e1f886aa7cd81be55484d21fc8baa79fa0b646a82ee02da2aa21896490d0c7e27cd966a1fb83424e482fa0de83b212995ea0b09fde0eb91a659696663c98ba22189e7e78399ae0ed44a72c3837a1e38a8a0b095e10d0d66a1fb8b0e0ec87e27cd834258e95d64e1878e12943431fb87e27cd966a06f955203093920be8b0e0d08f263ca9e0e3d0a0ca57a9fde0eb9f5659696662e7a05a2c49646104907a18947ef1f886aa4a247e306f90ae4e44697104a23508ec1b62a38239113c37a82541bf06f844e1a996227d0a01115dcb9a882444f1a586b25889fc206f85761a587ee66986b258887e280494ae580a0a23768ac676c8d461c88b222ea8be68158e225888bca11f876a0c3844e2499dae4e491aa58c964a0daa1a1249d39246a963e59286832e7a039113c30e588876a1c88d7a26c8d6626995ca4038b820d99d663d79e0e3f08fe61a0880211385264208f866d347e315d869606f86b258887e280447ef1a5857658087ee59c95ea5879f8244a94b51fbc1be15d86961ac874e1f8cb222ea9f067a39e7a3858be60d48df23a18e5a33f8c5e3758d422558b511e6c756740469b1859f311a5c57606f86ba35a88fa00aa05a798840210494ae1a59672581928e4e591ae1e6a1e60b0a05e0da84a63d68b0a3d096367d48a165904697023928a816840252b830e1048b122c386964e691b20b0836a7e78f263ca9e0e3d0a14e7d4964e41e96451a5cb0e52b879a1299391189d63a4e691b259380ba8aa457b4419e9680045775979fa206f802a13444cb5818e9258241bf06f81321ac86a610b881220384ca134d66a5978e9259b44cb4a29f0254e84ca598961a44883ae4e544cb54e808e52b912a58544a70b094ae115c36a2a242eb02e8f0e7c341bf7ea84561ae82ea58885221d48baa7e0a0561fb81be57894ae4e491aa1cf836a17492f5115dfaa58882ea1ab86961a6966a3a5928a1159df259b87521f287e277694ae79889ae21f89d20be84a62858a2258f964a7d791a9129cd4658596328629649115cb0e1d484a6576965a1f287e258394a60de84562a244a758884a657a87ca1f895d252683c64de44a72c3875236f90a212994b61f1961e4359399129c7ca1f894a24359335124c80279a92b911cdfb23cf8f423ee8fce3fa86721b6852620044632a49f2d115c2ca0b093890bad5ca0ba966a1188456588446304c86a61ee87be1e9846257f94aa44a9611118ce9258294b6117d12a58744573a7965d0bac42e5889fc20ba442f022881281642eb1fc82ea1ae87de59b42eb1ab966e1d487d206f82ea10b937e4de912a4e5442f0c39d7a3d78fc259a95e275b96150bad4ae1f9966d0afd6aa5b182a33a796d1033c0ce0ba850e14082a26a49dc678b42a321e84da31c9dc908dc95a06840cf0ba850e14080ce08d9a863ac9c1508dc4a212a84da6a5412b10b812a01f8461033c2ea143850203388be08d84da10e805e66042371288235090cb1a7a940cf0ba850e14080ce09084da6a1424303384da0ba845e03382421488c4a1438cea3498d9210e88326a880726609a5221d90023ab90723ff9a7e15d857a6a38f766a742431438242136843a20c843e0049982302847269f824b1228865090c50e13682426a3880a182424315185561549a7e6a7845668f40cf0ba80ce01284a2140823712b99c1033c2ea14080ce31f8241033c2ea1408236033824312884966f5423711f823631282ea1439e1609290be43090063b8884e24882a2090807e032820612481a269f42a311f82ea1409bd6268849a0819316670424b11f8965090c4a612499b908dcc4a19d40cf11f80ce21982ea143850208d84a66a19b360178241033c47e31282ea1438cea140842e132854a15380ce08d8cba42f9006213892224a84a62689a860999c1108dd9c2660999a01a8249033cc4a20a808225990ba42f90c23ab8c0611890063b892fe28f9742887885203380ca0c0862637989262bd82be08d8f063c490360a8899e2cf84d22aa49673128cb9117c2ea140850a70184a2117486731f88be312847719d8ffd117cd2613689f10baddea6fc8c4a2198d26364845e12b84a212c99be2459bf639e88ea0ba8e89117dc02312889e10e84da10f801200680720179a823028c123169b6e66f89366fd8a5a21d90023ab8cb61179c02259848a6f4847619a868a4d69be5259d56a29d956d0bad0be6db806a0ba48770148e51219c86612888750bad0060ba4877219887612a9bf521dd2ce39899be78b9bf222f9b6e1369a8224da2224008eae10e801a10d843e7008c12))) (q (q (ReplayFast.packedGroup 5 0x2c68ca20c58c22201880e4028bb22ff968255886161cd82aa0d89eae03686420ad42ab0d582aa67f9cce1209c652ffc8ce1ee94652e1c7c21ee88ce4ee8e924ed4b475b08e925af48cf1ee8f225b145b349d88ce5b6409f0fe8bd60778b863ef977e17f8b462dc83822af8ade0278c1a32784f216c4b470fe81de2e18fbe17f85aa16d838277d4b432ed9f4d075c3863889eea1ea874a0f887121c581d636e4b3f1f5a105268ded62684af33309f192aac33a02a8c4e81d4a9f00584452a6c2ca36f833d2a4d02a25042e30199ebe0b84a770b09f527a589a10bcc1b60bc4a3f2d08ed22d1a14d27cc2ca7e749a72e7836a2f089022779b76853a0aa2a68f5a39a8f19268cb0a7be499f06d89e622082fa8309f0d259cba668e492733f9ec643648d30b4976522ccde2854830e2d042eb06e82e91fbc3ce07e47e30da90c51e5c36a22199b20ee46c3766871d1afc3021e544d32e4836a8409f8d132d71640f44a7012a21d117dc5e6d4854a723444b2109e210b6c36a2bda20d0abc3027e541d70aba28506fc6c213487e20b681d606f955259a8e026efa276572844a58096160de9fa5112c7e254e94ad0b6c2da4e44343687a0e90b6c44a06f86c242b87ee07596562ec84a6201874a00a86be13283420c582da10e43430d095de5999612831830e52a43430d095e659c94b289c96190d0ce920d0845e57a44a706f82ed112c1be1b090ae07595522498af222c95ce13284a62a9844922cc9262bc81be1b090ae075955237888b2129953a2348449249c1be1b090ae075955213496622ba960654e892611244cb13295fd22ccde2129a165112c02a54ea2761d487be572844a52694b25278de2129444b0da844a58195ce57b87367d1444b0da844a86588b219c8fc681749270c394b1234d5ce0c39499233dff20dd87363f68f4e7ec486303082c623444a70b384a51b0c7ee07581be21887f27cf86c1218d62207581be3c886bd1fbd39206f90ae85f88621fb93e258847ef1fb81d606f86be103938d218c1be42b81d61af840e13447ef2f684d1189c9f68524343529a05a18942ef1c1843618741d71f89f360bb81d60d084d1189d4b63a494a90edc0b667d43432ea834282d41d74e482ee1f886aa7cd966a06f95520ed929257a963a2c382c232c80c21348342816965a7de81d612943b70bb87e21aa9f3659a81be37783b613444a72e68bfd0edd5522ea928a2c383428168bf2274a01e5789fbe58c96560308ec6) (ReplayFast.packedGroup 2 0x5a140db1ee82aa59f87c21ee80da16c93b50aac7ba0aa82b63c896750adc2aa1ee87c23a496810aac0da1ee87c249d93ba03692761ee8e923c893ad036c7b21ee87c223380da5a48e925a340db1f087ba1ea88ce03696a23a4969d036cb861ac87ba1ec87c21ea83fa2338b462918bd6)) (ReplayFast.packedGroup 1 0xdb1ea87ba1f080da5a8969e3a48f225a540db1ec87ba1f080da5a4968e3c88e92))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,27952979976),(2,5378642594998538279),(3,47783990),(7,1163938506494813476048005),(10,66945726),(22,28493292681),(24,14595962014345),(34,55673513),(35,93238),(36,5921439236297348),(37,13766349623940),(39,3483476473503891089),(40,59854983),(42,6128138514196347417),(44,5119507912283400209),(49,4757210232670917124),(51,22859012653),(52,65648808),(53,4258306302629927437),(54,6803730614002222),(55,11263474168257053),(56,13219120573983),(57,2183901960995908116),(59,15487026937497),(61,13211210645556),(64,8706509853774489),(65,30098096692),(66,7047339814490758),(68,13766483845257),(69,19662509981209),(72,13081841319566),(73,11759150042456590),(74,7009926146103710212),(76,50680372),(83,2356399237508428280975),(87,59093200),(88,365434437400631317535345871876),(90,28493289092),(91,34284584601),(97,4830535838628321796),(98,401731358463195667910101306372),(103,14038137638532),(104,53551245),(106,31858449579),(111,44),(115,6838846402404996),(116,14321486209675),(117,13287999749777),(118,14321487258247),(123,11978433175173),(126,14179607584911),(127,33614573781),(140,4902700979855825932),(141,28103221389),(142,1984404021099373064),(143,4902736166918562316),(144,16797136160921),(146,3842321375841801),(165,2310156276534584112299),(168,23379345966),(169,2180107296821870860808),(171,9857678891561489),(175,30115191854),(180,29584632453),(181,14664815948433),(182,5849485163033),(184,14595949406861),(185,55652501),(186,739295472194643307537),(187,96424),(188,1172956300338697876497),(193,10105486972067342),(194,24467784246),(196,34290107067),(198,2253678528049456635916),(201,6838846402403460),(204,37587527688),(205,5660997938939976221),(206,11970669802961433),(207,572496795310984970644500),(208,57594899999),(209,25813917745),(210,8670639495398041),(220,2092666194026312209),(230,19524392069132),(234,6146150981033273356),(235,3416945662898710),(237,849632535856824985617),(238,19662099985430),(239,19662099985422),(240,1425428596998037023),(241,2995146320525849),(246,11016497343630),(247,13078217176214),(248,13078217176206),(249,13078217174158),(250,2069500797847276695702),(252,13288402138265),(267,30249680553),(269,125608),(274,850138490570293909512),(275,3100283360254984),(276,47788097),(277,3100489519739412),(278,10351220965264902),(279,1737170469836129591343),(280,576950710029208548553750),(284,105382357036996273589806971418),(285,970295055908914351625),(286,32805067397),(292,1750392833345878064),(297,22279223282185),(298,119473),(301,119433),(302,4041993747406594190),(303,242125811912511557938190854),(304,121476),(306,3092013497195602152516),(308,1750498385116020253),(309,121485),(310,86157),(311,10492233332577802),(312,2190053646288632503962),(330,3416945937627673),(346,46487207),(349,2994940296313369),(350,2995146326817305),(357,55679173),(359,25679437446),(360,5118802502559740948),(370,7893279110627889),(374,9998206727893516),(378,3908838338076685),(385,13149222293648),(391,64084156),(392,14041762306692),(393,1750638916444369425),(394,201485),(395,10774465299375634),(396,31865277069),(397,62214276),(398,1182855461621469750849178),(399,25684436626),(406,221977),(407,12599194369681),(408,19325757975060),(409,34273575071),(412,21311373730854),(413,10386619027722280),(414,4902630611650617870),(415,14388849352333),(416,2784864855931409),(419,24202299093072),(421,15491464528529),(422,577218187818277337841174),(423,4439649722866683543),(431,10915890115400217),(432,1182763120097559780877466),(437,1750392832666121228),(438,11052161512006698),(439,34290103983),(449,121512),(450,2309849960702910756523),(458,2898338867443280927258),(478,34290392813),(481,19661701529113),(485,1749582213826227220),(486,1755833661215256374837),(487,10071464107322385),(504,4087236379032089),(507,7261129466519695),(523,4273499685822697996),(524,90761),(526,17209723291290),(529,8952246253421096),(530,32002907849),(531,11406618723912196),(532,11406619797654020),(533,10383794401464336),(535,14114511200901),(536,960764735757178124825),(537,1967268544431279625),(538,14595962014396),(539,14596633102989),(540,15695473642116),(541,11407790176242197),(542,116877),(545,9999035523676692),(547,8178677567555720),(548,15487029034641),(549,2113058550847496),(550,15833181032070),(552,15969947823752),(553,15486490066577),(554,2114708356470792),(555,25819970203),(556,572219426876885858787854),(561,3027449892937618721860),(562,739295191544033458705),(564,32941125845),(567,31329723048),(569,2282360129040322758817),(570,4257602201547987468),(571,15970888681608),(574,47788084),(577,17556680594600),(580,458919543002286356446746),(581,8315629299849741),(582,6803528219713184),(583,16108059989642),(585,16455818647726),(590,1016519721563463126084),(593,2093475991198667276),(595,32126885035),(601,30252827289),(605,16245767637132),(606,2032968233056112547972),(608,28105083529),(611,15419108553268),(613,7189729393057837),(614,11757088458443790),(615,5438644695569),(616,14817640532420625),(617,2290613471667301393),(623,16383207118022),(624,14321487285390),(625,16383207117966),(626,22349963628584),(627,30255710879),(636,9857682921242137),(639,27836912270),(655,1018473647945519507741355025),(656,19257708261896),(663,2183831177381321289),(664,850138489812765391385),(665,11970670340647444),(666,25543392915),(669,711516564697091681297),(670,3970782161138690185),(671,32805040788),(672,16796599290004),(673,16797136160916),(674,3100489518952980),(675,14538715573272081),(676,7425738431041672204),(678,1118157028665490420246),(679,116875),(682,110412508661818064681757950112971289),(694,30253334161),(700,1206485939503428568450202),(714,1995713539045863270545),(716,8811377389573274),(718,896327513761860304401),(719,17553714659487),(720,17208109275802),(722,3392699276957342220),(724,30254925972),(725,7786519121491432474),(738,28507685469),(759,24202295917081),(761,30256771280),(762,10915477798539807),(763,30256771232),(764,30256767136),(765,30251761809),(766,3392699266219923981),(773,195),(778,6556063871077508),(779,4041781529423412767),(788,31870799048),(794,1959036363857531794456),(798,12674015933009960),(800,14038132087309),(809,5316783586016496644),(810,8952252177885248),(813,199475),(815,213845),(816,8425243860378778),(819,17557082196168),(821,31333126312),(822,61182120),(823,13766485398046),(827,121521),(828,14038112411661),(836,16454879108267),(842,203559),(843,25028816327212),(844,11442425605167148),(845,32932193938),(850,59859593),(851,58834624),(854,6597182617747481127),(858,55667864),(866,34154060974),(867,16448965138058),(871,8353980147661466),(872,17549016788147),(873,4041781529419995691),(874,3392699266222546477),(876,86153),(877,30252810385),(881,8989225404431535),(911,55388804),(920,137),(924,13449173917031486),(927,34291182830),(928,34291182782),(929,34291178686),(931,34286696616),(936,47743513),(937,63822540),(938,30783661714),(939,199463),(940,119437),(941,31856088719),(942,7298155903778819076),(943,7498148007314492438),(946,8987851014896815),(950,137993),(951,203529),(952,207625),(953,4263158245243418),(954,285751209068872729145651734),(955,64320691),(957,923708835992394799626),(958,8988401584932030),(960,207631),(964,217873),(966,7516303143849202714),(967,9857678894709273),(968,59081369),(973,64345812),(974,4511425704497862283),(976,213789),(980,221981),(981,7442766773364734481),(985,19731230259248),(986,221983),(988,969825696179090625028),(992,25414162053),(993,1839195711235432463),(995,1533796807160902161),(999,31870799016),(1001,34290390244),(1004,31602362568),(1006,211767),(1008,215863),(1010,8385997507206191),(1011,211771),(1012,213819),(1013,30253334673),(1015,28642218644),(1016,208751),(1023,20217631100425),(1025,201541),(1026,11016496292491),(1028,13975596903566),(1029,7444245549811274778),(1033,34291150495),(1036,217933),(1037,211791),(1040,217935),(1043,1876493624525753364),(1044,215893),(1046,7895964702025872),(1048,7444104811786046486),(1049,17475179954712),(1050,6039122466071680026),(1051,7281835314229838882),(1053,208745),(1054,30255718093),(1055,201581),(1056,25782672913),(1057,24202299085329),(1058,185097),(1062,11971012995617333),(1063,220001),(1064,4263158513679897),(1066,1750498381620848652),(1068,1588262417285523468),(1069,4511425705306038413),(1073,4087236378506265),(1074,8354875116201114),(1077,4087445900257821),(1078,32140282060),(1079,62214281),(1081,7614145858209928),(1082,13655941005725712),(1083,2092772303349770772),(1085,19596466991638),(1087,31864463501),(1089,19252876425753),(1090,30255718605),(1091,2310120247737570400922),(1092,211839),(1093,13078203759628),(1094,196431),(1098,8322989976095),(1099,1660424949186441750),(1100,30249669280),(1103,33614568124),(1104,32123737741),(1114,34142483041),(1115,1182661085416920002670736),(1116,3826100923738925065),(1127,25785824797),(1128,17557085580975),(1129,19257700396052),(1139,8326480947741),(1141,53565069),(1144,62248140),(1153,16106311734922),(1161,62232747),(1166,8424486197076111),(1167,496791068624948602080260),(1170,10103210088343569),(1174,14250883759761),(1175,17551299540655),(1179,2125490676726021850266),(1181,4263158111562269),(1182,14250078461599),(1183,2290824376312674841),(1189,30252806801),(1190,3697732239499279),(1192,62740111),(1198,47270111824),(1201,16448965138063),(1203,86165),(1204,4186247600226474569),(1205,62766766),(1207,10351839440555529),(1208,20218434833935),(1213,1173121464749014554),(1217,3826102565609973824),(1219,10106658568592446),(1222,15828877659785),(1225,1903479536090854473231),(1230,66699292),(1240,17484862226460),(1256,6415521649802780),(1257,3681981670456842253),(1267,34150049820),(1271,6768266911443996),(1275,31870273740),(1277,4041992300807135881),(1278,19662107328025),(1280,61165709),(1290,34288006831),(1295,25010198157),(1303,62214285),(1330,34150112302),(1333,14179607584389),(1334,21239743006),(1336,66699456),(1338,8847939646900418),(1340,785159744597941828121),(1341,2995145789423133),(1355,1071499418283345197590),(1357,1750639123142818329),(1358,66945695),(1378,4583551737476186152),(1381,16797136165012),(1388,17484855964200),(1389,9998691797842452),(1406,558200063828146558086152),(1417,8986886527348377),(1449,4087236386372121),(1463,7332188635869841),(1465,31733151899),(1472,17484862258228),(1476,32808217284),(1483,7444104398663094806),(1485,12872058743950),(1493,14458657797791),(1494,34284602015),(1497,125572),(1503,13286388870289),(1506,14595412521561),(1508,32140284584),(1509,9997661133616145),(1514,23376050819604),(1519,12599194369678),(1521,34290362002),(1524,17552105897135),(1526,15487425658510),(1542,14521324611720),(1543,4602375375478401169),(1556,14183645126737),(1569,31870785704),(1573,13766475698716),(1604,16383071298190),(1606,25009394820),(1623,1182643179598000991799344),(1644,147229),(1653,2995972832768534),(1656,1749687426298427924),(1660,1173121465285885465),(1664,34284613792),(1671,219935),(1674,34288006839),(1675,2092772301059929108),(1676,66940591),(1677,4263160526942742),(1683,1921636923615767436297),(1740,17484857501742),(1743,8703069441304712),(1749,17556546614959),(1759,34291150511),(1760,25010198159),(1775,66945711),(1799,11793094774372889),(1804,10067203499766801),(1806,5316572067735800836),(1814,1206513730503194565162001),(1832,34288009915),(1840,34287499452),(1844,64311428),(1859,8811240487490714),(1875,32528492181),(1877,120469),(1878,8811378329066123),(1879,28494066265),(1880,34291155639),(1882,11759150178277958),(1884,5588619768545176086),(1886,19662508932637),(1887,8248633055847050),(1888,34284581521),(1889,32944540872),(1890,25543124622),(1891,31452649093),(1892,16111004898984),(1893,27295046827),(1895,5660817893913029149),(1896,13479879285156878),(1897,147225),(1899,59087561),(1900,34288008379),(1902,15489718391438),(1903,15766344805012),(1904,30253355662),(1907,5984022775561750540),(1908,11263474169831453),(1909,121493),(1910,66972910),(1911,59854997),(1912,174877),(1913,12004196973291532),(1914,197),(1915,15489719176334),(1918,6132534840930321),(1920,15416541872689),(1922,969752721797568008708),(1923,211743),(1924,1443442098927313420),(1926,48852147),(1927,32123737738),(1929,8670227180917398),(1930,53310635),(1931,101032),(1932,203589),(1933,199467),(1934,31858448010),(1935,55677125),(1936,53579973),(1937,153383),(1938,64318643),(1940,19662509981206),(1941,25146769567),(1943,31855302282),(1944,59091664),(1945,33749059778),(1947,1126911498020117294097),(1948,13287462878874),(1949,34291178679),(1950,66972862),(1951,30256763537),(1952,1984404021099373068),(1953,8988677133927599),(1954,33618510524),(1955,34289599164),(1956,738988346639628114956),(1957,146201),(1958,9893138809500692),(1960,19252870132244),(1961,16797136956100),(1962,7754814357316236),(1963,16797136956052),(1965,17556546614943),(1966,34289608370),(1970,6697078121901201),(1971,34291178707),(1972,32806896315),(1973,215833),(1974,3419217036325384),(1976,32806893723),(1977,1921998830070982023740),(1979,849723348854443881484),(1981,119464),(1983,17548607307414),(1985,59093152),(1986,19252869607958),(1988,32945591500),(1989,3176173414194881038),(1990,17556679805122),(1992,14183645927050),(1993,30256742041),(1994,6128983214411520585),(1997,66945719),(1998,8423450695245967),(2000,66944183),(2002,14502291553137676),(2003,8811239547181722),(2006,25146769038),(2008,34289604821),(2009,572219120138842524627478),(2010,30256766665),(2011,33618516173),(2012,11548799724179985),(2013,4902701257823887886),(2014,23380884744733),(2015,19532855917076),(2016,59063961),(2018,7930873924063296),(2019,19661164658202),(2020,66942647),(2022,4511425704498656907),(2023,19253272785428),(2027,11757019469455886),(2028,9998210895723034),(2030,11971017158466121),(2033,4263158916333085),(2034,19593791305776),(2035,7982882241049),(2036,7982875423254),(2037,66940575),(2038,510865574243483033809937),(2039,4263157299952153),(2040,7470648022837321),(2041,11969020535539732),(2042,3699787515171247238),(2043,17548607307417),(2045,17212676079802),(2048,9998211568384537),(2050,2995146319999496),(2051,8318658069502604),(2056,66968766),(2058,7588218003097676310),(2059,64334003),(2061,10351428197436934),(2063,2208537054542600690842),(2064,14536653850295825),(2065,59089056),(2066,16383207119558),(2067,188199),(2068,7191378381820492),(2069,30256738961),(2070,59091616),(2071,19662099986966),(2072,1748489366777371660),(2073,22967089928777),(2075,11757088458445326),(2076,5119330268141073425),(2079,7568867561991580686),(2080,20440225412),(2081,13081841052814),(2083,813190677333598021649),(2084,1116585389422719347036301),(2085,3098358543817736),(2086,19596870169108),(2087,7658938589379305996),(2088,34290105531),(2089,34290103967),(2091,7802947880472556564),(2092,8847524772546700),(2093,30256763552),(2094,1922197484757135991428),(2095,8951415958417941),(2098,19670831480345),(2099,19597013317151),(2100,1533938093599765516),(2101,31733151931),(2103,10351839844781577),(2104,59085472),(2105,6026879402484973073),(2106,38401764895),(2107,11759152459979334),(2108,3085761198471752987665),(2109,3100492473055769),(2110,33612163693),(2111,32806860397),(2113,34284600480),(2114,16864778488452),(2115,16995225774216),(2116,3811453721503374023194),(2117,16454879106703),(2118,17553714667168),(2120,1985002157303931406),(2121,19364911748),(2122,30251761297),(2123,1206513730503194565161998),(2124,19670830431773),(2125,12528158519831),(2126,4512199486209101977),(2129,8988677133934274),(2134,8985096865277082),(2135,26336620723737),(2136,8636833415417026),(2138,55650962),(2140,19661701529105),(2141,31855302287),(2142,10068165572441110),(2143,66945697),(2144,605631542721451687497252506),(2145,5118802021523403796),(2147,159513),(2148,4472477100292633),(2150,14818671324571656),(2153,32122949258),(2154,61196988),(2155,37821066),(2156,34288009911),(2158,8989225404429999),(2159,185157),(2160,19253279076884),(2161,61165700),(2164,66699316),(2165,64349396),(2167,32943220947),(2168,125589),(2170,32944015572),(2171,2180758780640098328716),(2172,8670293209736358),(2173,27425317005),(2177,14172343804433),(2180,9859949053882897),(2181,27291899530),(2182,34290107069),(2184,11407241090701833),(2185,15487835390111),(2186,34290130107),(2187,1659510224232135193),(2188,33737497771),(2190,10351221367918095),(2191,2473829706062095981060),(2192,15828877659787),(2193,33737496202),(2194,29583839877),(2195,4602340057434373775),(2196,4263158245243404),(2197,3392345773231579661),(2198,9293627406424585),(2199,14676151837156394),(2200,34274629279),(2201,15491462938257),(2202,34150109224),(2203,16105367754383),(2205,66945723),(2206,14179604701327),(2207,572496398571592980114449),(2208,17548607042193),(2210,8811376969587339),(2211,17556532190379),(2212,3176173276195987983),(2213,11976547795505),(2214,2182526809497419281),(2216,4511953608862430379),(2217,32808217241),(2219,17548748608671),(2220,64311445),(2221,17486880005263),(2224,13449173369910831)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25956,get4 s25956 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25956 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d94a019839662c8ac22ab9dea65088f222f86763909dd66548652641467765098ce20c99322da8b5a653897e14693a5194d8b277a994222f883264c848e2918a5a1ea959a58a900202284963ab97fa64a85c23ff406720c993262c848e01a886e1368066111976677a84966418c36654994264a87aa31f825386f8cb9024c252024464b12b9e2d0e5ca522938b6e2dc83961a187190e5d93a20c99322938a521929936194993e1fd86ce0e58aca62c806a20c99322918e3e65288f6123886e55e808a5eb43972948a4685a98ce64e8a4e294864a64d865264f86ce641839619393c1194ca4e294864a64d993a20c9932194866a19d98ce144869264a870e01c99060e5864e4de470f633883264c843a38f84ae65298b208880421c546772b298b2135994e01a866a20c993238f8692652992a1238c3a21b808231f867680d46532938a52192993664e8a46194870e6338aca01a8cae38fc4b28714caf62c994a21b970e23dca462b08aae23c88f625685952b2c4d62db8b5a16c8e5d1c3c70e39898b11c3ca4e294864a64d993a1c3992a2b284964b3883264c993a14499060e593792b2c4962b2470f010883264c822264e8a4e294864a64d8a461c38653194a1d6654470f20c99321208a461c38cae0229dea6528c7e20c9932120808265088be0328ed66458eae38f4caf65280a62b08aae78b994223c88be559470f2918c5a77a84b21c39dde650956e3cc99511c5c83264c84820208a4680d8f7a3b880ca22788be78f99411a1c6461a187152b2c64e19499068ac995120cc832128843520cd95220c84a24b3483320c84aa652483364184a278b9942296883262c8ac22b28aae32b88be23c8f760d888223e084da6334f83291962a2da8b5a0568f8260b89720a086113e0c17e50c4f772b08aae20c8cae23c98b265088be2da8a462d69172645826a0a098ce651897224b982d3dccc7e88e4f6f14fa0dd21bca4621b405b2918a520164c2b22f8c291c3ca4e291870d3d3d3d20b197313ccca5a6414e3f88e845a3cc98f921bc89e22f88c2650886e651407f01f821603240670198e3d3ccc3ce14887e93cbcaae743451f13e9b09142cf2e1479aba1429ad9147c51e1439c8d3cbdaea726850673a4f2b790a2b27a94f0f3028c0e3604f0b1319ac515fc57e20582561834eff2bb9f29315cece108470f3158dd5137ccf615392de79184dd1c2c70e1c2431b0c69add214c386856434f3499cc1067c8be214410b0d3819e042469f2b7869d37fce2e86e4d371f5a24d30ac04a3dc40c701080c52b8cb0e87046272e3862502acaf602a4a8b37ea28d29bc1b6848400f100800d190cf82190433b2bd8339025c05e02545b301785b1055c1567c84a6b055a21512fc82a12f496f2c38a89219cb1a84e46fb2c09f9d049d11a04943d366c97950c9c74281c42b31be82b234d41df077847e0e04033005803205283250e0c43e10e8c0e00584f1079db8213983820f841df78a8efe29a8f0a6e0814a07a81e6077852215ba24613c8c2a3068c263428f0e44c802a2f586a60228dfe2918bb22e08e4e89283d22268ae229ba24a761905a25b81a2614805e00181be71088661469c11219db1e6ac88666c54f1705e81725124f0f3c2814a13c8c0e10f40f32c980f20d84f0b3bf8bd60f88b662dc8b7e0e08296139881a16d4eff20282b61ee9b822538fc93bcc59a4b145333bc9bde14c9bd13bcc53e1499bfd118defe2b79eb5115c736185877e0de830e88b84562cd84610efc1c21db83bd3b4c7a617f88253b3cbaa3b1cbf20578b221054d6335891653b0caba7764ebf1d081bd3a2cade8294e7b37883024184e6b2ec883912ec4ba0484e531048bf5382c36a0ef48cb1d088c9380cd5270d4de70be836a85e4dbb100a225364c4128164d671048db5358d16a4554d5f0fb83161f99ec933ad1663a79155266c3fe36d48372e79fd9159ca4a20d8b1a589455b2758902220a0662668566150855a712440b2c8840a7c14ca32d4a1e25c44c472018029197c3fa1974c230be9e6d304c36a7a69f9d20ece2220e4c070fd9a0120ecbd60e18839075c3fa0754c030da924a8174bff1cea0712e1cb665b94b475b3875a5fa4b0b3578c0235848cf2e49535231e09a0e648772ec9ea51eacc3e22f8875190c6f664645b312b9cd10adc81200387ba1f085b20ad96c516cc7ba5b440db1cd9d9e0b39f7d003e0e200387ba5ab400f1ee87c25b5864228e85b203687b21ee8bc200391be37b96d23c88baa4a78bf20c087aa5ac8a0289f96b51eac2aa4ec464381687ba5ae45b31ea87ba5a643af08399810aac3762c2884205d82c642c40db1ee87c25b582aa1ee96c60fe8db62fda05a2b68bc203687b21ee89ce2ea8ae62fc89d202396d25ad96ba5ab96b20c08dee28e88822108ebe4188cbe40688c67ee40db03687ba4a742ab03687ba4a782aa1ea87ba1f085b219083025a883ae5a046435a6a19259e45b31ee93b10adce925b542ab1ec808d) (ReplayFast.packedGroup 6 0x4888c2254c82fa4889856624878e42b8c01308cbaa7cd986a7da983e43e988d250cbaa1a598690d3d7d64c4909607b8baa07998562e79146488834e30898910d3c9de05d89022e79bbe44c8f3e40a979625087220d351337839131451c1e661589022ef909607b8b9e1048bf67c1a046451989238495328328f5a3c6808a60f988e23795ae32c991d451c4122fd81e6615802a39f875260f8d4681990463da93fa54c512710087ba07a97d9445cd525ae4c233848c2254c50970da837653f497b42998811c4cb762de87111eac52a02346bf2d78b7639541ef518988207b9312429953a00a9bbe54c87525ae82fa8178f5e3f0988e0238bea02295ad0abc2ae86386bd07bd09662041e724887aa079896662041e74c4946244581ee36d922276b89221ea983e02e82e607982c244999a9003c00e5f641ef07b911676b983d07bc1ee445840254c41ef451890a07b91162e9841241e92222ad8ae677b81ae4c480ba113ce223cb836682541ef4459dae60f9116100841276b9146280890a41e8ab62b99dee06b81ee4c4953248880ba0be844e25e97d626fc37a384878e26f497b377988d113c44e5f741ef2ed9bbe07ba12625e5147445841248884024c4986a267953144ec1b622089e684b41278b08d5206e8125449c08a044511724887aa62050fb023911e769a2111ead0fa518472b1ea8729440c5de20250fb43e91164409126615513354ca1725ae51272e486ca4298bb66ef953a5ae81be131873a54c91264888bfe66ca171449c02a6ef84062018c1a6fa51233f39d9d447c08e83a95312ffc3762ff511743e90964459101429d0a66245117445808d446e0ea131a25e3d651174c4852a5cc51035f590d243ed8163a7988d43cc7421cf95d9434d0a689d9891433c17206f50bb7e494e142bc2c25cc509742590a73a4988d425df36624476f0be876e817418f0639fe9423e2628ab50737a588853cac1720e643a705c87460e94e8b3a29efd329ce2e23dc3862f587d68298ca676c486f1ec81cd0b4c2d23ca9cd2565484723d886e490410741c884503dd70204180f65bd5087562959141cce9e3a595b9418c8ea06f505b13097661874f7314e88563dc503f0208c7e48f502f7259ae61419ce5408dcde6b78506724501f13f851272d500f6779cbe3fecf6e7144fcb6639b0e3db9aad142c50a06f4fc78918e593efc03206f4f331d2a0d53bfcb963bf4c6b2c3a0f5311cc6a4b24c1b06aa2323964bdf2ec8e1a3738e552dccdae43545db0da82fa43d85d92cccbbe24083763849015263c73a5a9451f1ce87e1142c50a2638b3213f851d2ccc98e72e85126b3498f145851a1409ac11a7c4d61a784c1245c53a714470f2918b311a7c05e0a140334f480321a792ae3c8973a3a497451a7cc465d243ab0b38b9a0ea9f790f8cb1a3ed403300c94d20cb88fa7cd881a2018fbe0dd881e1c8974a384a0ca1e38f5a7028fd21b984fe1409115079d73a816973100cc80600c8baa207869d00ccffa54e83e254e93ce5ce8fbe0dd81e62068ffa207874a1c88b9224590923d083a20e982ba1c3803207749172078bde23e97be19781ea2458e9226349173f291c91c3c81e24581321c141e754e8fbe207874a1c38b720799b321318fc52dcc81e263870f2ea869f2738abe04c83de0f9cb7e03443e34aa8f324ad40331c38bd600c83e20f9813213c8b72306869d3fecf2254ea1d1263d53a263974d0f6c4e66e081520f64fcb27a97293f1c78a6fb4fbf1d296ed3edcbb23e0ddea3e04a872ec8a853ebdb9a1469a593eadc9e6b4851a7324fa31409b293e2cf8a13f850e6ee4f8b697850269e4f832349ea53ddc06a849402f00b801a0654f333a492b105ac01605a4efb07a8a3121ecc6e21e4ed705ca251231c2c22c388c53b2c81e81645bb16e822e0859a4d3b0cd7237d9b5539fcec27c14e5f56f802a56c43d30f4a13126fc9be2708d4606b9da239c4e3f05c823d02cc9f64ae82ce4248f4202c4e2738b871d202dfca0c94727202873e1c99409202d3d61cb96f1178c5e248b44eb20280290e3c4ee29a84ea0e38b81332dbbe89d84e932bc36a3b948eb24588e9040ccca0404ca72b1a18130dcbb276f4b6f77897a9214c7d6214484f312804e21341f705281f52dace7e5384acb30293ed2b0c04278242a30a896a9294cbb625c4a4b3058d863b28d7d011c0823ff88c20118ca525bce2638a9e863be43b70b083b523dc2ce0b092e9236c01682048970b080ba225486f0b294190d0c77e0d09d9d20ccb9242147f70b0896d1eacfce3f943430d08fd91c6d9ee1229ce51c5ca02242a092803470f1629b81018c8da01846cf2938a4a3428c6630c46931218f711a1c20e4a6467733f91e1194ca4e292a16118dc49a4c640672db9ecd016c06612d8066017883264c8b6a2938a462948b5a6529dea650865263385b2654805a12b990618d8a5a653897e24d95a25c68486195992a64d868a191465301984ae1364067019839712c9ef5)) (q (ReplayFast.packedGroup 6 0xbf912e0ed82e617785e22a9a00a1198e721379b910bdd27e1d88e120dd872e8008f3e3f386e633e90c61b88d963d190524448b9a2bd8a623138bc23728aaa4388dea32d8e7218b8c860bd8ee90cac0ee43c832a1f683ba02c88862e68a3a5fd933248d83761cba0024318f3e36b83c63e3984d0f1cbaa2c7879e76b815e61f986627489023b4a0fe20d43bb2218baa81580ee22190f2229823308c89ee442932908cc0b25fd93320f1954d03bcfea2218b9a2ea97460b3873e08c8b2203ba056057954648b89d20da87767ec8f3e3d19e0e81090520ee847361d8a9641e8a0a7f98b7261842335d182ce22187f24ca86d6551889248b81be1c5847225e81720238f4a49e9f5a3c4987606b9f7608c91453fac0b26294fbb1dc87625a74f6b2ae86a1224c8921ae4ed32efa111370cb667b84b7321098452dbc7721dd94c527bc7621dd9509269c36a0dd9509221c0b220fc7f253846d70b186d5114c17611447fb24d9c711f3c17e48444532db83990dbc72e26943331dc87625a542ff1cf8b9a2008fea3fb8f4232f9ed68009fb20e6833a02a9f0a0cc91520db8dc20bf84510c9c32606f47670b382c64ab47170b191067a584711b5c2da1fe836a2e683a23d19ed67a845872ed9ea912fcba61c54493280a04911ccebe3ca81bd114c0ba12f42a30c099d503fc3861f383e902cd74611c872603f80b20da9fb23d08fea0a89a327d0a2963b442a35d182a202cc45202c9f8255144735d1873e03f845202c83f61fc9f923b389d211c836a53d9fb24778f3e783903670c968e1f49db23518d7a839978511cc0b211483f655140ff1149d8202cc0b211c97461cf989a0b380fe38587f255197ee1b58f6a36b8b2503fc0fe02c97461cf84720b38aea38584522e687f255197ee53d88861d790d60238f3e3d18f421e58dae79d903641490922a88b263519fe61a3986283b883e27489ee61d984622296dd11cd74602c87f255190ba0a8d4f602340ff02c8e161148b9a1fc973e55082ce1cf94f60da979e7ec8f3e3d19e0e41482a25f98f6a7948dae2a59b7e5b283be61c80fe2c9985d0a8d73e02c954253d9f925e740b302c84726268aea5d18e161fc86d65fb8b722c940b35d182ce62684721fc84ba161a0a62b1838638590261cf922e023a2960a880b21d998621248bb67d3a205161e0a637c90ae3859026161859a48b81be1c785de05c97c6753802e69744736268e1640997461148d5e8a090d21fc808e5fb82a218584712c9cbb67fd44730dd873e11c467356d8f3e3ee8fce19c40ff5ea9fe603f9841244c902276891103fc83e2c980fe28390e50c9c36a75e99b20c951476189dae6114f6775e876a3d951332bba08d0fdc3f67fb50a77838fe642949f727898451b5d22e5fb98620dd872e27d81761b5511f0f69be9413c882275904d434d0d25d887665a7510344081bd178c5e256f51170ff866543dcba6280a00d114d0f64ca84521d4910b0b69545114df4211450fb109866543ddfd611450f35fb808e15e9329434c75a1d5968d27fc9fe3144e2b3a18e2a89b50af1f59db1429c0de0af49ff27f90d9425e0a61f58ade821506b6cb9b9a1529b891c7c7d60e1871d138c9de1384c233078c21411cc167a1502b17494c1404c756404467319c85261b650131d996993dac36a2e683a28339a2d3b4c7522004de72109afd308cc263614c0303781bd2a4ca1e4424a770be836a0b18b9a43d83a1269dfca56d47f715e808d19ec1e605bc7f6605988e269867a2a4816e29d4a935ae9532605836a2c8815e2ea89d281592224339e11269d88e079981629d87f619e89a605b9531269c67a62381e660587f62698a773a59891269d8160da8baa68ca05602392221da965643c85de4bd497b17781bd0d3d88e0d3981512ec7d612e47f7079830a62387f63a59892250ce1623dd0261ae47f70c2931262395320da88f6023876a1fd48f76238e96624836a7d087521fdc7f65cc483b0e18e222ea8bca1f59e7a23d9db22ae8ac637d907a80f47a73888baa20e88f637f8d3e393479f07a901276e467b0c2988e0d3ce9e620430b079981507bc1ea27f41e707990d207b41e70798f2262041ef07981ee3c8953a25e41ef07b8e660798f2225e41ef5f581e63c881ee54c98925ae98827cd830a4478f5e3f0808a56b8bea62341ef0799bbe3c890a662241e7518834e07b8dba0799311138c1762e789023d58a91079c1ee0d38baa89d81e6615894248884e254c98925ae82fa06c879e2698f6261a8f127da867a60f44e3079985607b834e25092223888baa1d28e5a3958c5e89d87a6138836654c98920be89a661a9f6a60f8a765cc49432ea874a89d84122fd86963b4894260f986a81996ba4118f6a3799531250d89244598690d3d7d607b834e1008baa82d983e4c4894248880ba0228cda04499ca7f8988d250c1e6615975a1008ada61a89022ef89ce2af977e36283762e798923849116819992641a434f5f593120d381ee0798942) (ReplayFast.packedGroup 6 0xf8857a19e43db0a8989d03bcda203b403718b80350c5ccf60208c8a15382ff116a04e355403706f83261c580360fb86660c5a2820fb87420f680ce1fc874e4479c2e1ad82fe1289c050bfc4fe1359a8900dc71606f8bd60c98e1600d82a21db87421fc860e1d39c060d4835e6e982fe6b6817248a42ff1fc874e18382a21db874250f872e723867a0b38da500ddf920a887421db87f218384ba0bf9fee0d4835e00d42ff214a2ae6558d365f18a6a00b97561da9ad900dc7d60e18e161fc82a212e860e1db8bd642ba0a68988ac637c86e219180360bf802e85189ba30d97562e0867a1da8e4677a83191dbc5c217791b91dac1721f3472f0688bae42d472b1fc90b9132ca5e132a0651c5c2a220f457b5ce80b21cfa2510c9c2a202c8e9e4c742a33af82a22ea8326815876e4ab42a30c182a229d86790c9c0b23a5832511ccb9a2e798550f1cf0e12f43271db91c60c987da0a883b21fc8ece2748e1679d9a320da83c606f8a8a068860e1778172232899678498d21058be25ad89ae58943c727482a20da8a0206f81722329e125ad43270a8830619e808e2e683250a8c3c62ea871681582a21db94d10a8cbaa1c5a2662b682a211c8e1640983fe36d8e7e3518bf2274830619e8b9a2ea80b2023857a4be930a4c088822108a5e83e893911ccbaa899830619e899a619932e612884211c42a31c583fe1ca8e164098b3e2eaa2660ff8db60c1867a4b6808e5ed82a25f0472b5fc812e1c5c7da1da87161db87291c5c7161cb9fd6465472f1cb87160c1867a1fd91751cbd1ea1c5c7161e79a320dd872e0c1867a2e6808e1d591011e7c7161cb830619e879e7d09fd61d4902a53c92711e7c30619e87f60dd872e0c1867a2e69dfa023901220281bd1c5c7167f595051c5c30619e87164b6476b1db872a1da479b36b882d1dac76a38883061fc87da1f48ec28468e861058d7a1e98386425a11680b8e251c5c716023476b1db872a1db879e1da87ea20e879a023871646547eb1da879a023871648c47db1db97491e7df925d2479b49c883a4cb47771a686791dcdfd635a476f02c830619e873e473476b0c186791d8e29a44e8dfa023472b7e094d10bdc3be07082f63d843c317083c11c9dc1e819410b7e486b9015c056042471f2e38b391becc8a356419f310819d027c7ba02744732e684711b9c9de3d546e338b871d1b5c93621340ab2e680a9167c09a167469b7f180b119cc1e6506462f3a780b1058c04205845e31df8699053cbd205344df2c38e79027c65e02743330cc8b4511ccaf629843af7c5a29208583ad0bdd0420bd43c73a580b10eec1ae7eb432b2c48a91078c7e613740b302c867a07883072c48fb50bdc9020ca42d70b083b9037c3761ca80dd078c7f253880b219e81e22c687f211c8cea5fb8e160dd989a5d18b920f182be1d682f655185e279d8232351987624483be0708a6e618830648b82d627d45e338597ee1fc808e1fa830e75e8e823d78dda80a42f711c97ee1fc80b219e81e22c697460f182be1d6989a2e4872e0dd8e16409808e0bd82ba178a29648b88027bb81763fd98624278fde20c98450bdc6161d6872e19c82f50f1d89a02c867a38581fe2ec8cea5f483c61f79546023830e75e99e23d782ba3f09eae75c8dce376904677642333859e7637e831e2c681fe2919e268518dce08c45e30c583ee2ca44df25b8dc511cc0b219e81e22c687f238b84725518cea42e81fe023876a75e9e0e3f98dfe30082bd11cce2e2f480b219e81e22c68a460e18cea82990ae07f84572ec8af1078c7f2538845607884721fc932a55182be5fb875a1db9e0e3f98c01115c47207887261158b9255197ee1d7932a88b9745115c0b219e915a4c895425f9973e0b084565f487de5e744731fc846742e86b9078c7f253887f2078842619986b9078c7f2538989a38581e25fb90264ca87aa5d141e311980b219e8bb23858bd629183861f590963a18e820788cc237d8d85119c0b219e87e633a97d10f1c7e65f443bb41c86f9055d31e055989d0cac9d681b42ff89e9d890bdc756200836e3f98b36448425f5fc852a5d2424f0ffa05908ccb262194157023973a86497e103bc08e5f8879a5ce40b322187f202c81561028ece27480ee8a58fea2db96d2551922e06c836a4339e91055d32a02c86d655140b3055888602c9f8208c98a643c866a03ba2963ee97ee45791624ca922e0b182fe0bd423322180b27e080ee055a29629587f218398a65b4932a48b87720b1871602387c60b99ba9055c8862b683fe36d815622180b27e098a65fb9876618932a240927d055c88604bc3860ff8db62b68bca2ea8e227c18bf22ab8abe3cb97364029d7e055824e09790ca41840ef03b88862e683ba04b8b227e0815e26989d23fa89ee5fb954648b872e5d182ce7ec8f3e3d19e0e810905211c9e5104bc0ee08c80ee43c866a0ee8b9a29587da0ca97ee45791624ca922e0dd872e38487620b18af6800927e3cf8fce44486e604b82f6))) (q (q (ReplayFast.packedGroup 6 0x6868d2e68441070419085028c46e11a8c0a02846d76c39aae1539ac1155c92e6c244bf76c8e2908ec4be08e9c821519cbd12fdcaa747854e71b423b1588556714410f7b9893224a9afd015c7fa015810e359873d043c10e1b587fa2ea8e5a0158c1620b9ce638584be2e199566568b761878c6e49b8d765169dae50d8d4646289e6738878225f807a842a05a08e873d1e0c95a1fa9cdd015c6d604387fa2ea8e5a386861e73a8c6e20c9ce6512805679f94367909cde24a88be24d9ce267b82666b6405704386d61fe8baa396861e31b9cea3858e1a20c9ce6512918a0158b1e7da815e36281a26b6850a24d859a7379b522608781015d44a50d9e42737884222f893651899ee6b6a05a2c4805629e483330594e920bce1a86a94e908ed18a76b8966100857a08e935d0b4cb120b447db1f69cd9202c4b23a347db2049c051dddcda15187750fbc3ee6b6478308299ed1ddc49671741370869b51043c7fa2ea8e5a3858e2238386d6351940651f873e51e8dde3c8924e043937204d80de4d7878e8578e7104dd3b236285ce1a59189043c7fa1cf947a2ea8e5a385947e3778e225018e0e1b58d4604d86a6037808e4d7878204341371fe873e1dd8baa3968e1651f8e2250186d634393b212f8d8a360878a5129f6a3279e4204d842e1f647fb1cf947a4ce953a89d9f364d79406023912a4f4479f4d8879e3a78e9a520479f51c8e9651d419b4dd936a3a7936d043d30e83a40230088016043413701a9142066813614b47571e787551fdc34a1ae44bf76b8d8a3c38a0279884bd1f6dd1274689366be47bb7499b5e4a69c7114bc52e6d285266d0452f14b89151e7c22e0889b011c4c712683821e66847171c59b391b5c6d673b87da1e78ba6124945a3968e1651f8e6e35487ba73647eb22f87e91eeddae50d873e2598d660ad87ba493479f1f6947a1e7946d1fac5b267b47db1b59cee1cf87da51b861e2ea8e5a7308e1a51f8e6e7368812816a1d51f6c6d673a947a44d944a3a4947e385861e7769cc231b9f1a2d78bb234885964759cde24d9ad91f3ce9e51142ff32282fd1b5c6d61cf947a1e7946e2e99dae2599436493849251687ce36d88262fb8bf215e842e23798960449a111f3c41210087bb46287a7267935d124c4922ad90791e7ce9251f876b2ed9cc11cbc06a01e897d1c7ddb28918e851b5c76a1b545e30c385e11b5c6d61cb879e1c79372512873e1e9946e36484122fd85960798286209943616788421ca9a091e9c61e8ac947a3a4947e86c9dda85f9b3d1e7c73e1cb850a1c7947a1dd946e3a4947e2f49ca26ef8e162e19d961c380891ddcd9202240cb01080c91dbdb0e14f9aad1c7c73e1cb850a462944a51e8742052871e51b8baa3968f32891471f3a48afe51f9ca26ef953a50193b21c7935d1b5c6d61dac5b218746d71cb8c5a12c944a4dc8cda334889e3249e2e1b584826ab87fa71f473f1cf94211d6ce8e53846d76639a1668682a668286d633989363128d311d5d98e08a80051bec2226c39b0a1be9aad1d0c742663820e66842a70a9998d1d0c2160889a491cbc06a068872e1cf94220228d922ec947a51b9cc23a4947d1cfd47a3a78e9651b81c251f472f734861d1cac48e1209c79179d22a48b8e9248c400b6779a1a67485261798f9a3e48d2a78d80091c5c216671469b22f86991c4c22e0859b611becce619945d346293b217494211b8ccfe15c81ab06a8e220e3425309484a5060c042046a25a3b681811a6c04a310807e4228c79199cf6e81386f918bcc6635245cb046821222d892e3108ef515ed18a50d80ba49345673248cd5024c05e02441c32ea9cc106ecd1a89b41b306e932606c81c247d41bb464951606e94b913dcd0a7658f3a13d43db24083d9114c03660943eb0339b850f6cbc63c68f5a40ea0f10efc0364648176544437f2439e2a48187110dbcb1a77a88d20904333281890a82e9f4d0c9d7fe21098050a8c03605c817e47c42338959a8903dd80e35496a903bc2c611440df1ee80b3100882500dc03602c82fa0a887f208c87163858dfa06f8e821d487de429a05d02cc62e00d832e0a887f215e80b21c58e16037874e54f87e640980ed037c6de2b780fe54f40b30a880b23a5837e037967652f96965b38e1640983265a140df1fc837e1d381be15e80360cb82a20378e1608c8a8a409841e36a9501037c1be17080b23a580360a887f203d83325fa82c20db8b36037437f00d832e1fc810a1c540df1d680dd0c9c75600d830202c8b0e7d943230c8837e0fa42333a8803718b80b23a5857a0c9866600d83da1ab8dfa38591a20c982a208c867a1a6973908cc2a25ce82a2172836a1ca8c2e7748fe678396c60ef986e15987f208c466700d87161cb86661b8472f02382a27808f651b8c08e02c82a25f8912a5ce40370a8803654f46670a887d233a973a5f4877515ec73e0a8973900dc0b23a580350fbd9ee0829b5100dc62e00d83260f683ee35782a248a43ef0c981be05c82a2) (ReplayFast.packedGroup 6 0x27f8d7d01fd4e20a980020028cfe17d86023628d8253285e63268aca01f8eb68ad862e3dd880e2218552205854501fc90a2ed85f64b589c2258862e01f881611b86e264b98fe157996d11add2e68388be74844476ab9b066638c2a6bf42a700280025e4a26a0a9837f437801d0a9e26a538979218b82a50c5daae6c18ffe663423b7399ce272399ee23087760c5420f08e820e0df404f71e9d267419bc210a808688e882a013829e70e441b72d84fe6c143170079c5e6b69ce62b099ed08ec316692400b08e80662f4800a000a0224898bb638581aa1f4a2a10dfdb520849ce108ec0020028d0a08e94e24898bb6135870611a841a052920678e86a62099ed20969dea792837e294441b11a8002002823a5388c66111869e0058812106446b000800a08e94e24898bb61c18d0a11a814a4819e3a20986a63889ed21ac9e4a45b446b08e80021c184d617984ae0fb445b2439c5d06acd0a06a441b16d9e5d0c5dada0879b0108ec0020028c66538823a17d8a9e797423b000800a18b8c661fc823a3429d921ef82a720887f908ec00212c8705083c22a0839b6108cc706000413712b90dd007c71a0079c5d002c00a017800231984ae110400b08e84be0028e6604d801e00084d615382a67768e660008c663059f1a15f81bd04ddc5e7239cee67b871a0c5400b08e84be00094e21fc800a081813600784d6199801e17a8531007c71a17c400b538823a12f800231985e608c847e02284d62f7859604d800a34e8fb64168ab62ae801d08ec80a08e84b289a423b11a800212f94e21068eb216b94ca116823916bc47e33685ae204829a286988511ac4be04d42a711a81bd002d4e21fc85e628b898618a82220a98009106c4b212f80023a38233517a26a53885e604d85ce08c94c904dd4e204d9c0610694c917cc72a67445eb17c800a3e68d2a17a9c8272f9d3a1498ffd17ac5ea3fe466711a85ee3e68d2a3f284fe403423316b881208c462b6c39aae6b0998e33d8665165c75667b9ada0899ce115fc4fe3389c5272f8982677454f6c39aae6b08316663446b04d86d613f846914cdada1db9aad12fccee000446b714853e72f445b2048531106c81216b42a7179817a21941bb47f922e3a79229061d0664ca41377179c8e1539ced000c00212582ed043c8121c540cb1c4813667b407f15f99c5015e24286940431079c2d000c2ee12b80ca0bb896e0a9897a12c9c7a71f9c5e6ab851a015803611f99d2088808a1ac813217c8f9a3e59e323b7862a8889c720109b421878a726e382c26f69176000825a2309c75010c042088851a061807e227892224d9e4271c40cb0bb84ae0bb896e0a9897a032808a142876a0a9896e0bb899a043897a032841a142808a081805600d847e305876e21585f21878dd22ec8f323968f9a3e581ba7998d2a41f852231d846a0208459106c7b614240cb0bb896e25e810e2668206015847e0328741043c2ee12b873e25b897a14282a60bb808a1ac87b604385961d582321068bae3cc8e5a20f81ba2168ef9043c2ee25b82a625e850a1cf86b21ed8056043882610687ba1d58a2e48e898607a86fa12f88ca66347bb85f85e5043c81208c810d1edc08a11f87da1dacef22ec8f311cfc99a25b897a01582ee12b83ee165873d1d0c3ee77a89151cfc47e0fb873e032ddea032473f73a99ee7399ada2458c3a0109e42227903d0fbc7420fb45971da85e5043d22e48a85e64858afe1ed953a6ef9cc2023919646f8bb21348596274810d1a1db6a1409b49054cb821c2815236342a725b80565388e163968bb219e80361cf91ce5be40cb24480360a987ba17c804e3e68f963b7862a1a180ca22f9d3688f9b651a1da121a199a10a9c2a6146817e74d9b6a74a853a30a49136c19b0a66389126bf485714689de74f8eae14f90e91dbc76e21589c9277c9ca0a9851a3db9d3d272d98e3db9b0d266c4b20bb498302082fd25ec06a416413704d9ce11c5c71670144a722f89ca129473f114873d04fc13e86b454725e85466b0822672c497b74582266be496f12882ed095c25670b493b0a09c2d09ac26a70b493346d8036460457f6a2820a6ce4553154857e671492b4ec80365aa452f462803647f445f14b845d1efd58e89a87be397491773a99ee7399cde244cc3a22f804a40f47db73a99ee73b80821f685633398e6e15882fd243dcce19b9cd9234c26270b471b1c684861209a11032c08203247fb1fe9bd9232c8664ce8176179489320f8e59221d9c66a282267094867618985a3a49865213c43e10e8c0e76345831608e8120fcb6282c483b21192a520dc036493483361998063a6985920bc036601480f6ab99d20899c751fedc2a12299c51fad58e00d93711e0d822155c03651b41f72038029066c19a00d958d026c09a07d45536778546681425331f88be094454b1549d262309a09043c10e74a810e155446f152846d154c8b622e9a11152c54a6d085466d2454b1578552714446f6d69c6e1529ca911ada16)) (q (ReplayFast.packedGroup 6 0x2e99f26259951d111c3e676b8ba607aa0562599f262c8907a0fa836a00d8be6274852e60a97fe6038b060bc808e0f7901a7dc84431ab958d0f9c1ea25983e6508441b2208b062f1830e3788a3e81f43e72e981ea2c8907a7c989668159dae08e8e1614b935e50d945a0f9808e37e9f9244e837a50143e72c181b622c43c332b92a507ac1ea0f983c236d84120df43e749383c307a83c236d841205443c307a8a1e798841a07a8db6104874e07a8a1e7988a922b98aba2ab8db60ff84122e99dae06f83c20c293c64d194120b28dbe2f182fa0cf8dde37893dd0f0ce221c884427e486de82887521bc9f4e0f9844642893ea4ea83c251544474ef939e0f093c90f9e1360c5933e0d693420f99351110c72211084463a59469111c44636f8e964f644473a593da82f866227c44433a59365106c67a36d84120ff872229d83eb00d951d0f9cde22ef8a990f7ca8e39ba0410f3d24e0dfc0364bb41eb0df81ea2e98a022078bf10dfc37e0f393290f5c1be3b580310dfc37e07a8ba60f3881e06f8bf281680320b982c248b8172694896204f83e90f3c37e07a87220f1c81e06fa05a00c91ce079400f100800d0dfd24e51e81ea2e99dae1d293d22079f068168aba2af81e650da21a516918a2678bbe0b28dbe51f935e5018dde049833e0ad83020f7808e0bac6a60f941eb2e99dae2f282ea1248a02242907a2fc9e623158aae2ad8aba77b83ce0f281ea79e8d9e0f142eb0ba80364bb852e76b82ea0df80ba00d872258896fa05c88a90dfc0365ff42eb508924e0ba9dae46294361e994590bad24e462837e0549dae79894362748b120969fd638581fe305945a02381e20c085d20ba89290dfd24e462837e05480ba0969fd651694620238bbe2208a3a1378f26290437f76b9435049cdde049435b54680364d54333464803645f431754380364d243130da94f90a9cc0e3ec41234a881210a4cd524c2425b00d823b3a5947d08ccb96112420f087822a65e419f0899a45066c54a11a405700d9435013d82a00d947d000c00208c4027061931d007cc9e1638055002c04a06740031258002002804e0078026385819a33f860a2418581066c026007819a00042034dc8036466419b1d6837e06640271288025054d82600d9479043c4d25db4027116802503ac0363a7947901fd82654797b244a96f9009c0ea01f80260138e1600780020028cfe319810e3059f1a3a081521fb892a14b90827014153083852d043c00231980ea00282a6242823903ac07e009804e385801e2f480020028cfe31990da2ed894a03a8c167c68e8205482be06e845e42081fa65583d62e040eb0138e1600280024368bb6395801e2f48cfe35b89b2194838e11782bd01fc07e009804e38580020028cfe319810e3059f1a3a080ea12b829a0f394d641640eb0a380ea130410f0008c6601f802600782be0138e160028d6e0438c160a3845e03a92261b38bb60cc894d01fc04e385800a0008cfe009807e3618c963a08c1e00782be2f4815211789262ed894a395a1d6416870e0f594d5059c67a51841533858cfe4898bb613b8e56005976501fc02600782be000800a28189b20594027007804e002800200981ba35c8d7a01f85a604d83ed009c00a0138d7a35c801e000802601f87e616980930a493f60a34027002804e35e8c1635c801e2f4800233f8c6601f90467c685a61f78a4e4368a1a416869e004889a1fd401f01381f602482a6007825a0138002002815233f8cca34f953a5178025054c04e0a9800254e8092007825a34f945e78b8442161805e535828d024c01e096804e54e80920a9800a0008cfe3328d3e135802700981fa043c9ba08e4093007804e00084ae85f84d60a64027117820e46f401f096804e000800a33f810e00981520c48826397801e080835a02443130438cfe1f09f3a080cc663328442117805e0079559054c026000800a013825a0a9895e252808a29184ae2f48e1654e802a85f81527ce871611791bd009c2ee013800a0008cfe09682a62818d863258312252895e2588bd20228a460c5882639d8b821f084ae0a1814608080260e443172049e790a9c00219d8009043cbd233f8c8e3e78c5236188e226c8a0e385802a89d810e02291be2918bb213d845d096dbbe013407f33f8c66292404f000800a013807e3628f0e8ad89ba135823b77a8a52436407f013807e53887f20a9847e000800a33f8522169859a209808a2f7845a31984b212b844635d846e081825a08e85ee3e68d2a0c581be775841a13f9c526779cb20119b9d11bc5e6165923a28c89562c5888d116c4d6000404f0a984ae01344473588c31013c07e53882a611f800a000846e13586a602283ee2958bde179828e0a188120138d8a5328a06059d226117404f13583ee179828e33f852216a922613081be7759dea2488a06006803e1118d7e1918c7653887f2023933a116816617b8f9a34a9e3201384be3ff819e71c44bf6688692674404f0139b6511bcc6633f8c8e) (ReplayFast.packedGroup 6 0xd96fa02dd53a2f680b61d281d7000825e0f540b706180b60b083b604281ee07583d206f41d72c08f467b581d507bc7aa47a40b704281860ed91c602381325d28b022e4957202d9eda18982ae27e89ea5c7967a09681ee5c943b70f58bda0ef83d6061810a2f685e60ed80020fac7360a543b72e48bda1c8881e79c83660ed86a689a41eb00c81e90f5cbda87443d31d18f290f0cbda0efc74a0eec002097c74606f418754e8185042c10a385825e23d43a300d87aa5ec425f54e810b2f6810a53841d73c7808d042c18604281d6023825e0428186075808e3a4974614a8295042c3fa2f687b21979e564969e723058d8a06194ca0a583a25d2987a233810a27889da612885e21943a33a4878a3809875048c462048a2ad0dfc9d60ee418308281810cdce120cd42d32e882d10d6c48e1a640df01880dd0cfc1e60d6409b16280990ccc0627a34317122903d0c4ce321b042bb1228ac1011c48a01142975fc8e925fb41eb1ce8001008db82139943e008828504bc0364d7410b0fe886d03bc5d64dc40bb2ba9305018c06202e81ea03b84123648baa385812d03bc0ba01881ea2f28baa385874a20784ea06f8bee39f8aae0a58995018cbaa01880ba385803607a872203b9f82815810a0ae831201fc07e023431307a80ee01880ba1c88baa8158b2205783160cc83110c5c0ee0189f820fa431307a882e01842bb2918b2205789d22eaa05600d8bca37e9a327d09e765898752351887e26b8c9a28a81b236188d63308b520d982ba0c48b9e0e88f3e78390363829d6a545431347c95127169801042c03619e810a0da84523b996f9042c03654883be11240ef2ea806202e81ea1c880ee79f810a798a05a28483fe1ae8e1600d9f927d09e761d48d460c4833e2e7837e88b94fa0c58726545433f00d92e66028c6a544431300d96f9042cbaa79f867a0f0810a5e286ba0cf9f927d087520f48dbe00d9a2e43583110f4c03653385764a943c344586b903bc06200d80ba07a87220f48416816a10619e875203b810a15d83c10f4c94202e43330da9f9214b8332023979628a8f3e0b29e0e7e389290cccb220da803614b86825e5980e3cf9f6a2129dc22229e0e2d68d7a06b962624a8e0a1e4808d03bc33200d9512105926603b83162c79a010e6d10602342eb0da9fb266c8e09042c0365488a764bc406302e81ea385806204284123648baa04bdbbe39f86962498e4e3cd8d86302a1e9042d42204280ba01881ea04b8baa81586b904bcbaa79fa0564459a324f4935e512940649394364ec837a0be812e0bd9e622849459042c0ba0188baa815810904bd24e0549a36518406306f812e0ba881e8168062463412f04b82ea3c8881e8168baa82d978a1fc86720e6924d0bac52e508812e05e81ea02e874e2ea8ca63b389d27e487220ba83d20f593a22008ff282793b10f5c17a1f482ca76c8d467a094590f4c0ba1d381ea2ea8ca64d743c71d799f10eec8422bb888213242eb17791890b2c7d2497425b5c3a1925ed423b00d982908ccaee08c412f07a944902ec1ea1c8823a04b82ca02e8e521048d92079847228e825a2ea874a811869606f89d200c817e0b383ba21097aa415905e40c8f5277382ea86143bb613983a5ee8bc22408376384a0ae2d542eb0dd89a62b697cd096c1ea04b986102ec2ca02e825a3b29221096c1ea04b80ba48682ca08e87222ea874a3c8881e82d91ee06f917a096920d0b2c15204bc23a1c883c62ea823a00d81ea0baa05604b867a81683fe6018b9e00d87224bb951e2c382ca5be412f0ba823a00d81ea20b982a2e68a3a2ea9e7e815803607a92ee0c980aa41296fa7f7951e2b6812e106433f29580360b188390bac0ba14b425b0dd82590b2c2c2304425b21082c602a9de2168423b51e823a07a87223c8881e7c193d28168ae60798dbe512833e493423b08e942102ec25a3b2825a3c8825a0ba806207981ea08182e620781a206f803232082ce69440633c881ea51382062ea881e81193d2068939607992520b9a0b632082ca50e80ba210997e0189a6d0bac25a3c8825a07a87220ba874a2ea881e7c1a04606f81e682d8ae6274803205e8b960e6924e7de83aa4158b4e0dd9032311893d0e6c03236f87220cfc2ca43b42eb09681ea1c898560f581ea615825a2ea93d2207a0b636f9246514942e0b28bc2377833e0c082fa4f9934e0ba9e71096c152096982a096839a2c887227e0815e50883ba111951e0da97960f48f4a3c48b2205789d258897fe0238e3e11043bb09683b9112d4ce8948359111ca0a5478682603439b0e6874d106d7b22cc980d0eec1ea601439b05483e64bb83e607a87222ea9622601817a5088b0e5be82c222a88c60e680ba5478f3e3d197fe40d9ed67da8f1e469980e0238aa20ee9f590f9c25a05441eb0f981ea25981510f9c1ea2c8907a2e98be627489668159dae0f98036111844a0da8e1614b97fe603845a06d9f92106808d116c52e5ff980e1d897b1112c3e600d81ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2c80d202780da60d95aa0308cda61d8cb2684827e811409f06f809e1ce8d92079803200885fe02880b203482c63948b9a18080da60d987a61d95aa5f28cb22ea8dde7b48dae03940db0278d92079803200885fe02880b203482c639486020368d5261295c26298cb2359904e61940db5ab96d25568cb2359904e5ac40d30a4932d02cce5200885fe0288d8a027860233681be3648412018a046359886a09c827e7119c3e6739a9e22f817e60c40a31048fd5027c4123f58d66394947e00885fe36481e64ec947a50d944a0369459008c0220279482364808a00c925607980620b993da82f8dbe02884366f240a3008809e4f68d9200c8d6a01881be1cc940e1e8830d027c022364808a4dc8e5200882de1048d920228cda70580220b78d9202281e628e841200c81be16f93b251e924e75794360278dde030935e0bea0462748a120f54023364808a0798412018803206f9f068118d660c38b1e33689d221a875200880a20b680b216f82b6549952a337886102cc06236481e600c84123599f062c7808a336a046284886a00880a20b181be02c80d281492ce6ed40d307982c606f817e03481931d182d502cd862611987605f80c208c40a30fa9329008c0620c3875236484127c18b1e359a046284808a079803206f92820b182da0fc8dba02780b20ad802202895a6570959e5ea904a3f390360cd855a55f40db354837d034dba60b89ad900cc6b200c937207580da2f6803202d80d289a40db00c8f22075936e89a953a034df360239bbe89d80d2521955e44a9555034c02a1d4a27656081be1d1861613186da3f69a1e83a949500cc1d603480323c883ba07d9339034c81a00cc40606f86aa096872201881de20180d200c874a390802a06480da29f82420d589560a640db4ce81e603691ce6264193305933a101819225a81ce09083fa07980da473979e0ef97e1034c25a0c681de11f8bb678b883e034431b11f84d9096c25a11f84060e0891a21342df11f989651e425b11f825901dc2de0b9807621d41df11a81be20781de05a80721d2991a03341df0c6808a0779dea2a1431b0779dea4b38a8611a84da4b3881a0779dea11581be079831a1d283810c6c31a3ea840a2968fad0c6c5021438319077c81e11a874a06f81de033446f140850e662446b1d2881e11a845621e81be206839323a81df10d8496022976600680168789e2a89181de3918fb60e48f2d0aec8be0ae446b1158fbe11a874a201802a2069dea01881be2a1933a02281e60b38382136845911ac74a01c881e11581be05a81a6646881a23a416b05a83e223644637359af613f9ca5116cf8a6e844571c18e42392808a7759595114cf1633c444b0189e89111dc4a1469aa5102c0d66b142d710284464ab82d653481ea5ce806206f84028168dba5bb93d20b98f4e1ce9b79111c2d653481ea7e097390b5c40a0b581ea0c197390b5d3d206f836a0b592ae11191c605c85da5cc44474f481be07a973a364841239497323d38db65c38af65c7884205f90b10b5c1ea3c897390abc1ea5ce82d65be8f220b596fa7cd88f907ac40a0ab96ee06f8bda07a93d10abc2d60ab96f9102d6fa0b5c0364f4425b1c1843a01a8509075c3e207580da4f441d71029739042cbaa7da40271aa9f362f680260429339009c1be2f681d600080327cd933a00982d607f41d70759f362f68259075c1d62f69f364ce41d71d29f362f681d5110d4061cc93d10efc3be62842432eb82410a4c2924a743a32eaa04682d8a29096d33a874825a0e8441b2e69f7a0b39de5061c1864c743fb07f953d0fcd48e5228cde41394910fad3024be8cb24b443d757e94590f0ce9244a97490efce1237b85e10a5c2965f843a31cd97e102cc0621ec80b10c3c41220942eb7c6a0a1036c2ea0f080d90bac0da0abe2760f540db0798aea02d82ae3859d62036802a1d495060ba975e5bb830e36f952d0bac02a1d48e1675896f25d882ce0c3825e1e540db0ab8e1675881e602d82ea02383a283a877e6ef8f5a3d78f423f48fc2036974659e8bea1ac95710e8d4d249d95450bac2ae3859d62079876602382ea83a830e1df8f5e1e59ed61cd97462b892ad0bac0b6534852a49c42af0a581e60dd82ae5d287363b998a50abc2ae0dd8a3a2e48bba384878e3a4974609682ce56d82ea1e58f3e3d081ae2a99112405909239c88fe4ae8d4626289d227198750abc0b607fd4da55240b702d8bd608e82ae0e187d638b83a22918b1a808a0a607f8e6a11543a30e8810a00d867a60996fa7de905e3d483be58843a308e80b60ab810a2f6a28206e423b0e8810a08e43a304280363a498250abc2ae04283a10efc2ce0f443b717196a90e8c0365ec42af2f6810a1b2874e4678001042d53a042425b0fa83d5042c0b61ac810907bc7465bb410b02d81be0428bda20180021d183d5042c3f22df8b6603440b70ab81ee2f6810a02d84260ed825a3a283a10edc2ae2f6810a02d90f90abcbda02d94e1096c0b60f341ef) (ReplayFast.packedGroup 6 0xa694e206e814e0eb423328d89aa0a1420f16e820d036ce425d98b662de872e31b82320db8f3607780621d386f203694e103cc8a203c42335d98b662de872e07782b210d84961ae82323e08abe3da97662d98b7a1cb81de22b42335d98b662de872e077823108fc4fe0359cc671580f667a423b10d847e5d9805e77a887a05d99fa73d9c6273e808280d8c4222f816108ccdae1d3838608c418b6899d4675280f6721417777a9ade6ba8c4a5d9805e662a1e2697803e10d847e0b584b21259ae66aa88be020817642f90c24018ee206241231f5812102dd1fa02d918508cc72203a804e04994221f8951d024ca26024421f3e9a229084c21e084998905bc21a05b419f693822e06741b706d80e5082cfa61b741ff257910d07dcab22b4836107ac0ea50741e701894e1078c06210741b73a78151007da2a37e801e38940eb03a806215541af77a897d007c31e1a886ae00741873e98e8105dcc3a31f848a32e416f16e9a4e0829ae1055c3120e3407301c81bd04ccfaa73f850e6bb40c372284621439ad500ec03a030807a25c40f731088be0c5404f0139272009932e0f3975a061404f009932e0ab804e02388364bb81be89d9bbe00a92da4a787521cc8616446404f009932e7cd83cd009ce66008c02601380222f69339009c1be064804e0088bda000804e00881ea08e80260238bda1d281fe0a583420f08e12629404f0f9804e6098e9202ac02203980aa03d804e05b94220ec82060188ece27481326018a0260383de3cf904a055844a1878e2225597b206f97122ff8b9a049415708183b276b97fe055812681683e2105415736b94222e68aee29982ce0b5413308180f60ec8ece2748baa013816e508836a01881762e7815636b81ae0498a3a06d8d263968e0e0f6980e28281325ff41b705d89d213889467e2980d06bc3b2508836a36b83e208183ce105837206b415708183b23b394220da8062112861e3888d265ec84e26038a0a5ff81560f384160aa81af8168125055c15250881768a98156049413383482d503dc04e05b942254780f643380625088baa7e083ce06b82c62e6839e04c8f4506bca560d983765ec8e223958e5a36b8c5e0ce905e196839a1f1863904cd42205490527de82d503dc30604940ab00880e604c852e013816e02a951e093812502aca3a2f0816e508951e0ff8ada84a8db660397fe0c9980622081527e0837e0f380f602a88a641284de023416f3a5815104cc04e14b830604981522ea8e9681594224bb9fde0b5412705b9461044cb861e68dc1008c0e6003c1ae003802204481320498baa068806206f845204c82d60b09a6607d82e506bc00e06481bd04cc40e06f819206884520189a89049c02204481a206f845200380624cb91764c081320798baa04992721008dba82d92da4be886a1ce8de5049d30206f836a049930a04292fa1d9913104cd30245d81be2e8a05a79884022749272049930a7da92fa04c9e0e84c808e1a982d104cc36a2e781be3c18f3e08f83a604c9281049c6e6138868206d8f061459f75044c00e008896676b81124cb91764be932a2c181262c49e6241e89ce274930a49c836a0bc83de023901a1a99f724a04127003896619e81be008811245d81724ca81264c28a02811840249c836a055c41a0b5412700381be0648022259811245d9dae4be89e60038b9a06f81724cb81264b68dba49c836a0f79f49049c00e06f8022259811245d81724ca83760ea82d5044ddae00381be04481260b582fa05c82c21d183d22318f462689845049c1be003811205c9dae25982d60b087460f48f4641481262c489ce2259525049c1be0b58746018867a0b99f7a6de84025514113003802206f923248b8112465840236ea05a47a867a0dd873a3b982d5044d22e3779dae4828b0606f82fa0b582c21d19fde4698c120798f262cb8b125cb907a48740df0b082d5003c022462947e018947a3c8815676b857a06b84022738dba816a04650181264ec82b600380de15b808a237989604499e668886d268441af76b94363c8857a4938b0e2ea8dde462935e0be899e516907a280890a2ad89c226f81ae1139405055cf2249381564d782fa5128f224938baa51e81e207dcb123e041e31fc830a68d82d5055c02206881be114944a2ea87f2018840236ea05a82d83a2501830a50d886a44988424ec8c1a3c240e706f82d651b87460008782201878206f82d651b874600a80021d280e61ac86a605541272808a16516812650d41d714d824901cc4a202281321a99e1a0c1800201c81f64168bb200581d601a81e21939b9a1419a5d07de1e2775861d01cc30600084fa144905a2ec801601a807207581e21939a59078c1e26b584fa6af41e3144850672241cf073851213e9985075de3a3f141cf6628506676418f0bb80e71d2881e20681be1c184da0e088e9036cc160ba40d330581e1030cc1606340b33058dfd028cc16851409f3059e6500ecc1600e4023104806200c802217f86020288e52)) (q (ReplayFast.packedGroup 6 0x489801e06f87023938bb201880ba082401f47583960079a960638151007c6ee0079d5605a84ee0d48075007c1be77a86ee01880ea0568106007884e061a0227e4a0a28988d164a88aba3e98a820788422035810203e828e274809102ec2d61c8803605f98564739809024c2d6018872203082be1e0834e508951e02e91ce043401f04180ea05681be77a86fe1bd86ee0188186808a0a289880b20b292a215c80c2316817a23980920074187018883205f879d041c7021bb806204140eb1c086ee01880ea041c1867db40eb01884660b586f64758e6277a8a861bf86ee01881061e7a022828801e34592a23e9810207a84a2001823a2e289d22be868e4248cbe03a9416509909a19c41071bd86ee04186b6125816600d82d61c882ce4739a6269a9a5619b976d041c0361bd82d60e5823e39886ee0189f921ab8caa041884e0b381d265f848e09041d315c8211035c6ee17e8022808a0a20359e1e2b58df60a081d2344427f128860909cc95a01b8621083c0622ea820d020c0622ea8081003c18a003425b2888a1e21c425339290c9061cc665388d3a3858185093c1f66d185066d4414f053901e40b424b092824e14485066f8424f2fe9c05092cb4a6a141eb01881e903fc2ce19e4077018841e0c8807603f401f1b1801e1ad42436b59aee1959a5d08fdaf269d86566c940772af807503ec0fa36c423b03a941108cca4687741572b18155001c28e00180ea47f40ef00d80ed03dc68a12580f5084e022008420b0309421055c6ee1bd86fe05541af76c8e8202dccfe3e94027082802602d91867e081ad009c0b62c480264808212301804d084c2127f591d1084c32e19a86b906bd22206e804e0cc8dae0ce904a7839fce4749a327e49fd646d91e61e19191067c1ae067417b0a88179083ce5a388a24505ed18605e9415082c026480418b01ca17e2e98bee2aea05a0228db60189e7a6ef860606241f76919a4a13e9a41070dcde67b9ce630a9c5d049c036049412b01881c1049d51e01382da04940531048001002c82a014800a04a9001075c49e50041b763098f619598d5033c4d604f80ce64841af40884fe1449cad067d02213e9ac5053daca0539b05063ce066a8418b209842e0634073077818e008a27601c402b00a802105dc5c247f40f329a80f206b416f3419f121af411f29a870a04741632ea8f2e057414f13e9ae5047ca6a88c8f3a13940f710e843e0068ea903cde5e00584c1007c7ca00740db1218f71035c032607404b01280f5030c7f206d40830278e59001c0c20018082084999d030c16e067408308385ba001403f07d843612c849603c8e42036847e5d9805e00f801621ea1e231b8e3a391823e05880c26ee9c6210a808219086ee7359cf219b829e08e408307d823e018808242e9e49030c11e21e8e4231ba1e25d9801600f805e10d847e03680f212584b207d8e3a391823e058817677a806214380c20209c967129c927929f9203d81721e740c30478c6e878887a5d9801600f805e10d847e0368e4203c849612c81f638e8e4608f816277a86421bb80d6030820a0b540d7642990e6eb9b8a6ed8312092852213b40c331ba1e221e9766005803e017843611f80da39080f212584b207d8e3a391823e05880d605380c1035c036047887a3908c6e8789766005803e017843611f80da03c849612c81f638e8e4608f816205d9dea018814e1cb80d624d87ce129414f31b814d047cc6e878887a5d9801600f805e10d847e0368e4203c849612c81f638e8e4608f816267e846e047814e676416377a82d608c86421bb818a075851a0538161075da2609399b5062ddea08c86ee0758242088818a09485360968ffe3ab8f921ff85ed096c2d60939bcd094c2d66e5824f1ff820b2118fb608286b9090db126c69ab66c88c4222f8c7e14d8475075c2420758b82053c14e00841d714698ee63998c607598dd090c51a63898ca63a81d663c423f3918e3a03697660058eee02084f278a8c263cb8fb6875416362a98ae2e0411f62e98b62e040d7658995d030d96665a8b81020c1f610d84b21258e4211f9766017803e77a887a08c817603080d6020850e1118c4a24d9c9609499d9020ce4277a887a05d80d620a843210d84b2125847e5d9805e00f82d6878845a72699fa7189cfa0a7811e22f808231f8c4208e8eba058861a3ff84ce41b423308c851a13f823e08899e908cc2326b399966c69ab66c8852622f8c4231f847508cc502111840a6b29986092908203d420b2aea1f107dce4221e881e3918f320e4414f3479e2a0828a6903ccc6e0f8a1de03c835e10d86b212c80da5d9805e005801277a806231b8e3a39183e23cd8dd63078d9a05381f62f3834a2e089b62da41f72268d4e0d2414f23b88f22228ace2e0891e28680621d3842282994e103cc4361ac84b239080da5d9805e77a887a878981a07da10e38e8e460f88b823cd80f21d3805e0059dea018814e2d0805e018a1ee0a180228a086de535414f2478232) (ReplayFast.packedGroup 6 0x4a83323178121030c07e01288ba031402b03082d600780020979421000c02a008818a1eb8001049ce362e0412338b81ad001c006066411b0018891044c006092410f001814d042c0060704107001819d032c0060324103001905903fc0060fb40fb001850903dc00611740ef001913d03ac00686a40e70019aad037c00663640db0019975035c00639540d30019af9033c0066d740c70019cdd02ec00665c40b30018e59029c00673b40a30019b0d025c00665540930019cd9022c00662f40870019ce5020c006717407f0019ce101dc0066c04073001998d019c006683406300199d1014c0066b6404b00199ed011c0066d9404300199dd000c006000804250181ee06f4043001800206f87321ce93d100cce16008402f339853e0bf400f0019cc2008400b0018032685804273a800e0889b0a0859b6a01a800a849400f0018032685800e12c84960129c7d003c00e00b800a080403300384ae00c4043128800e00cc7ea00bc02e0018032685847e36c40330019cea11f848e7bd9d3500bc47e002800e184400b001802e01180060109a1600b807200c89d20a2805209f8006274800a00c9b0a00b80726da85fa78b9d2a25d892e22e958600d8181010c006010802d002c00600b800a0109a15002c0060029d3612a802d002c00611f80726da802e1229c7e15a800a72e404724e9d31002c00678b84364b39d2a7509bc6296800a0a780f67424033001826a00bc00673a803271f802e120848668584b674d402f00180726da802e74f92e23de8f020219cea150820601180626c2811a072899274c84b201d806668540770818049018c0063df8fe201c9b6a73a802e74f854270b826e74c80222648e662c240470019cea01c9b6a00b9d3e4b88eae3e4820615085ee32280ee3e14033001806201d8046567856674d807e685809600c87e901fc00622f9e2e74a4047001804601c9b6a73a802e74f849e1269d36685828e0d69d2a01e8c72096800101dc062125800601c802e6449b6a74f95aa264807674c4063001847e73a80621599d361239a1602585b200c9d423818151018c00600b8072644806201dca220004063001802e74f80726da9d32264800e603805f00d9459011c00673a804674d8062123805d018c00600b804674d80726da9cea74f806201d9a160d69d2a1259e2d01dc006099849a74c959e78b88b674a4063001802e0119d3674f9cea01c9b6a644849678b95aa74a89920d69d320999a15011cc5a324806100bc00600b9c7e32780463168063001808200040470019d3673a802e71f80620119a16123800e12587e9011c006327826218d858e142402f0e5800670b800674d802e6859cea01c9b6a081827a0989d326c280da00d85ca1929d2900bc00673a80726da86923de8f023b8848614e808608180a670b80466c2828e046a25a0ae80c6071889e74a832e0ec9e42287802d011c00601c9b6a1a48f7e41d848631f853a081826e74c80462309bc632e8c3e8789d4101cc00601c9cea0188246142800e4a88006008814a74f871e164892a167853e71f40730018255019c27a70b40630019c2d017c8d2685404b0019d360129dea74a404309d9c2d00bc006010800f001800e00040270018baa730805e6808e161128c5e00b834600984161ab803601f402700d802603483b5017c0362c48b220c2805e385844a36b80365ec898e013405f001802e38b8baa1129cc2815908e31781ae1d48306049402f0178e2e2f4806200b8422033a28a86b402f001802e12e88525f18d35018c0064238006017842206e81720649a89017c0060178e2e2c883f62ea844a0579cc231780b243f80061128baa7308c5e08c800605789d22ea9cc200d8bd2018810a41e830605e816e19e8b825ff81126014063001803618381b207e81aa07d824e05c817624c405f0018e2e2f4805e01883b21058baa1128ece8469f0639fa1067308c5e2ab811e436860e2588249018c006017803638b9f92112908e36b841649994de81683027f4833d017c00600d8426048951e01380e60be836a06e81722e48b02037839e81890aa3d1821a866405b2ec8f2e3e0403f00186866d4401f0018001006c61e001c022024800606f803e00684c201c8705006ce16024800606f803e7db81dd001c1be0018092018803e7d880c2508867a054809200f801e0b5872236fa25205680b9001c006808877a79e40071d38c662f487d21f586f20018066094821d001cbd239081be38584c200680767ae87061259dea7758a860178c66135809200782d601890da02894d600181fe01681b60af808a13f906901dd7c601d86ea79e40bb3ea813213f8fa1024c81a008874e7e484a21ad408b0b58062024407301c847a022401f00781bd01dd7c618f8e81007c07603580ba206801d02ec07603a80d61bb857276c80b903ac0d639180ba1c086ee2f481563a040bb02e81e5035c74e02ec81a01dc03e01d409303080fe508407701d801e1d340772018029007c106))) (q (q (ReplayFast.packedGroup 5 0x1c036009400300d8026002803e000806e25a8c6218c81a604e81422b2809e01640030078bca000803e002806a31980062588a222b28d42069805600b809e0a980127564007002803e5178bda001803a331804303a80a900ec00600f815e2c78c51000c01e002804206880020308155000c03a17781760008021010c03e43f800900fc03e010800a01481d6013804a0154043011803608d800900fc00a01481d6011803600e804219f895a09c803e0858061014c00a01a8036068813e849800a011895a00e892203d8eb20028042042404b002804600d81a2285801d011c03600e800a3dd80c9002c036002402f2ea801d004c08a02e88be036400b00e80fe002801e2f68012342814a4a8a17613c942a02a401300e80fe0118066002804a014895e252801e2f28a02044802e04981460f281f200484c100bc01e2f6833202a400b00e80fe03e92a2002804a0118066014801e2f28a1643d8ba6015809a02f80ae017802e164811d00bc07208880a20348e6e00b40730298562024404b00e80fe01280fa052820e00740670258222037404b3198d423408ea60079dea1128ca287540470128072177817205d4043081800601181a2258800a140813e0104063002850287d8041011c2063dd801e0858206033804622f805676b81a1013c04a0138085017c06202082220394053017806601f8226014406708b822201d405f012806608a8071013c8be031400723b8006015403b063803700a80222ea8152053a05602d8752038802202d808e1f7818a1f28baa79f8056815804e05380ee0cc8dae00e817e00d94060de81160bd8f5a0178cbe2848efe798816502dc12a0cc8c5e79e80b680840e301380ee05d8c6a0b5408f2eaa056060403b008802a05380ee00e812e02380e20549296013832a05990a20b5412f00e802200a814e03b9296013812e059833268c81be36b818a04c8036170940611083c504cc176147813104bc32a00a40ef04b816d00ec02a00e832a059403b0088e2e00a8a56048812a0cc80ee34e803a3758c22087403b2428a1e0768e2e2e98bd22a48aae3cb9f9a0e28039017c05e05e417f512803605f40271288185000c002009418f000852d062c00224a40e300080e1061c002184418300086b905fc002601417b000980d05dc002508416f000951d05ac0023b1415b04e8195055ddae01541530008151053c14e00a40eb38580ea333414f7e083061dc413300097b1015c05600097fd048c7d2) (ReplayFast.packedGroup 2 0x46801678e812202a40030008006007802a040807a32880fa319800a3508ea6387a1d60354003001801e00a8bda00081ce03e8d3a76b8056008801204188be010810d008c02a00d800a008814e05a401f00a806a00d800a00c80b20688962254815a05840133188956350400b2ea8029)) (ReplayFast.packedGroup 1 0x6f800600085b2006400704d800300d800204f80020028006489800d001c00200a8bda00280f277a8102))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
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
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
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
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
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
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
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
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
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
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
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
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2552:=zu 49 1 [48,51,17] (by decide)
  have Z2555:=zu 49 1 [48,53,17] (by decide)
  have Z2557:=zu 49 1 [48,57,17] (by decide)
  have Z2558:=zu 49 1 [48,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  intro h16 h56 h64 h78 h82 h86 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u18 := (R u82 (m.sepC 17 (by decide)) 82)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u81 := (R u113 (R u82 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 82) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25956 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z813,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z813,Z813⟩,⟨(R (R Z1646 u16 16) u28 28),(zp true [31,37,38] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 59 5 (by decide)),Z187,Z187⟩,⟨Z1099,(zp true [14,28,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk45.1.1.2.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z352,(zp true [7,31,62] [] 0 0 (by decide)),Z352,Z352⟩,⟨Z1244,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1244,Z1244⟩,⟨Z2077,(zp false [3,24,39] [] 0 0 (by decide)),Z2077,Z2077⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1501,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1501,Z1501⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,29,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨Z1742,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1158,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨Z1967,(zp false [20,33] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [29,53,57] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z380,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z380,Z380⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,6,20] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1533,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1533,Z1533⟩,⟨bk45.1.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z995,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z995,Z995⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z269,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z269,Z269⟩,⟨Z1183,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1183,Z1183⟩,⟨Z1995,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1995,Z1995⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨Z399,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z399,Z399⟩,⟨(R Z1385 u28 28),(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2205,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1585,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 51 4 (by decide)),Z161,Z161⟩,⟨Z1042,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1856,(zp false [5,9] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2654 u56 56),(zp false [20,33,53] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z320,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z320,Z320⟩,⟨Z1203,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1203,Z1203⟩,⟨Z2044,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨Z471,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z471,Z471⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [22,41,62] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z823,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R u92 Z1657 92),(zp true [31,41,47] [] 0 0 (by decide)),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z192,(zb 62 0 (by decide)),Z192,Z192⟩,⟨Z1109,(zp true [14,31,37] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk109.1.1.2.1.2,(R (zp false [15,20] [40] 0 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z357,(zp true [7,37,47] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R (R Z1253 u86 86) u120 120),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2084,(zp false [3,29,51] [] 0 0 (by decide)),Z2084,Z2084⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1515,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1515,Z1515⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z957,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1755,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [28,55] [16] 0 0 (by decide)) u56 56) u120 120),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1162,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1162,Z1162⟩,⟨Z1979,(zp false [20,57] [40] 1 0 (by decide)),Z1979,Z1979⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z384,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z384,Z384⟩,⟨Z1314,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u92 Z603 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1572,(zp true [26,28,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u82 Z1016 82),(zp true [14,19,38] [] 0 0 (by decide)),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z286,(zp true [7,14,31] [] 0 0 (by decide)),Z286,Z286⟩,⟨Z1188,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z2006,(zp false [3,5,39] [] 0 0 (by decide)),Z2006,Z2006⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z403,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z403,Z403⟩,⟨(R u92 Z1391 92),(zp true [22,26,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z665 u78 78),(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1589,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,18,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 53 2 (by decide)),Z166,Z166⟩,⟨Z1056,(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1056,Z1056⟩,⟨Z1863,(zp false [5,23] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [23,24,30] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z330,(zp true [7,26,31] [] 0 0 (by decide)),Z330,Z330⟩,⟨Z1209,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1209,Z1209⟩,⟨Z2049,(zp false [3,18,29] [] 0 0 (by decide)),Z2049,Z2049⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z484,(zp true [11,28,41] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1468,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1468,Z1468⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 2 3 (by decide))⟩,⟨⟨Z761,(R (R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u90 90) u120 120),Z761,Z761⟩,⟨Z1613,(zp true [28,41,47] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z827 u78 78),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u92 Z1668 92),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 62 5 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1148,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z1943,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨Z2731,(zp false [29,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z365,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨Z1266,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1266,Z1266⟩,⟨Z2093,(zp false [3,30,51] [] 0 0 (by decide)),Z2093,Z2093⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1519,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1519,Z1519⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,51,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z962,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z962,Z962⟩,⟨Z1772,(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z251,(R (R (R (zp true [55,59] [32] 0 0 (by decide)) u56 56) u120 120) u124 124),Z251,Z251⟩,⟨Z1166,(zp true [19,22,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1985,(zp false [23,33] [46] 0 1 (by decide)),Z1985,Z1985⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z390,(zp true [11,14,28] [] 0 0 (by decide)),Z390,Z390⟩,⟨(R Z1330 u28 28),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2177,(zp false [5,9,24] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z613,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z613,Z613⟩,⟨Z1576,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨bk109.2.1.1.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 10 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u92 (R u82 Z1026 82) 92),(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),(R u92 (R u82 Z1026 82) 92),(R u92 (R u82 Z1026 82) 92)⟩,⟨Z1838,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1838,Z1838⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,24,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1193,(zp true [19,37,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2021,(zp false [3,6,29] [] 0 0 (by decide)),Z2021,Z2021⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z429,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z429,Z429⟩,⟨Z1412,(zp true [22,28,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1599,(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1599,Z1599⟩,⟨bk109.2.2.1.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 57 0 (by decide)),Z176,Z176⟩,⟨Z1083,(zp true [14,26,35] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1882,(zp false [5,30] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2681,(zp false [23,29,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z335,(zp true [7,26,62] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1218,(R (R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u90 90) u120 120),Z1218,Z1218⟩,⟨Z2054,(zp false [3,20,39] [] 0 0 (by decide)),Z2054,Z2054⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z507 u78 78),(zp true [11,28,62] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1489,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2241 107),(zp false [5,23,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z774,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1617,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1617,Z1617⟩,⟨Z2479,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z218,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z218,Z218⟩,⟨Z1152,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z1959,(zp false [20,23] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2757 u56 56),(zp false [29,39,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1279,Z1279⟩,⟨(R Z2100 u120 120),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1524,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1524,Z1524⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.2.1.2.2 82),(zb 42 5 (by decide)),(R u82 bk65.1.2.2.1.2.2 82),(R u82 bk65.1.2.2.1.2.2 82)⟩,⟨(R Z985 u81 81),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1780,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨(R u113 (R u82 Z2558 82) 113),(zp false [18,29,33] [] 0 0 (by decide)),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z261,(zp true [7,11,41] [] 0 0 (by decide)),Z261,Z261⟩,⟨Z1178,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1178,Z1178⟩,⟨Z1991,(zp false [29,33] [40] 1 0 (by decide)),Z1991,Z1991⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z395,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z395,Z395⟩,⟨(R Z1381 u28 28),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,(zp false [5,9,39] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1581,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 48 4 (by decide)),Z152,Z152⟩,⟨(R u92 (R u82 Z1030 82) 92),(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u92 (R u82 Z1030 82) 92),(R u92 (R u82 Z1030 82) 92)⟩,⟨Z1847,(zp false [3,20] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨Z2648,(zp false [20,29,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z308,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z308,Z308⟩,⟨Z1198,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1198,Z1198⟩,⟨Z2032,(zp false [3,9,39] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1456 92),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z724,Z724⟩,⟨Z1604,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [9,23,39] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 59 2 (by decide)),Z182,Z182⟩,⟨(R (R Z1093 u81 81) u86 86),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z1887,(zp false [5,51] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.1.2.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z348,(zp true [7,31,37] [] 0 0 (by decide)),Z348,Z348⟩,⟨(R Z1227 u56 56),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2062,(zp false [3,23,39] [] 0 0 (by decide)),Z2062,Z2062⟩,bk107.2.2.2.1.1⟩,⟨⟨Z512,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z512,Z512⟩,⟨Z1495,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z1495,Z1495⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,24,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 5 1 (by decide))⟩,⟨⟨Z809,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z809,Z809⟩,⟨Z1625,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1625,Z1625⟩,⟨(R Z2485 u128 128),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 33 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z820,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z820,Z820⟩,⟨(R u92 Z1652 92),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2505 49),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,(m.conC 0 (by decide)),Z188,Z188⟩,⟨Z1103,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1103,Z1103⟩,⟨bk45.1.1.2.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z353,(zp true [7,35,41] [] 0 0 (by decide)),Z353,Z353⟩,⟨(R Z1248 u86 86),(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2079,(zp false [3,29,30] [] 0 0 (by decide)),Z2079,Z2079⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1503,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1503,Z1503⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R (R u82 (R Z934 u81 81) 82) u86 86) u90 90),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R (R (R u82 (R Z934 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z934 u81 81) 82) u86 86) u90 90)⟩,⟨Z1746,(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1746,Z1746⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1159,(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1159,Z1159⟩,⟨Z1969,(zp false [20,39] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2787,(zp false [30,33,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z381,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z381,Z381⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,6,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1536,(R (R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120) u124 124),Z1536,Z1536⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z996,(zp true [14,19,22] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1807,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1807,Z1807⟩,⟨bk49.2.1.1.1.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z270,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z270,Z270⟩,⟨Z1184,(zp true [19,31,37] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1996,(zp false [3,5,20] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z400,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z400,Z400⟩,⟨(R u92 Z1387 92),(zp true [22,26,47] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2206,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1586,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨Z2329,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 51 5 (by decide)),Z162,Z162⟩,⟨Z1044,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1858,(zp false [5,18] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2664,(zp false [20,51,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z321,(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z321,Z321⟩,⟨Z1204,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1204,Z1204⟩,⟨Z2046,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(R (zl 57 0 [56,59,61,49,41] (by decide)) u62 62)⟩,⟨⟨Z472,(zp true [11,26,62] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 9 (by decide))⟩,⟨⟨Z750,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90),Z750,Z750⟩,⟨Z1610,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 34 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z824 u78 78),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1659,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1659,Z1659⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z193,(m.conC 6 (by decide)),Z193,Z193⟩,⟨Z1110,(zp true [14,31,38] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z359,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z359,Z359⟩,⟨Z1255,(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1255,Z1255⟩,⟨Z2086,(zp false [3,29,53] [] 0 0 (by decide)),Z2086,Z2086⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1516,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1516,Z1516⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 41 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z958,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1756,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1163,(zp true [19,22,28] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1981,(zp false [23,29] [40] 1 0 (by decide)),Z1981,Z1981⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z387,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z387,Z387⟩,⟨Z1317,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1317,Z1317⟩,⟨Z2155,(zp false [5,9,18] [] 0 0 (by decide)),Z2155,Z2155⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1573,(zp true [26,28,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(zp false [6,23,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u92 (R u82 Z1017 82) 92),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u82 Z1017 82) 92),(R u92 (R u82 Z1017 82) 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1189,(zp true [19,31,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2017,(zp false [3,5,53] [] 0 0 (by decide)),Z2017,Z2017⟩,bk49.2.2.2.1.1⟩,⟨⟨Z404,(zp true [11,22,26] [] 0 0 (by decide)),Z404,Z404⟩,⟨(R u92 Z1392 92),(zp true [22,28,47] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z688,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86) u124 124),Z688,Z688⟩,⟨Z1590,(zp true [26,41,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.1.2.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 54 0 (by decide)),Z167,Z167⟩,⟨Z1063,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1063,Z1063⟩,⟨Z1864,(zp false [5,24] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨(R Z2677 u120 120),(zp false [23,24,53] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z331,(zp true [7,26,41] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1212,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z1212,Z1212⟩,⟨Z2050,(zp false [3,18,39] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨Z489,(zp true [11,28,47] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1477,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z764,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90) u124 124),Z764,Z764⟩,⟨Z1614,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z829 u78 78),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1675 u128 128),(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1149,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1149,Z1149⟩,⟨Z1949,(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),Z1949,Z1949⟩,⟨Z2734,(zp false [29,33,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z366,(zp true [7,41,62] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1270,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z1270,Z1270⟩,⟨(R Z2096 u120 120),(zp false [3,30,53] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,47,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1520,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1520,Z1520⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 42 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z967,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z967,Z967⟩,⟨Z1774,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 (R u82 Z2555 82) 113),(zp false [18,24,29] [] 0 0 (by decide)),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z255,(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),Z255,Z255⟩,⟨Z1167,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨Z1987,(zp false [23,51] [40] 1 0 (by decide)),Z1987,Z1987⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z392,(zp true [11,14,31] [] 0 0 (by decide)),Z392,Z392⟩,⟨(R (R Z1333 u18 18) u28 28),(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨Z2178,(zp false [5,9,29] [] 0 0 (by decide)),Z2178,Z2178⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z618,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1577,(zp true [26,28,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.2.1.2,(zp false [6,29,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 47 5 (by decide)),Z141,Z141⟩,⟨(R u82 Z1027 82),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1840,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1840,Z1840⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1194,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1194,Z1194⟩,⟨Z2025,(zp false [3,6,39] [] 0 0 (by decide)),Z2025,Z2025⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u92 Z1444 92),(zp true [22,31,38] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,18,20] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1600,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1600,Z1600⟩,⟨bk109.2.1.2.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 2 (by decide)),Z178,Z178⟩,⟨(R (R Z1089 u81 81) u86 86),(zp true [14,26,41] [] 0 0 (by decide)),(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,⟨Z1884,(zp false [5,33] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z343,(zp true [7,28,31] [] 0 0 (by decide)),Z343,Z343⟩,⟨(R Z1223 u56 56),(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2056,(zp false [3,20,51] [] 0 0 (by decide)),Z2056,Z2056⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [11,31,37] [] 0 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1490,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1490,Z1490⟩,⟨Z2242,(zp false [5,23,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 3 5 (by decide))⟩,⟨⟨Z775,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1618,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1618,Z1618⟩,⟨(R Z2482 u128 128),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 38 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u82 Z925 82),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1153,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1962,(zp false [20,24] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2759 u62 62),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1280,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),Z1280,Z1280⟩,⟨(R Z2101 u120 120),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1525,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1525,Z1525⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z986 u81 81),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1781,(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1781,Z1781⟩,⟨Z2575,(zp false [18,29,39] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z262,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z262,Z262⟩,⟨Z1179,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1179,Z1179⟩,⟨Z1992,(zp false [29,51] [40] 1 0 (by decide)),Z1992,Z1992⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z396,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z396,Z396⟩,⟨(R Z1382 u28 28),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,(zp false [5,9,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1582,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 48 5 (by decide)),Z158,Z158⟩,⟨(R u82 Z1031 82),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1849,(zp false [3,23] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2650 u56 56),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z309,(zp true [7,22,31] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1199,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1199,Z1199⟩,⟨Z2034,(zp false [3,9,53] [] 0 0 (by decide)),Z2034,Z2034⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨Z455,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z455,Z455⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,18,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1605,Z1605⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [9,23,51] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z183,(m.conC 8 (by decide)),Z183,Z183⟩,⟨(R Z1094 u81 81),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1888,(zp false [5,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.2.1.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z349,(zp true [7,31,38] [] 0 0 (by decide)),Z349,Z349⟩,⟨Z1232,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z1232,Z1232⟩,⟨Z2064,(zp false [3,23,51] [] 0 0 (by decide)),Z2064,Z2064⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [11,35,41] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1497,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1497,Z1497⟩,⟨bk43.2.1.2.1.1,(zp false [5,24,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z810,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z810,Z810⟩,⟨Z1627,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨(R Z2486 u128 128),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z821,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z821,Z821⟩,⟨Z1653,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1653,Z1653⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z189,(m.conC 1 (by decide)),Z189,Z189⟩,⟨Z1104,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨bk109.1.1.2.1.1,(zp false [9,23] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.1,(zp false [24,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z354,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z354,Z354⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2080,(zp false [3,29,33] [] 0 0 (by decide)),Z2080,Z2080⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1506,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1506,Z1506⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z941,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z941,Z941⟩,⟨Z1749,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1749,Z1749⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1160,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1160,Z1160⟩,⟨Z1972,(zp false [20,51] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2803,(zp false [30,51,53] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨Z382,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z382,Z382⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,6,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨(R u92 Z597 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u126 Z1549 126),(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 4 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z999,(zp true [14,19,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk107.1.1.2.1.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z272,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z272,Z272⟩,⟨Z1186,(zp true [19,31,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1999,(zp false [3,5,23] [] 0 0 (by decide)),Z1999,Z1999⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z401,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z401,Z401⟩,⟨(R u92 Z1388 92),(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1587,(zp true [26,41,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 53 0 (by decide)),Z164,Z164⟩,⟨Z1045,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1045,Z1045⟩,⟨Z1859,(zp false [5,18] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨Z2670,(zp false [20,53,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z323,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z323,Z323⟩,⟨Z1206,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1206,Z1206⟩,⟨Z2047,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z475,(zp true [11,28,35] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1466,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨bk107.1.2.2.1.1,(zp false [5,20,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z752,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z752,Z752⟩,⟨Z1611,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z825 u78 78),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1662 92),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1111,(zp true [14,31,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z360,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z360,Z360⟩,⟨Z1258,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),Z1258,Z1258⟩,⟨Z2088,(zp false [3,29,54] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,41,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1517,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1517,Z1517⟩,⟨bk107.2.1.2.1.1,(zp false [5,33,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 8 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z959,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z959,Z959⟩,⟨Z1768,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 (R u82 Z2552 82) 113),(zp false [18,23,24] [] 0 0 (by decide)),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z247,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z247,Z247⟩,⟨Z1164,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1164,Z1164⟩,⟨Z1982,(zp false [23,29] [46] 0 1 (by decide)),Z1982,Z1982⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z388,(zp true [11,14,22] [] 0 0 (by decide)),Z388,Z388⟩,⟨Z1326,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1326,Z1326⟩,⟨Z2175,(zp false [5,9,20] [] 0 0 (by decide)),Z2175,Z2175⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u92 Z608 92),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1574,(zp true [26,28,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u82 Z1018 82),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1833,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1833,Z1833⟩,⟨bk113.2.1.1.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zp true [7,19,31] [] 0 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1190,(zp true [19,35,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2018,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z405,(zp true [11,22,28] [] 0 0 (by decide)),Z405,Z405⟩,⟨(R u92 Z1393 92),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1591,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1591,Z1591⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 54 5 (by decide)),Z172,Z172⟩,⟨Z1064,(zp true [14,26,28] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1876,(zp false [5,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [23,29,30] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z333,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z333,Z333⟩,⟨Z1213,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),Z1213,Z1213⟩,⟨Z2051,(zp false [3,20,23] [] 0 0 (by decide)),Z2051,Z2051⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z500,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z500,Z500⟩,⟨Z1487,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨Z772,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z772,Z772⟩,⟨Z1615,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨Z2435,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 37 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1150,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1150,Z1150⟩,⟨Z1955,(zp false [18,20] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2744,(zp false [29,33,53] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z369,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z369,Z369⟩,⟨Z1276,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1276,Z1276⟩,⟨(R Z2098 u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1521,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z1521,Z1521⟩,⟨bk45.1.2.2.2.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.2.2.2 82),(zb 42 2 (by decide)),(R u82 bk65.1.2.1.2.2.2 82),(R u82 bk65.1.2.1.2.2.2 82)⟩,⟨(R Z983 u81 81),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1778,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1778,Z1778⟩,⟨bk113.2.1.1.1.1,(zp false [18,24,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z256,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z256,Z256⟩,⟨Z1175,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1175,Z1175⟩,⟨Z1988,(zp false [23,51] [46] 0 1 (by decide)),Z1988,Z1988⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z393,(zp true [11,14,41] [] 0 0 (by decide)),Z393,Z393⟩,⟨Z1360,(R (R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120) u124 124),Z1360,Z1360⟩,⟨Z2179,(zp false [5,9,30] [] 0 0 (by decide)),Z2179,Z2179⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1578,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 48 0 (by decide)),Z146,Z146⟩,⟨(R u82 Z1028 82),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1841,(zp false [3,5] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨Z2626,(zp false [20,29,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1195,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1195,Z1195⟩,⟨Z2026,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2026,Z2026⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1445 92),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2225 43),(zp false [5,18,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 0 1 (by decide))⟩,⟨⟨Z696,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1601,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [9,23,30] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 59 0 (by decide)),Z179,Z179⟩,⟨(R (R Z1090 u81 81) u86 86),(zp true [14,26,47] [] 0 0 (by decide)),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1885,(zp false [5,33] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z346,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z346,Z346⟩,⟨(R Z1224 u56 56),(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2058,(zp false [3,20,53] [] 0 0 (by decide)),Z2058,Z2058⟩,bk43.2.2.2.2.2.2⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1493,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1493,Z1493⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 4 3 (by decide))⟩,⟨⟨Z776,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1619,(zp true [28,47,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2483,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 38 1 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z930 u81 81) 82) u86 86) u90 90),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R (R u82 (R Z930 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z930 u81 81) 82) u86 86) u90 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1154,(zp true [14,41,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1964,(zp false [20,29] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R u126 Z2768 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1293,Z1293⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1527,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1527,Z1527⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.1 82),(zb 44 1 (by decide)),(R u82 bk65.1.2.1.1.2.1 82),(R u82 bk65.1.2.1.1.2.1 82)⟩,⟨(R Z988 u81 81),(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1782,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z263,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z263,Z263⟩,⟨Z1181,(zp true [19,28,35] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1993,(zp false [3,5,6] [] 0 0 (by decide)),Z1993,Z1993⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z397,(zp true [11,14,62] [] 0 0 (by decide)),Z397,Z397⟩,⟨(R Z1383 u28 28),(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,(zp false [5,9,53] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u86 86) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1583,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1583,Z1583⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 51 0 (by decide)),Z159,Z159⟩,⟨(R u92 Z1033 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1850,(zp false [3,23] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R Z2651 u56 56),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z310,(zp true [7,22,47] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1201,(zp true [19,47,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2038,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z459,(zp true [11,26,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨bk107.2.1.1.1.1,(zp false [5,20,23] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,23,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z184,(zb 59 3 (by decide)),Z184,Z184⟩,⟨Z1097,(zp true [14,28,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1889,(zp false [6,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.1.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z350,(zp true [7,31,47] [] 0 0 (by decide)),Z350,Z350⟩,⟨Z1233,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1233,Z1233⟩,⟨Z2067,(zp false [3,23,53] [] 0 0 (by decide)),Z2067,Z2067⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1498,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1498,Z1498⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 6 1 (by decide))⟩,⟨⟨Z811,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u64 Z1629 64),(zp true [31,35,41] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 33 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z822,Z822⟩,⟨(R u92 Z1656 92),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z191,(m.conC 7 (by decide)),Z191,Z191⟩,⟨Z1105,(zp true [14,31,35] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk109.1.1.2.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z356,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z356,Z356⟩,⟨(R (R Z1251 u86 86) u120 120),(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2082,(zp false [3,29,39] [] 0 0 (by decide)),Z2082,Z2082⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,41,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1507,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1507,Z1507⟩,⟨bk43.2.2.1.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z954,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z954,Z954⟩,⟨Z1754,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,20,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1161,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨Z1976,(zp false [20,53] [40] 1 0 (by decide)),Z1976,Z1976⟩,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨Z383,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z383,Z383⟩,⟨Z1313,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨Z602,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨bk45.1.2.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 47 0 (by decide)),Z113,Z113⟩,⟨Z1008,(zp true [14,19,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,23,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z277,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z277,Z277⟩,⟨Z1187,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1187,Z1187⟩,⟨Z2003,(zp false [3,5,29] [] 0 0 (by decide)),Z2003,Z2003⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z402,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z402,Z402⟩,⟨(R u92 Z1389 92),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1588,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1588,Z1588⟩,⟨bk45.2.2.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 53 1 (by decide)),Z165,Z165⟩,⟨Z1046,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1046,Z1046⟩,⟨Z1862,(zp false [5,20] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [23,24,29] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z328,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z328,Z328⟩,⟨Z1207,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1207,Z1207⟩,⟨Z2048,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨Z478,(zp true [11,28,37] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1467,(zp true [22,47,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z758,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),Z758,Z758⟩,⟨Z1612,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z826 u78 78),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u92 Z1663 92),(zp true [31,41,62] [] 0 0 (by decide)),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1115,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1115,Z1115⟩,⟨Z1939,(R (zp false [15,51] [40] 0 0 (by decide)) u16 16),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z363,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z363,Z363⟩,⟨Z1261,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1261,Z1261⟩,⟨Z2090,(zp false [3,30,39] [] 0 0 (by decide)),Z2090,Z2090⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1518,(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1518,Z1518⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.2 82),(zb 41 5 (by decide)),(R u82 bk65.1.2.1.1.2.2 82),(R u82 bk65.1.2.1.1.2.2 82)⟩,⟨Z960,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1770,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1770,Z1770⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z249,(R (R (R (zp true [55,59] [16] 0 0 (by decide)) u56 56) u120 120) u124 124),Z249,Z249⟩,⟨Z1165,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1165,Z1165⟩,⟨Z1983,(zp false [23,33] [40] 1 0 (by decide)),Z1983,Z1983⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z389,(zp true [11,14,26] [] 0 0 (by decide)),Z389,Z389⟩,⟨(R (R Z1328 u18 18) u28 28),(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨Z2176,(zp false [5,9,23] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨(R u92 Z610 92),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1575,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1575,Z1575⟩,⟨bk109.1.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u82 Z1019 82),(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1837,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z296 u86 86),(zp true [7,19,41] [] 0 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1191,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1191,Z1191⟩,⟨Z2020,(zp false [3,6,23] [] 0 0 (by decide)),Z2020,Z2020⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u92 Z1394 92),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1592,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨bk45.2.1.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 9 (by decide)),Z174,Z174⟩,⟨Z1065,(zp true [14,26,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1880,(zp false [5,30] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [23,29,33] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z334,Z334⟩,⟨Z1215,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),Z1215,Z1215⟩,⟨Z2053,(zp false [3,20,29] [] 0 0 (by decide)),Z2053,Z2053⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1488,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,23,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 3 2 (by decide))⟩,⟨⟨Z773,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1616,(zp true [28,41,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R Z2457 u16 16),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 37 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [35,37,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1151,(zp true [14,41,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1956,(zp false [18,29] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [29,39,51] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z372,(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z372,Z372⟩,⟨Z1278,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1278,Z1278⟩,⟨(R Z2099 u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk109.2.2.2.2.1⟩,⟨⟨Z565,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z565,Z565⟩,⟨Z1522,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1522,Z1522⟩,⟨bk45.1.2.2.2.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 42 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z984 u81 81),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1779,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 (R u82 Z2557 82) 113),(zp false [18,29,30] [] 0 0 (by decide)),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z258,(zp true [7,11,35] [] 0 0 (by decide)),Z258,Z258⟩,⟨Z1177,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1177,Z1177⟩,⟨Z1990,(zp false [29,30] [40] 1 0 (by decide)),Z1990,Z1990⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z394,(zp true [11,14,47] [] 0 0 (by decide)),Z394,Z394⟩,⟨Z1371,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1371,Z1371⟩,⟨Z2195,(zp false [5,9,33] [] 0 0 (by decide)),Z2195,Z2195⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1580,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 48 1 (by decide)),Z148,Z148⟩,⟨(R u92 (R u82 Z1029 82) 92),(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u92 (R u82 Z1029 82) 92),(R u92 (R u82 Z1029 82) 92)⟩,⟨Z1844,(zp false [3,5] [46] 0 1 (by decide)),Z1844,Z1844⟩,⟨Z2628,(zp false [20,29,33] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z300,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z300,Z300⟩,⟨Z1196,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1196,Z1196⟩,⟨Z2028,(zp false [3,9,23] [] 0 0 (by decide)),Z2028,Z2028⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1447 92),(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1602,(zp true [28,31,35] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.2.1.2.2.1,(zp false [9,23,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 59 1 (by decide)),Z180,Z180⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1886,(zp false [5,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.2.1.2.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z347,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z347,Z347⟩,⟨(R Z1226 u56 56),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2060,(zp false [3,23,29] [] 0 0 (by decide)),Z2060,Z2060⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1494,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1494,Z1494⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z808,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1623,(R (R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1623,Z1623⟩,⟨(R Z2484 u128 128),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 38 2 (by decide)),Z35,Z35⟩,⟨(R (R (R u82 (R Z931 u81 81) 82) u86 86) u90 90),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R (R u82 (R Z931 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z931 u81 81) 82) u86 86) u90 90)⟩,⟨Z1731,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1155,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1155,Z1155⟩,⟨Z1965,(zp false [20,30] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u126 Z2777 126),(zp false [29,53,54] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1531,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1531,Z1531⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z989,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z989,Z989⟩,⟨Z1784,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z267,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z267,Z267⟩,⟨Z1182,(zp true [19,28,38] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1994,(zp false [3,5,9] [] 0 0 (by decide)),Z1994,Z1994⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z398,(zp true [11,19,41] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R Z1384 u28 28),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2204,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1584,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 51 1 (by decide)),Z160,Z160⟩,⟨(R u92 Z1035 92),(zp true [14,22,47] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1853,(zp false [3,29] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2653 u56 56),(zp false [20,29,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z314,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z314,Z314⟩,⟨Z1202,(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1202,Z1202⟩,⟨Z2043,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2043,Z2043⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z463,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z463,Z463⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1607,(zp true [28,35,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 59 4 (by decide)),Z185,Z185⟩,⟨Z1098,(zp true [14,28,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1890,(zp false [6,29] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z351,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z351,Z351⟩,⟨Z1235,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1235,Z1235⟩,⟨Z2076,(zp false [3,24,29] [] 0 0 (by decide)),Z2076,Z2076⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1500,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1500,Z1500⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 6 2 (by decide))⟩,⟨⟨Z812,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R u64 Z1634 64),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
