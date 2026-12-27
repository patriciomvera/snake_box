import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s43993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664576181) (lf 8781713142954398154832) (lf 57349)) (node (lf 123708011454617) (lf 3506559) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 109963242962996) (lf 12819325087) (lf 12819325087)) (node (lf 1007691) (lf 6789203536828359393292) (lf 1007691) (lf 1007691))) (node (node (lf 11342520455) (lf 141304358985919) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402149) (lf 837753097467166744) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 138551351017536) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 11007164452) (lf 1892581) (lf 1892581))) (node (node (lf 10805682313) (lf 3359007) (lf 10805682313) (lf 10805682313)) (node (lf 7583834161) (lf 864790088797028380) (lf 7583834161) (lf 7583834161)) (node (lf 121509793800333) (lf 14966439950) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 8560081973902582349860) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 31337759285257) (lf 3457359) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819259559) (lf 7084387480700872769566) (lf 12819259559) (lf 12819259559)) (node (lf 1728707) (lf 1071979320820219984) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 127555160834096) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597587) (lf 2023667) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 954849988058570782) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926222979120) (lf 8265006138411358617658) (lf 175926222979120) (lf 175926222979120)) (node (lf 9224371956932425629850) (lf 81373390077966) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 141304224686305) (lf 2885804043) (lf 2885804043)) (node (lf 8560118009301034107016) (lf 7600815246673852039192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 110514274869385) (lf 139651399532616) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 1044931881311469616) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 11289920812058490978322) (lf 1135012667535654940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 100949364644900102929432590) (lf 116011631378500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 130852890460196) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007049) (lf 3539291) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526453) (lf 9298113863140357341214) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406036) (lf 90169080578056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510795824) (lf 101167015591986) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 13221568645) (lf 17114816699) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 12483584058) (lf 15503532199) (lf 15503532199)) (node (lf 1153027619828400288) (lf 8855446063959214129210) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16980353237) (lf 140748226986004) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797112474035109892) (lf 3293443) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7315169293) (lf 7822284261949826400280) (lf 7315169293) (lf 7315169293)) (node (lf 5302214667) (lf 139651802185806) (lf 5302214667) (lf 5302214667)) (node (lf 15906676901) (lf 882809991307231294) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509573) (lf 3211577) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 1008919572671741980) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192783) (lf 14161362986) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630988) (lf 127554489745446) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671579275) (lf 3228009) (lf 10671579275) (lf 10671579275)) (node (lf 11585104749883086422042) (lf 9371783751342576058408) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777875) (lf 107761266884616) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 114361960628286) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208417415) (lf 141304224653533) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 14227767363) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 9298077853035035983936) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474209) (lf 101165002326036) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1171591) (lf 3293455) (lf 1171591) (lf 1171591)) (node (lf 16040419495) (lf 139648178307096) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947140) (lf 1004399483054063624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 17046683676) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206735) (lf 13154017348) (lf 15101206735) (lf 15101206735)) (node (lf 69826438291535) (lf 129753781469226) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10551960982613777367054) (lf 3277173) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956091) (lf 8855364989270316662824) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 6272631652368769122316) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 17181769832) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664330421) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 10201096216) (lf 319523) (lf 319523)) (node (lf 140200551866527) (lf 113261777895476) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827037) (lf 9002839847275296391180) (lf 1827037) (lf 1827037))) (node (node (lf 10268778629) (lf 140204578824383) (lf 10268778629) (lf 10268778629)) (node (lf 101716705222821) (lf 10200776728) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1062939682751217700) (lf 1876131) (lf 1876131))) (node (node (lf 14027071629) (lf 3522847) (lf 14027071629) (lf 14027071629)) (node (lf 1450153) (lf 1135006070465789980) (lf 1450153) (lf 1450153)) (node (lf 8117504253868195217548) (lf 14161182740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461640) (lf 6789203550022498926628) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10330573028832560988168) (lf 3293521) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974287270038) (lf 9371783745845017919518) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 64327403610181) (lf 6493884492663606050824) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 17181311024) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682362613922) (lf 10603749406) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691323553) (lf 9371810782835944980538) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389402717) (lf 93468018163726) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624254603) (lf 1157564759124345056) (lf 13624254603) (lf 13624254603)) (node (lf 15772115115) (lf 7379508360984463310872) (lf 15772115115) (lf 15772115115)) (node (lf 114912455598217) (lf 8855446073854818779212) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 11946688562) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403094675) (lf 3457325) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1008916274136809500) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 134154579869812) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846282987) (lf 8707745998485074772004) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822186296669536392) (lf 3440993) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 9298239963929923944478) (lf 12953526425) (lf 12953526425)) (node (lf 778329) (lf 6494001586253917896712) (lf 778329) (lf 778329)) (node (lf 141303419363565) (lf 134152364916786) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 11074183301) (lf 11074183301)) (node (lf 1368199) (lf 13087801408) (lf 1368199) (lf 1368199)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 91269397528596) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 11879669927) (lf 8265042148516679974936) (lf 11879669927) (lf 11879669927)) (node (lf 15772278987) (lf 9298239993616737894484) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 1062957274937262148) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 1144027563506122780) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 140752455024682) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 96768432144426) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 837756402512576650) (lf 3195245) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 7822284270745919422504) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777815) (lf 17180983304) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 17181425726) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 22541666164743) (lf 1153060609606975708) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786647049) (lf 15033172035) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 113262583201856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345375905) (lf 114359142055956) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695887) (lf 3195157) (lf 1695887) (lf 1695887)) (node (lf 12819161231) (lf 927828389891653660) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082885) (lf 666609716234977292) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227497) (lf 8560036937906308562980) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2080563219) (lf 3260741) (lf 2080563219) (lf 2080563219)) (node (lf 1098979476296319140) (lf 7084306415907579953182) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027432137) (lf 14161674320) (lf 14027432137) (lf 14027432137)) (node (lf 13503584177088541540430) (lf 6789203556619568693296) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1432213954964701214) (lf 116559507521576) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 5973286937) (lf 8707601870102859120652) (lf 5973286937) (lf 5973286937)) (node (lf 68727329415253) (lf 134156391448686) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 1335429) (lf 1135041812513849524) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 107214463729692) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 9298167918430513791028) (lf 17114325151) (lf 17114325151)) (node (lf 1810587) (lf 127552744914956) (lf 1810587) (lf 1810587))) (node (node (lf 11342651529) (lf 9445881518900173848766) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160357) (lf 7822131139562495524888) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 11141382182) (lf 1892515) (lf 1892515))) (node (node (lf 14027202697) (lf 3309861) (lf 14027202697) (lf 14027202697)) (node (lf 1974449) (lf 1008908577555300380) (lf 1974449) (lf 1974449)) (node (lf 8707854109071898083468) (lf 122606553661476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110232232) (lf 8707691955289546227748) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 101715094462601) (lf 3424597) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 738678308946083848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 8707800048277673082928) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483134469) (lf 8389615675) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 11274838056) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 109963645616186) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 129751902421006) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476885643) (lf 1157564758318907584) (lf 11476885643) (lf 11476885643)) (node (lf 3288686605) (lf 9297969744653746339864) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443769540) (lf 138552156323916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 12751994942) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3309873) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1144024264971190300) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 1004403882979688484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 96768163708966) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080612379) (lf 3539297) (lf 2080612379) (lf 2080612379)) (node (lf 101716973658265) (lf 7527082322370501181480) (lf 101716973658265) (lf 101716973658265)) (node (lf 680007) (lf 1153012773199069192) (lf 680007) (lf 680007)) (node (lf 141303419363537) (lf 127555697705016) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1006706695) (lf 1711436586065756252) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 927853686511222860) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 9002776801278559600660) (lf 2089183) (lf 2089183))) (node (node (lf 1216014781350232070) (lf 3293449) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12819243175) (lf 8265096191712208519192) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162635) (lf 9298240000213807661152) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449927719) (lf 1098992669026058320) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 3277119) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716797751741415444) (lf 1144030862041055260) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912858317001) (lf 14966718512) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 97867943788586) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1279072873654468628) (lf 3342703) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 855786745484361882) (lf 9371810772940340330536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023647) (lf 6567707499954620760076) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 17181474884) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 16913031292) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9371900858127027437632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005126304) (lf 134150351650836) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11879440525) (lf 3424537) (lf 11879440525) (lf 11879440525)) (node (lf 1071961176731369638) (lf 10603446300) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 112713566560397) (lf 950356287794053132) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 93469494558756) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10268893319) (lf 3408201) (lf 10268893319) (lf 10268893319)) (node (lf 12819308723) (lf 92369580261406) (lf 12819308723) (lf 12819308723)) (node (lf 132506252353737) (lf 15839518828) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 101166881374256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805829785) (lf 3416479) (lf 10805829785) (lf 10805829785)) (node (lf 140200686117051) (lf 139649252048936) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272265) (lf 6494019602851450667020) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300533) (lf 8781587032269226901566) (lf 68727329300533) (lf 68727329300533))))) (node (node (node (node (lf 1204363) (lf 2023543) (lf 1204363) (lf 1204363)) (node (lf 3557105701) (lf 1335324) (lf 3557105701) (lf 3557105701)) (node (lf 1441187619047669808) (lf 138550545711156) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 17181016076) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 141304359002305) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 6641584554839210524696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 8855446071655795523656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 828759099197292592) (lf 1990851) (lf 1990851))) (node (node (lf 936845489046913160) (lf 3227943) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 16174817457) (lf 927847081589604380) (lf 16174817457) (lf 16174817457)) (node (lf 61028197556239) (lf 1310803) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 107763145932836) (lf 7315742795) (lf 7315742795))) (node (node (lf 101715094446217) (lf 3490135) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 113260301500446) (lf 35737953443865) (lf 35737953443865)) (node (lf 134705007206549) (lf 1071944681372106760) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 8781695110963702595632) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630814725) (lf 16980599019) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 12080930868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620231119024) (lf 113262180548666) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 855771900063236116) (lf 15101305045) (lf 15101305045))) (node (node (lf 1946263563) (lf 3227907) (lf 1946263563) (lf 1946263563)) (node (lf 7315218445) (lf 102264782405656) (lf 7315218445) (lf 7315218445)) (node (lf 8560262142083443769480) (lf 8855446074954330406990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 15839002732) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944596496389) (lf 3309875) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 1080976068271767580) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 140752454975524) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1153018272770555942) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080595987) (lf 3309923) (lf 2080595987) (lf 2080595987)) (node (lf 34638576115755) (lf 7084387486198430908456) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 8560081958509419560968) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 8560226100085774745656) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11208302727) (lf 141304224768245) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 1080980466318344227) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 109964048269376) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 8707655917696434176020) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480971) (lf 3244301) (lf 10671480971) (lf 10671480971)) (node (lf 16040583345) (lf 9371954879332323426328) (lf 16040583345) (lf 16040583345)) (node (lf 59928820162629) (lf 138554572243056) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 140753058922600) (lf 15638257831) (lf 15638257831))) (node (node (lf 954846693886673028) (lf 3440961) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 12348710968) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135037413930598604) (lf 104465013653546) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 9371846801737359360040) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 9002677717688710758412) (lf 2023575) (lf 2023575)) (node (lf 7852679219) (lf 134154378182736) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 79791760605869319544422404) (lf 14093884496544365527102) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 17047249022) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 9371954901322555981888) (lf 5302181895) (lf 5302181895)) (node (lf 942181) (lf 9003074038853966594068) (lf 942181) (lf 942181))) (node (node (lf 14026924169) (lf 3440925) (lf 14026924169) (lf 14026924169)) (node (lf 1071961176328683662) (lf 927833887449874460) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306960662733) (lf 140752454778892) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282160193960214593576) (lf 96768029491236) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671546503) (lf 3457357) (lf 10671546503) (lf 10671546503)) (node (lf 12819308711) (lf 7822230222052832739358) (lf 12819308711) (lf 12819308711)) (node (lf 8855446076609906966728) (lf 2097235) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 9002839867066505691184) (lf 16175194319) (lf 16175194319))) (node (node (lf 15100813471) (lf 3359103) (lf 15100813471) (lf 15100813471)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 7010555458514021908492) (lf 778333) (lf 778333)) (node (lf 13724904574675183108148) (lf 1153052359644790852) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 90117) (lf 134706483601589) (lf 1153052360450097232) (lf 90117)) (node (lf 15101075617) (lf 3539327) (lf 15101075617) (lf 15101075617)) (node (lf 17114325179) (lf 112162266251316) (lf 17114325179) (lf 17114325179)) (node (lf 614427) (lf 97865930522636) (lf 614427) (lf 614427))) (node (node (lf 13490004103) (lf 141304358953199) (lf 13490004103) (lf 13490004103)) (node (lf 128104984289447) (lf 864774695634042904) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165191) (lf 139650862661696) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 882795697656070180) (lf 1925349) (lf 1925349))) (node (node (lf 11879424137) (lf 3408159) (lf 11879424137) (lf 11879424137)) (node (lf 62126769446953) (lf 900818886352863260) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886822541) (lf 140752454795278) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 8707655926492527198244) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10330428896601853558792) (lf 3490127) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819161239) (lf 7822257243650597011486) (lf 12819161239) (lf 12819161239)) (node (lf 1990867) (lf 140753462091886) (lf 1990867) (lf 1990867)) (node (lf 17114718415) (lf 129754184122416) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 7158066364012550996100) (lf 17114783975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130181) (lf 954849988058832926) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691389105) (lf 8855301948771138011194) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 10738581518) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 141304224686273) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 8264898033328603856920) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 8265069198701746569292) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 1062946279820984368) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 918844280247222300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967695) (lf 127558315409512) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 134151425392676) (lf 16846266603) (lf 16846266603))) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622761) (lf 123155906297886) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 8560027915313891016712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488242360368) (lf 8707691962986127622194) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 10000375941) (lf 16846315707) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 12482797626) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 123157785346106) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 90169885884436) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (node (lf 1351139265060618276) (lf 8855301930079440338968) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 13893214411) (lf 123159530176596) (lf 13893214411) (lf 13893214411)) (node (lf 16443547845) (lf 1071961175657136190) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3227961) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 1080977167783411740) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 14966669354) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 129753513033766) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12550660251) (lf 3260777) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 7379562412976084877352) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 114358336749576) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 127556100358206) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13356032135) (lf 139104664527069) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 14228676692) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 7822347334334842257472) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441489) (lf 9002839851673342902292) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13892706439) (lf 3326223) (lf 13892706439) (lf 13892706439)) (node (lf 12819193999) (lf 9372080980121890029592) (lf 12819193999) (lf 12819193999)) (node (lf 100344237589254090412032012) (lf 1004403881100640264) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 6789149506826970382372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1677910035) (lf 3178821) (lf 1677910035) (lf 1677910035)) (node (lf 134702591025301) (lf 1144052852273938460) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948559) (lf 14161576004) (lf 16174948559) (lf 16174948559)) (node (lf 13503584177088541573222) (lf 134151828045866) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 88521357615247) (lf 3211639) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956063) (lf 113260972589096) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385241) (lf 6493992581253686394892) (lf 5973385241) (lf 5973385241)) (node (lf 16846315699) (lf 130857722298476) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1106053) (lf 134705544077493) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 13087473688) (lf 352291) (lf 352291)) (node (lf 1564831) (lf 8265096207105371308084) (lf 1564831) (lf 1564831)) (node (lf 1810643) (lf 104463000387596) (lf 1810643) (lf 1810643))) (node (node (lf 11342520453) (lf 9445881521099734106334) (lf 11342520453) (lf 11342520453)) (node (lf 97318121808009) (lf 1143997876691763224) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 112163608428616) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 1098968479770247204) (lf 1925351) (lf 1925351))) (node (node (lf 14027202701) (lf 3178789) (lf 14027202701) (lf 14027202701)) (node (lf 16174686377) (lf 1144013269854748700) (lf 16174686377) (lf 16174686377)) (node (lf 8707800064226900869260) (lf 14966489108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992019110461608) (lf 97867541135396) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10330573028832560971784) (lf 3342673) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107986675349635222) (lf 7600923336363444011038) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 64327403610133) (lf 76974940848136) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 7674701315354766327856) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483101701) (lf 8523849851) (lf 2483101701) (lf 2483101701)) (node (lf 1026913085091496068) (lf 13087522846) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744817) (lf 7600959380553625829434) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321693) (lf 96766553096206) (lf 6510321693) (lf 6510321693))) (node (node (lf 10403045515) (lf 1157564759124345024) (lf 10403045515) (lf 10403045515)) (node (lf 129205167022219) (lf 7527082313574408159256) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668906181) (lf 123158993305676) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 12349341752) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3506477) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 1080973869248479260) (lf 16308936883) (lf 16308936883)) (node (lf 8781650092566125297862) (lf 17181696160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 8560226089090658467876) (lf 16040943819) (lf 16040943819))) (node (node (lf 7969822190145161576584) (lf 3473761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 138549069316126) (lf 12416524441) (lf 12416524441)) (node (lf 729159) (lf 6789149491433807593480) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 17181327410) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221666949) (lf 68727732084845) (lf 13221666949) (lf 13221666949)) (node (lf 1892519) (lf 918844288233209928) (lf 1892519) (lf 1892519)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 6567806583544469602324) (lf 778271) (lf 778271))) (node (node (lf 43432789794827) (lf 3178761) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819243179) (lf 109961363914776) (lf 12819243179) (lf 12819243179)) (node (lf 13893197963) (lf 138552693194836) (lf 13893197963) (lf 13893197963)) (node (lf 7986815079) (lf 1071964474192019524) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 1008922871206674460) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716465226540220488) (lf 1004403883784994864) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057823949) (lf 7010555475006696325162) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 15944730714125) (lf 3162479) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528610987) (lf 8265006128515753967656) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728711) (lf 1153052355618258952) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014928) (lf 114362363281476) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 40133852209159) (lf 1153060609606910172) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727649128485) (lf 15033983072) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 9298086860234290741312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 127553281785876) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13892837519) (lf 3293461) (lf 13892837519) (lf 13892837519)) (node (lf 16040583335) (lf 954849988058529820) (lf 16040583335) (lf 16040583335)) (node (lf 130306155323595) (lf 1004392886252634124) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731139051561) (lf 8707610890496253411364) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2080563207) (lf 3293509) (lf 2080563207) (lf 2080563207)) (node (lf 1098979476296319124) (lf 7379454321087469649950) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353741) (lf 14966980688) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 97868346441776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140627843104910) (lf 3219847) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 123156577386536) (lf 12953575611) (lf 12953575611)) (node (lf 15101272277) (lf 6494001588452941152268) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415221) (lf 17181818990) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 1597573) (lf 1103514964915290292) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 123156241842204) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415))) (node (node (lf 13490135177) (lf 9408965512754617893054) (lf 13490135177) (lf 13490135177)) (node (lf 128104447385737) (lf 86871619387416) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 8855392028460266979400) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1071947981517602854) (lf 1990891) (lf 1990891))) (node (node (lf 14027202721) (lf 3326245) (lf 14027202721) (lf 14027202721)) (node (lf 12953460905) (lf 12482723868) (lf 12953460905) (lf 12953460905)) (node (lf 1695823) (lf 122606956314666) (lf 1695823) (lf 1695823)) (node (lf 1080992018976014504) (lf 9002839860469435924516) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 88520954912905) (lf 3473749) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542185) (lf 109961766567966) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974726248130400632852) (lf 792721504474628104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 8781587024572645507120) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630618117) (lf 8523833403) (lf 4630618117) (lf 4630618117)) (node (lf 1324080283297005574) (lf 13087604776) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 141300197695649) (lf 112162668904506) (lf 141300197695649) (lf 141300197695649)) (node (lf 8389369933) (lf 17181032462) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624500363) (lf 1157563658807279808) (lf 13624500363) (lf 13624500363)) (node (lf 7315267627) (lf 9371756720948718764056) (lf 7315267627) (lf 7315267627)) (node (lf 7969930299079227113608) (lf 139651667968076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 13154648132) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3162419) (lf 1220629) (lf 1220629)) (node (lf 16308986035) (lf 927853678659469340) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092016033906830) (lf 14161313828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 7674638259462424887334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946378259) (lf 3162467) (lf 1946378259) (lf 1946378259)) (node (lf 106115288604825) (lf 8264952085320225423400) (lf 106115288604825) (lf 106115288604825)) (node (lf 974931) (lf 93467615510536) (lf 974931) (lf 974931)) (node (lf 141303419363505) (lf 129754720993336) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 2617319431) (lf 1711436586065690716) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 13691805772) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 7600959383852160712768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 6567833605142233874452) (lf 1826975) (lf 1826975))) (node (node (lf 1216014782356905994) (lf 3326217) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 11879637135) (lf 116558433779736) (lf 11879637135) (lf 11879637135)) (node (lf 44535388921869) (lf 138553498501216) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 140751448309840) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 1080987063388209180) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573325) (lf 936845485086998576) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135039063399416036) (lf 9002812842170206535722) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1279072873654468620) (lf 3375473) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1126004372998078634) (lf 8265042157312772997160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826967) (lf 6789068428839538032652) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 127557308317776) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 9740061028098481635332) (lf 69827243663423) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 17046683683) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 8855446067257749012544) (lf 1630279) (lf 1630279)) (node (lf 9445746397715736690848) (lf 17181081620) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 14026924173) (lf 3522841) (lf 14026924173) (lf 14026924173)) (node (lf 1071953479747289230) (lf 864783491727163420) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130305886871693) (lf 1004399483322499084) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 7010528450110397169700) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1253527) (lf 3424585) (lf 1253527) (lf 1253527)) (node (lf 12416606375) (lf 9371702681051725103134) (lf 12416606375) (lf 12416606375)) (node (lf 15101206729) (lf 15973736558) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 7674674293757002055728) (lf 16175194343) (lf 16175194343))) (node (node (lf 106113677910169) (lf 3441021) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581247) (lf 102266661453876) (lf 1581247) (lf 1581247)) (node (lf 15101272217) (lf 93467883945996) (lf 15101272217) (lf 15101272217)) (node (lf 68727329169461) (lf 1153035866567475262) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1335435) (lf 8523800679) (lf 1335435) (lf 1335435)) (node (lf 2751766533) (lf 548892) (lf 2751766533) (lf 2751766533)) (node (lf 175926223028280) (lf 139650057355316) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056395) (lf 8560172032700990390284) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 141304358904033) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 7084306412609045069848) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 123158724870216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 11812470832) (lf 1990819) (lf 1990819))) (node (node (lf 936845490254889100) (lf 3260711) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1466419) (lf 954868679756480540) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1728672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 114360215797796) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715631349897) (lf 3359067) (lf 101715631349897) (lf 101715631349897)) (node (lf 11511056563710483300376) (lf 8265096195010743402526) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 134704470204565) (lf 140748226887688) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 1153049059767681072) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 9463472261) (lf 16980598971) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368157466630) (lf 12080144436) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1153027620231119008) (lf 9298086856935755857978) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305037) (lf 936836693356052500) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167489035) (lf 3252619) (lf 5167489035) (lf 5167489035)) (node (lf 3288637453) (lf 7379562404179991855128) (lf 3288637453) (lf 3288637453)) (node (lf 8560262142083443753096) (lf 123159127523406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 15973220462) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 13690830876) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 14966636582) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 101166210285606) (lf 8389533805) (lf 8389533805))) (node (node (lf 2080595979) (lf 3342691) (lf 2080595979) (lf 2080595979)) (node (lf 34638576050203) (lf 7600896320263237877800) (lf 34638576050203) (lf 34638576050203)) (node (lf 581655) (lf 1153018270757289992) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 8707800052675719594040) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13355786375) (lf 141304224768237) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 1080980466318344259) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713432342661) (lf 7600977398250670227520) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 9002803822876323872788) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171595) (lf 3162383) (lf 1171595) (lf 1171595)) (node (lf 16040468623) (lf 131951596797976) (lf 16040468623) (lf 16040468623)) (node (lf 44535388872717) (lf 139654083887216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1071986464424575084) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813074) (lf 3473729) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 16107044892) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178595529) (lf 14966784056) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135039063399366860) (lf 107763548586026) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10551960965571011592206) (lf 3506545) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227823600260169882) (lf 8855355982071061905448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 10738565132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896691) (lf 17181573200) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9740205152083657170950) (lf 14093884494345342271550) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121824421) (lf 1144052856904466556) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 131954281152576) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 747687708834709540) (lf 876647) (lf 876647))) (node (node (lf 11879587983) (lf 3473693) (lf 11879587983) (lf 11879587983)) (node (lf 1450033) (lf 1008898681950502940) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 1004392886386851854) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404873) (lf 7010555471708161441828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1302679) (lf 3490125) (lf 1302679) (lf 1302679)) (node (lf 12819308695) (lf 98966650126366) (lf 12819308695) (lf 12819308695)) (node (lf 696403) (lf 2097363) (lf 696403) (lf 696403)) (node (lf 17114718443) (lf 104465416306736) (lf 17114718443) (lf 17114718443))) (node (node (lf 123708011454623) (lf 3383707) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 105565196386356) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 8560081960708442816524) (lf 761931) (lf 761931)) (node (lf 112434676543674628493180980) (lf 8707908152260916215888) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))))) (node (node (node (node (node (lf 155653) (lf 139104664461525) (lf 8781713156148537688168) (lf 155653)) (node (lf 1008911880453079192) (lf 10200834072) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 9371864822732938641460) (lf 12819325087) (lf 12819325087)) (node (lf 1007643) (lf 9002812825677532119052) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370119) (lf 141304358887615) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 900803493189877784) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503777927) (lf 7600977402648716738632) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 936838893184614436) (lf 1990885) (lf 1990885))) (node (node (lf 14026907785) (lf 3440927) (lf 14026907785) (lf 14026907785)) (node (lf 1369155863667154984) (lf 1008905279020367900) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 130306960629901) (lf 116009215361044) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108474212521) (lf 8781442902787499622436) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573011789929414664) (lf 3211601) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855785096216887446) (lf 102265185058846) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1728659) (lf 140753864745076) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017742) (lf 130853695766576) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1089541) (lf 2089207) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 10603487262) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691389089) (lf 105565599039546) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321749) (lf 90169483231246) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403029131) (lf 141304224555201) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 92369177608216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013061) (lf 8855365009061525962828) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 1071953479075741744) (lf 7852597349) (lf 7852597349))) (node (node (lf 82814444134824463330082835) (lf 3244331) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920815357025861650) (lf 927851479636181020) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 113813078204559) (lf 129757338665068) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726091) (lf 17181212708) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969714099905612644488) (lf 3375457) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416622745) (lf 9371954882630858309662) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 8707601867903835865096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 104465550524466) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 11074117765) (lf 16846250171) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 13087752250) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 7231862348601457147924) (lf 794719) (lf 794719))) (node (node (lf 13758472325) (lf 3350935) (lf 13758472325) (lf 13758472325)) (node (lf 1351139264657915916) (lf 105563317338136) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 15772262603) (lf 9371954912317672259668) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 140750240350270) (lf 16443547813) (lf 16443547813))) (node (node (lf 83417800140907063963435012) (lf 3277113) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 13825064988) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 1004417077522071594) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 17181229094) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12550627475) (lf 3309929) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 7527136365566029725736) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777863) (lf 127552476479496) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 129755123646526) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 7305658333200028598407) (lf 9445872513900345131228) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 15033172003) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 8265069192104676802624) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709622460577) (lf 104463537258516) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302671) (lf 3358995) (lf 1302671) (lf 1302671)) (node (lf 16040583339) (lf 810734797835190300) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947084) (lf 14966390792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 91270471270436) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3195205) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 6641584558137745408030) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 14966882372) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995278) (lf 17181261866) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 105014166282395) (lf 3252619) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 9371873823335123632168) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288969) (lf 90169349013516) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 134156257230956) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1138821) (lf 1135041812513980628) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 107212987154460) (lf 417827) (lf 417827)) (node (lf 2089151) (lf 116560312827956) (lf 2089151) (lf 2089151)) (node (lf 1810635) (lf 107761535320076) (lf 1810635) (lf 1810635))) (node (node (lf 13490004101) (lf 9445881521099733975230) (lf 13490004101) (lf 13490004101)) (node (lf 128104984289445) (lf 6641539518842936737816) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 7822347338732888768584) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 140748495519780) (lf 1990887) (lf 1990887))) (node (node (lf 11879587977) (lf 3195173) (lf 11879587977) (lf 11879587977)) (node (lf 1581233) (lf 864793387331960860) (lf 1581233) (lf 1581233)) (node (lf 8707854109071898132620) (lf 140752454844436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 101166076067876) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520954929289) (lf 3375445) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974287171734) (lf 7822284265248361283614) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 64327135043605) (lf 8559919828922833928200) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 8707718983484380266544) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630585349) (lf 8389615731) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 864783498371137576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 8265042167208377647162) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 114358739402766) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 1157564759124213952) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 8264952076524132401176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 9298167931624653324364) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 1044936279357980728) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (node (lf 102816485367955) (lf 13422362652) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191291231262545068174) (lf 1004396186398179364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 8707800041680603316260) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822190145161560200) (lf 3490145) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288703145) (lf 139648580960286) (lf 106115288703145) (lf 106115288703145)) (node (lf 974937) (lf 91268592222216) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 104465953177656) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221798021) (lf 14020088513050675347548) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 927851487487967304) (lf 15503515783) (lf 15503515783)) (node (lf 46734412161093) (lf 138550948364346) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 6789167512429386874900) (lf 1843423) (lf 1843423))) (node (node (lf 43432789794823) (lf 3211529) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879669903) (lf 112160387203096) (lf 11879669903) (lf 11879669903)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274567) (lf 1044949473497514064) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283283) (lf 3506491) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 1080980466318344220) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078771788) (lf 11811840048) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104396091597) (lf 8707655929791062081578) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1279038238836817932) (lf 3285391) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 8855301938875533361192) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 78074720927756) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 127556503011396) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 22541666164741) (lf 1139548161054703836) (lf 22541666164741) (lf 22541666164741)) (node (lf 31338833158153) (lf 16107724912) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 9371873836529263165504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 129752305074196) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9597722761) (lf 3375385) (lf 9597722761) (lf 9597722761)) (node (lf 16040386703) (lf 1008893184392282140) (lf 16040386703) (lf 16040386703)) (node (lf 114912724082829) (lf 1004396184787566604) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 1153012775078117412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893331) (lf 3342661) (lf 10268893331) (lf 10268893331)) (node (lf 1098977826827436180) (lf 7600815249972386922526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101206733) (lf 15571083368) (lf 15101206733) (lf 15101206733)) (node (lf 16175194347) (lf 9002812845468741419056) (lf 16175194347) (lf 16175194347))) (node (node (lf 8191210140627843072142) (lf 3375485) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 131952670539816) (lf 12953575611) (lf 12953575611)) (node (lf 14564368585) (lf 91268860657676) (lf 14564368585) (lf 14564368585)) (node (lf 64329148440629) (lf 17181868148) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1138823) (lf 9298262528114529304756) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 123158389325852) (lf 1466531) (lf 1466531)) (node (lf 35738356228145) (lf 131953475846196) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826971) (lf 130851279847436) (lf 1826971) (lf 1826971))) (node (node (lf 13490266249) (lf 141304359002353) (lf 13490266249) (lf 13490266249)) (node (lf 101716705222793) (lf 9297870665461944008728) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 11409817642) (lf 1925315) (lf 1925315))) (node (node (lf 792721504878035080) (lf 3162407) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 132504104607913) (lf 900825483422728220) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535523139599) (lf 96767761342512) (lf 44535523139599) (lf 44535523139599)) (node (lf 1925227) (lf 1153022670682914852) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 3490133) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953542169) (lf 112160789856286) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726246480931749908) (lf 10738532360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695761) (lf 1153035865627951152) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2483200005) (lf 17114833147) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368224616482) (lf 1008913530995081268) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 141300197630113) (lf 8265069188806141919290) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241755165) (lf 738678309751390228) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3162371) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2885984269) (lf 7084387477402337886232) (lf 2885984269) (lf 2885984269)) (node (lf 8560226109437932765320) (lf 8855392031758801862734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 13959954512) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944596496403) (lf 3195187) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 954875276826345500) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 14966620196) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 8560081975002093977638) (lf 1941613) (lf 1941613))) (node (node (lf 1946378251) (lf 3195235) (lf 1946378251) (lf 1946378251)) (node (lf 864792845361676440) (lf 8855247895680004816936) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 679959) (lf 6789194527430081380360) (lf 679959) (lf 679959)) (node (lf 132507191877809) (lf 134152767569976) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617368583) (lf 14020088513050675347548) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 13825761358) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 6789194534027151147028) (lf 1843297) (lf 1843297))) (node (node (lf 1216014782356905990) (lf 3178765) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16040468647) (lf 9298113859841822457880) (lf 16040468647) (lf 16040468647)) (node (lf 42336231399437) (lf 139653010145376) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 1062977066146562152) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 3375425) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 15033171996) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595533) (lf 1044957720908464176) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080994218402152652) (lf 101166478721066) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10478164980977407000588) (lf 3408241) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078618) (lf 8855337967672552390696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023623) (lf 81373255860236) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 129756331606096) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 9740205143286557491204) (lf 14093884496544902529118) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 57728186064937) (lf 17046986878) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 123158187999296) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 7674728321559367811092) (lf 843877) (lf 843877))) (node (node (lf 10805698697) (lf 3375389) (lf 10805698697) (lf 10805698697)) (node (lf 1071961176731369614) (lf 900812289282998300) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306155323589) (lf 14161117196) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 8707628904894762926116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671546515) (lf 3375437) (lf 10671546515) (lf 10671546515)) (node (lf 12416606359) (lf 7527082316872943042590) (lf 12416606359) (lf 12416606359)) (node (lf 16174948553) (lf 16376291444) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 8560118009296671146032) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 123705863954585) (lf 3506557) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 9297996781644673400884) (lf 12953575583) (lf 12953575583)) (node (lf 14564270233) (lf 8707628891700623392780) (lf 14564270233) (lf 14564270233)) (node (lf 13724936101522781798452) (lf 1153052359242137662) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 1597579) (lf 1684415537856004198) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1597468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028272) (lf 9372080995515052818484) (lf 175926223028272) (lf 175926223028272)) (node (lf 1663131) (lf 1153035863212032012) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 141304358904001) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 7379454317788934766616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614661) (lf 131954818023496) (lf 114912455614661) (lf 114912455614661)) (node (lf 1597603) (lf 855780696961564720) (lf 1597603) (lf 1597603))) (node (node (lf 936845490254889096) (lf 3309863) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 11289668610479358230546) (lf 1080969471201902620) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 100948774286038799349235726) (lf 1310815) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 127554355527716) (lf 7449960491) (lf 7449960491))) (node (node (lf 119307817394313) (lf 3391835) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405158271937314856) (lf 8855392005370522796062) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9003002018649834406084) (lf 6125057697579801018376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 8781713125362212110384) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 10000343173) (lf 17114816755) (lf 10000343173) (lf 10000343173)) (node (lf 1384615) (lf 13087703092) (lf 1384615) (lf 1384615)) (node (lf 1153027620231053472) (lf 8265096210403906191418) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16980386013) (lf 1044923084413141012) (lf 16980386013) (lf 16980386013))) (node (node (lf 1946263557) (lf 3260675) (lf 1946263557) (lf 1946263557)) (node (lf 7315267621) (lf 7527136356769936703512) (lf 7315267621) (lf 7315267621)) (node (lf 1663051) (lf 131955220676686) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 16375873652) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3506485) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 1135019264605519900) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412361) (lf 140752454991910) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 8560118003799113007142) (lf 7584194637) (lf 7584194637))) (node (node (lf 3959676955) (lf 3178857) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 102265856147496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974871) (lf 101164197019656) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 8707908139066776682552) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11208351879) (lf 139105067245805) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 14227767331) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 8855355995265201438784) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 1153018271562596372) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13892706443) (lf 3211535) (lf 13892706443) (lf 13892706443)) (node (lf 12819194023) (lf 9298239960631389061144) (lf 12819194023) (lf 12819194023)) (node (lf 59928820162573) (lf 139654889193596) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 140753327358060) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087049461892) (lf 3506497) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573461) (lf 1135039055815114780) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448521) (lf 1044957721445335096) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 114360618450986) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 3178869) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 112161460944936) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 1062937482385784844) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 129757942218856) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9740205152083657170948) (lf 141304358985975) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716168335525) (lf 711652306021744664) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 9298239982621621616704) (lf 15503794375) (lf 15503794375)) (node (lf 942183) (lf 792723705108496420) (lf 942183) (lf 942183))) (node (node (lf 14027071631) (lf 3490077) (lf 14027071631) (lf 14027071631)) (node (lf 4362477609) (lf 1080956277062172700) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323533) (lf 1004396184921784334) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 7231916400593078714404) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237127) (lf 3359055) (lf 1237127) (lf 1237127)) (node (lf 12416508055) (lf 9297969747952281223198) (lf 12416508055) (lf 12416508055)) (node (lf 679955) (lf 2097247) (lf 679955) (lf 679955)) (node (lf 16040943823) (lf 107763951239216) (lf 16040943823) (lf 16040943823))) (node (node (lf 12953329817) (lf 3408255) (lf 12953329817) (lf 12953329817)) (node (lf 140200686117023) (lf 7600959377255090946100) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007709) (lf 8707655913298387664908) (lf 1007709) (lf 1007709)) (node (lf 13724936101521842143284) (lf 8781695128555888640080) (lf 13724936101521842143284) (lf 13724936101521842143284)))))) (node (node (node (node (node (lf 90119) (lf 139104664461493) (lf 1153052362060709992) (lf 90119)) (node (lf 303139) (lf 10939990040) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 8265069185507607035956) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608356753915930) (lf 101164465455116) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261111943) (lf 140204578889967) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 918817891967795224) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 8265060189303468556360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1044925284241702948) (lf 1876163) (lf 1876163))) (node (node (lf 11879587981) (lf 3490079) (lf 11879587981) (lf 11879587981)) (node (lf 12953460905) (lf 12080021532) (lf 12953460905) (lf 12953460905)) (node (lf 8707854109071898132676) (lf 122606285127700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 1153018272636338212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10330573028832560988180) (lf 3244369) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107989974287270054) (lf 9297996769550045495326) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 134152230699056) (lf 1974385) (lf 1974385)))) (node (node (node (lf 872488965) (lf 2023655) (lf 872488965) (lf 872488965)) (node (lf 810740302977712260) (lf 10940039198) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 141300197744825) (lf 9298023806540972556346) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321741) (lf 8707601871202370748430) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 141303419248833) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 7084360455804573614104) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 140749300826160) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 954873077803057180) (lf 12550840499) (lf 12550840499)) (node (lf 131405532717199) (lf 130856850292846) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 8707718976887310499876) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822190145161576596) (lf 3408225) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526441) (lf 131951999451166) (lf 12953526441) (lf 12953526441)) (node (lf 729171) (lf 1153011673687425032) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 129754318340146) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221601413) (lf 9372081034555501134010) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774343) (lf 12886237248) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 9371954898024021098554) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 8707601874500905631764) (lf 778319) (lf 778319))) (node (node (lf 112159649513604) (lf 3514795) (lf 112159649513604) (lf 112159649513604)) (node (lf 1351139265060569100) (lf 9298023787849274884120) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 13758980235) (lf 131955623329876) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 936856485370658884) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840614172431630340) (lf 3309881) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1135020364117164060) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 1071979318270083114) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 8560226090190170095654) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12550627467) (lf 3342697) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610995) (lf 7600923341861002149928) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023641) (lf 129751499767816) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 134153170223166) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1122313) (lf 1153060609606975724) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 15033720928) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377182341) (lf 8855365002464456196160) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441441) (lf 107762072190996) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13892837519) (lf 3178773) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 864777994168942620) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939107644646129676) (lf 1004380791624548364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243881) (lf 7674593222366639472676) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1677910023) (lf 3227973) (lf 1677910023) (lf 1677910023)) (node (lf 828761849185206420) (lf 6862945487022662680606) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178579145) (lf 13959323728) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573198) (lf 8707718980185845383210) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 8191075032088930599054) (lf 3449251) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1432213955031851066) (lf 8265096200508301541416) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6510288921) (lf 7231862344203410636812) (lf 6510288921) (lf 6510288921)) (node (lf 2007157) (lf 17181802604) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204357) (lf 1135041812513980596) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 92369915805724) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 123157382692916) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 114358605185036) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111941) (lf 9445881521099197104318) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 7084261376612771282968) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 8265069196502723313736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 792724804620124198) (lf 1892547) (lf 1892547))) (node (node (lf 14027071625) (lf 3227941) (lf 14027071625) (lf 14027071625)) (node (lf 16174817457) (lf 954865381221548060) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 116009483894820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 8560118002699601379364) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715631349911) (lf 3391829) (lf 101715631349911) (lf 101715631349911)) (node (lf 1107989973884518550) (lf 8855301933377975222302) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 102762974726248130400632900) (lf 81372987424776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 8560226095687728234544) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409392645) (lf 8389615723) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 11274616867) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115288670369) (lf 8855337977568157040698) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624270987) (lf 9482770506746634698944) (lf 13624270987) (lf 13624270987)) (node (lf 3288686629) (lf 98966247473176) (lf 3288686629) (lf 3288686629)) (node (lf 128107668971721) (lf 131955086458956) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564549) (lf 140749837697080) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013756563) (lf 3244337) (lf 12013756563) (lf 12013756563)) (node (lf 133603213615283) (lf 1135017065582231580) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 1004399484933111844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 6789194543922755797030) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 9372080983420424912926) (lf 106115288703129) (lf 106115288703129)) (node (lf 729111) (lf 8560036922513145774088) (lf 729111) (lf 729111)) (node (lf 141303419363561) (lf 114361557975096) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 7231862348606289805445) (lf 1711436586065756268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 13423370312) (lf 15503515783) (lf 15503515783)) (node (lf 55531042086981) (lf 139650460008506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 93468420816916) (lf 1827023) (lf 1827023))) (node (node (lf 1215988393071165446) (lf 3227913) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16040468651) (lf 113259898847256) (lf 16040468651) (lf 16040468651)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1062963872007028816) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190661) (lf 3244351) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530132) (lf 14227767324) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12396716473473078771784) (lf 14161412144) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104127590605) (lf 6789203553321033809962) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 3309935) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001260109995) (lf 105564391079976) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 6051198665889813790732) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 129755526299716) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 40133852209157) (lf 1153060609204256988) (lf 40133852209157) (lf 40133852209157)) (node (lf 57728185999397) (lf 16912769148) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191840) (lf 130851816718356) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 10805698701) (lf 3408153) (lf 10805698701) (lf 10805698701)) (node (lf 855780697633505422) (lf 1080950779503951900) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130305886871749) (lf 792710505801580556) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 6494019616045590200356) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671562903) (lf 3375433) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296204436) (lf 8264898036627138740254) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174948557) (lf 15839420524) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735783) (lf 1153019372953288752) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8191210140077751713934) (lf 3391869) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 138549740404776) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564368537) (lf 8560036924712169029644) (lf 14564368537) (lf 14564368537)) (node (lf 68727329300565) (lf 8560226103384309628990) (lf 68727329300565) (lf 68727329300565))))) (node (node (node (node (lf 1204359) (lf 1135041811574325428) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 286748) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 9298239976024551850036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 134149814779916) (lf 2056403) (lf 2056403))) (node (node (lf 110512261243017) (lf 141304359002337) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 9371657641756916432920) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135164195684672269221896) (lf 9298113886230101524552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 1062942981286101034) (lf 1925283) (lf 1925283))) (node (node (lf 936836692953890952) (lf 3211559) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 16174686377) (lf 918839882200645660) (lf 16174686377) (lf 16174686377)) (node (lf 61028331806735) (lf 122607358967856) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 104464611000356) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307817394325) (lf 3359063) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638497305) (lf 9298077834343338311710) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771093) (lf 1044923083607834632) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 8707908134668730171440) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630683653) (lf 16980599027) (lf 4630683653) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 12080021539) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 869299194036617376) (lf 8855364999165921312826) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8389369885) (lf 10738630676) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3195139) (lf 1155085) (lf 1155085)) (node (lf 7315218469) (lf 7822257240352062128152) (lf 7315218469) (lf 7315218469)) (node (lf 8560262138234951729288) (lf 116562057658446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 15570567272) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509587) (lf 3277107) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929061900174174208146) (lf 1008918473160097820) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523156041) (lf 1044957720103157796) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501035) (lf 8707655927592038826022) (lf 8389501035) (lf 8389501035))) (node (node (lf 3959660571) (lf 3228003) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 98967321215016) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 96766150443016) (lf 778263) (lf 778263)) (node (lf 141303419347177) (lf 17181376568) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 9597689991) (lf 1711436585663037532) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 13826023502) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 8855337980866691924032) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 96766955749396) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961593097067773902854) (lf 3195149) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243151) (lf 123155503644696) (lf 12819243151) (lf 12819243151)) (node (lf 59928551710733) (lf 9372081019704308629600) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257863) (lf 1071984265401319528) (lf 15638257863) (lf 15638257863))) (node (node (lf 810731505810817156) (lf 3408193) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 1135030259721961500) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448525) (lf 140752455090226) (lf 14027448525) (lf 14027448525)) (node (lf 1135039063399416012) (lf 9002839863767970807850) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1279072873654419468) (lf 3457393) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1126004372998013082) (lf 109962437656616) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1630359) (lf 7231790286609372577804) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 130855843250256) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9740205152082650513412) (lf 14093884496544902398014) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727649128457) (lf 17046683715) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912860231) (lf 9298167925027583557696) (lf 6912860231) (lf 6912860231)) (node (lf 876645) (lf 8781587009179482718228) (lf 876645) (lf 876645))) (node (node (lf 11879440521) (lf 3391773) (lf 11879440521) (lf 11879440521)) (node (lf 1071961176731336846) (lf 918826688060915740) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912724033677) (lf 14966423564) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960348811304) (lf 6789194542823244169252) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1237139) (lf 3391821) (lf 1237139) (lf 1237139)) (node (lf 16577405107) (lf 7600869293167915466782) (lf 16577405107) (lf 16577405107)) (node (lf 16175079633) (lf 16376389748) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 8707691961886615994416) (lf 17114734831) (lf 17114734831))) (node (node (lf 12953329823) (lf 3539325) (lf 12953329823) (lf 12953329823)) (node (lf 17114341567) (lf 7822284277342989189172) (lf 17114341567) (lf 17114341567)) (node (lf 1008925627771322520) (lf 96766418878476) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13724936101522781667380) (lf 1153035866970128452) (lf 13724936101522781667380) (lf 13724936101522781667380))))) (node (node (node (node (lf 1335443) (lf 17114783987) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 138551552344092) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047669808) (lf 7600923351756606799930) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056347) (lf 9003074034455920082956) (lf 2056347) (lf 2056347))) (node (node (lf 2885787659) (lf 141304358772929) (lf 2885787659) (lf 2885787659)) (node (lf 8560118009301034123400) (lf 7527028270378879615000) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 138551887888456) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 936845490254381104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845490254872712) (lf 3326247) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11289920815357093109794) (lf 12885426204) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 100949364644900102929465358) (lf 1826976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 129753378816036) (lf 7181262891) (lf 7181262891))) (node (node (lf 119309428072601) (lf 3490139) (lf 119309428072601) (lf 119309428072601)) (node (lf 1405154423310975000) (lf 116558836432926) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8117540287063797563540) (lf 6493992579054663139336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992432) (lf 1153052358302613552) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 11074084997) (lf 17114816747) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 12482723875) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 116560715481146) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14832804045) (lf 1071944682177413140) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167620109) (lf 3285391) (lf 5167620109) (lf 5167620109)) (node (lf 7315267597) (lf 7600923333064909127704) (lf 7315267597) (lf 7315267597)) (node (lf 5302231115) (lf 138552290541646) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 2097312) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 3178809) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 1144026463994478620) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434569) (lf 1004399485335765034) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389501005) (lf 114360350015526) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671579283) (lf 3211625) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 9297996775047603634216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 103367511432038938879508502) (lf 8560117987306438590472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347121) (lf 9003056044246666379320) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13355835527) (lf 141304224719085) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 14228414548) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 97866467393556) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10671480967) (lf 3244303) (lf 10671480967) (lf 10671480967)) (node (lf 11476983951) (lf 138548666662936) (lf 11476983951) (lf 11476983951)) (node (lf 59928551661581) (lf 1004392885984198664) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 140753864228980) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087250813060) (lf 3522881) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 16912449564) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353743) (lf 14966833214) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 127554758180906) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960982613777399822) (lf 3195253) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 8265069178910537269288) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288981) (lf 140748226920460) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 130857453863016) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10268778631) (lf 141304358985967) (lf 10268778631) (lf 10268778631)) (node (lf 92919941079177) (lf 756688302966538264) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 9372026958916594040896) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 828752502127525924) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14027202703) (lf 3522845) (lf 14027202703) (lf 14027202703)) (node (lf 7583703081) (lf 11274616860) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 1004399483456716814) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108608430249) (lf 7674638258362913259556) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253401) (lf 3408207) (lf 1253401) (lf 1253401)) (node (lf 16577405095) (lf 9371756724247253647390) (lf 16577405095) (lf 16577405095)) (node (lf 1745107) (lf 2097375) (lf 1745107) (lf 1745107)) (node (lf 17114718439) (lf 114361021104176) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100813465) (lf 3473791) (lf 15100813465) (lf 15100813465)) (node (lf 1564859) (lf 8265042163909842763828) (lf 1564859) (lf 1564859)) (node (lf 761883) (lf 1153018271025725452) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 1153049061915164752) (lf 139104664576213) (lf 139104664576213)))))))
set_option maxRecDepth 524288 in
private def p43993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27bc42951898c7a461e41d8868a30b25544ae89fb135e24044d681dd0bfe196a875d0eb03b9439e87389f88833255420c51838ca6101480950db880a436a8c0c65107fa07a430f888ca27744ec480517f907e20f434f517d8086055c8bdc019018d45e62c1883d0fc945de073852ca2eb15fc31f85a0a2e715fc2d0517188ae16728b7c6b50ea545b605b81d2a2d715fc2ce5169935e26b28b3c7210f4e43228b2c1b703a1458e0e89161a1da23ba8afc1b102ca43840ee48ed91da061a8aec1652225456e31e8868a2b324044fd915792aa1072853c6d30d6a429a8aac40d1f91454e2d7865aa2a33eac7928e73067606547db514f8ef61dfc34f514d881a22328a5c2e107a145263bb888aa28f04f487dc57b21f5451635b8814a2870c9c1e851419062214289fc32707a944f63b5876f0d3d44de3249136a27727ec4d250ff8c9243fa89cc65307ea05ec0f451378cb626944fd90ff920227e487f51018c6e440289ac9af11fa0742899c1c101b2079a881c5e30af6440a898d00f225f106c4d689af12b944b64fd89f8a2570c9c1c451299076449e321874d10d544260a19108a23f1004329911ea24b2694807512384964486154869ea23f05ec809510187c6440288ec24b071d446e2ff8850a233179c32d511790ee27e44fd8955083544564f889eea227192c1ef81bd03b944464f989910b25443e4ca89af13ea21424c7c49b12e3263c4f88970a21b2144885d039201d26464f38990a21318c4883c57b0bbe164c820900ea20b192441590e310ee27bc4f889fca207164c0c3898f13e223ba880c6491056438c4f789f1120627f487fc1dd0b7a21da87ec403111943ee2c990f99322279c47c81d0a1ef1b4c44550f590a2196c81cd03913dd43ce0b981a6a1e31f9c4284907935e241a877d03b03a143b64f888f6a1d7106c874c90121cf27ec4aa50e582e620941c450e390562142870c1d121bf240486ec9fb11e9436e0b790128eb719343ad50d9838207a2817c63f08ae167a48ac4cb205d1b8603b891513d2232a36fc6e10dbe176a86bc84121ab209444650d38d261a5c0978336a1a3010c06350cf8d86166c40b50cd8db242a2865c6b70e15432635a8754a18f094438550c58e4e029c15650c381621882860c7bb0d6a1b64141870aa17b085485e50bf8d86203a332c5c50b8e199285ec12b06ba41ba85dc6390b4142e6310900b09e2031a4b5c9a312d5242e843890aa16f031c85ac4f30a0a1882859c12b2163010c0ab50af88fe008a856c4430b1a114a855c5ed0bb542a635a870aa14f1e9c38650478096411a4e0c9e5138142963908752a147071c0e28022a1430fb41e848d793d6235a84fc64310d122d645a8008846b08243688234a13b08f414f509b838a0f5245bc8b7001142663608752a12f1b2484ac7910de1277e4ef89eb137d424e841830488e311142818470a123110c357858d08a9423e2f685a0926713fc277862091e727a449948c983122324479486f8c361432433c8670c1e21ba846c44508e1422e369870c8ff7110c22a87fb211325a44f0c9cd13c141a61079068a10f27a448a49bb841e0134363822c92331b4c38548bb91762462462c67f118a26ea294c44700be14a436d8486a10b1c8c3928620a10724544f4892c849f1a7c011824f0d3e008c413908182fa0e3283fc7df101d248e4f58922926f24cc4f489dc863b048c18e48bf917e24da83ec445009a1b1c236507b888a0134363846e91d7082411a48c3828e230c475492193d2248283cc7270ea941de48b893593d624d2288c5c90719142e288860d0a1541d6263850ca0e717d425c507191b2259e4f28966a0df1f7c19b423b841208ea836c20f009a1b1c115490f93ca243a835c73101660ab2834c6c50fbe0cdc007822e936f22ec4db867e8eb718e42f5866c8eaf1d5c341875a846f082c02a8236a0cf27ec48050658da61c22831c6b90e11418635f8864a0bf1f7c1ad88128977014c25d505d853e0a6435d8708a0b702cc31050598d3e1dc43aa46658c9a199c332888b0c3614aa82ad0551725415e32685f10ae619b282acb710dda2e9a389c7c30e231c4c3408710a0a719342bf85eb0bb5368e12f82531b4541463268553098614b2818c64f20613ef6255849f0bb53dde7bb879b0f323ef27bbcf750f2a3dda827c72b0f09413642288430d3d412e80c81ef2093070401144bb8d9e08e225ac4bb0b8a12d2823c4450b361b0c238472b8e561ca431050458bea06a2821c5f5035541064d386f993e2263a37bc6f90cea1bda81fc6310b22073c81ec99113ce23e281dc8f7207327c44d35037897e138a4c1c4cb0a65231e4638982a06b0ec40a981a88b6f16f42db8876a067193c23d84c30aa214b22acc64d0ab240c623d8530a05f11ec32685590a5940b6420888ea05719342b2863b0cd540a641d886ca04f1944412884111260b9c1eb50259b5236d41318db891db24044fd88eca047192c0de883303be408643b901f920e26bc500501d836e0ef20d6c7310c41068e0d685c903450f4e4b289eb13090f461e9861f07a1406e364871d0ec940660ba81bf03dd405e35b8708a02b1d1c3a7869ea027070c0f45011947a28e434f45f98f1e1e2c7ee45a98af616a42fc8592a01f19142ef86250cb540362f38656a01702940548620a0131a5c3418049045d) (q (ReplayFast.packedGroup 6 0x15fc2d2459f8afe167a2d1c57f0b45133622484cc88d71114235446d888a11b2296c64f0a5919ce3268672890f111c24342ad84260ab2297c64f0a5d14ae327852a8a63193c29845338c9e14ca449c6511125222e328888a911f19444474337842a0cda0f6c65303d9079e32981e683d3194c0f441eb8ca607aa446c651111922463288890a55317c495451f7880247da8dec3f7237945e640f9178a18b084c862506b842641aa815c5f1205540663299018a0a303a482852c582f6102c0f7c65303dd4b0e23e85daa01b179c322818923164032960c4c30a19232646489b0a57f092c37152bd90be142a95dc56909654ae6346870aa42b15fc4029214a1ef208c87b52b7900a1ffc89e52b58e86470a959c6d50e1d4ac61a5834d1e194abe4a58902a55b069c0d5814b239544ce3299132a55702dc22587350a1544463f99110a553193431d85650cd94a9e0b99044a54b18dc8b252958fe64a52951c9f512f726bc4bd51118af618dc88852a1932a27d28cfc64d233d4a7e0d881d0a53b1aec386529b905618dc42850f58c8a43d2888c8510286444287ec651108243f24b8c97109294466322911881b3036406f8022a53312d425986b70dae1c2a94bc89b23a94a5631b90faa02705bc809465b8c8a196a949d16303054a461d2815323b54a3e325816503b94a36318813d22c94a2e29e924aa333083c8cc5289826645ca943c839106e1a7a942c5570a0d4a0e308861f10d925ce4f389728b2315ec09e9165207a1642940d18b030549ee3a4927aa4ff17a40c44417a4a2105a4b0c9b122ca23fe4b088fea44b18f4912527d8c7a46d293dc7430d3d49e6072811ca293225441a9148a4ef193431e88a10cdd27e64fd864913f221da93ac835112a20948a4c651229149ce315883324e306dc1f29137a26e49be2d790218b5a4082936c16f0ca6184407281e6a36b19340fc91b4a4d720d444a90d4a4d304242835267906a453632888252299496e0b781f124b545de329847b0aba45da92dc653081e496a931c65324c5499641a90d4a35f17bc8d750d58ca6103c86a5263882207a2930c0c50045497e2bd8590a4bb12fc272525b81ca07b22cec59d22e211743aa52598276487c21052578c9a15dc33552558c6204f4881525383a249468768956a49f274c3d1524d8c62481a925c475093149260ff9056a48f083c1b4524580920562921c14303a148c61b4923106d543ee0a190fa918300244d188c0a42f100c90b521b9076486a920c62b036246563259194a47f0c9c1ff818b038a071c0a751af901246ba91ec393083548ee0b281868b4315fc32085a0a4730f8c20d521b880e486a91bc32706d1475632891d4a46b0ffc0c552338af604cc2c948f7934e27c447b81d2a4630124115522f82e6176a916c0930bea48ae0b981a4a453175c0d24995935e26524bec9fb12f9489e3698784831720ec89f4183831616bc0c152259142470286dc64d03ea436a90dc6512435488e30285fd03a148861a281d0a43f061c4788958a2e315fc8b8502f8afe40ba90ec4590a15486e44a8777111d48663d189d793b2275a90bc3272409485622e859ca11f15fc3208809211d4846200817b2421484e0d781d0a423070c907c65301ca07ba8dbc5e3236d46be2bf8641235d483616f838ca04b3cd413c9024a417190c43549ad935a26bc4ae8420a4131d34321886ca40f04f40e850eb8c9643aa902c3a521c943a61ef8165083643a48895203a22a255a900c637027646748b08186a04f100c0e1902723ed47fe1f290218c92408288bc649222d47f61708384a3f747e41b5880310161a7a8fcc155029a008a8fbc65302f6070c0f751f5836e46728f9c5d70baa0e228f8c64110d947be451830f087147b641290d78ca2435a8f5c4c30c41435e20190d71082479c44951e98296008a8f3c777116547963ff869e829f05cc1d283850712171c8e582490352053c01151e387d6193444f90d6a3c30f441c3c2c9070b0e142ec8386a3bf23f44d789f4a3bb18c409e81652205408681081dca37b20948de51db82e617bc0d351bd8ca222648de51d98c1e18441ea51d781c204728eac40321ad439e873841ca3a704cc0e851d1880644aa8e7c9f111ee0742821c0932085473632688a72369472e044807f00454726418910e929727c44a551c78af611342c751c58ef6470a4cbc9fb132e16fa8e1c81f10461a7a2d0c5ef0b41470632685710be219aa4afc96112bd26064ec8980a37f1d342b7850ca37b20d444651bb9012190443451b982661f9c1b551b7827a061a8dac5770ce146c645291b0a027194c2049012a367225c8d8c63d0cdd46be0a985a0a34f41348d351ad8696061232bc5e50a92195a8d5c0e7206546a62c18620a34f0ffc1ea83d7066644828d2c6d90e19468e8058022a343158c298519f8c7615ac335519d827607428cdc30d08713b1e2268ec6a3331aec11450ff836220ac1f290dd83a2437487f513983a243744fc43ef8ca60fba86cc65307ea436402b81eca1b3194c1fa913921b206fc01143ef87de404a8cbc0e9206544663159118a2a71d7417a490192aa25744fd89af120226b48a981dca17715fc85d5195a23205944d881dd12132584484519387fe0e228c8c63b0ada19b28c7c61f10d1463631585e72232061c8c5c9a911e3279c47849ef93e2) (ReplayFast.packedGroup 6 0xe9c18a8438a7bb1ddc44853db913a0fc49ecc77720594f5e1f68438a7ab189432c53d38eea14aa9e8c7f322814f3e2268fcaa79b0fec3c18890a79717640f75081847a42041c28331004544ae2e485c707d644aa9e4c1c303154f1e193818b06d60da40949244a78b06f41f28833226d4f0e36093c1808a08ba9dfc307277b08f414d408f853e021c04780228e0b1bfc382869ea77708fc14c53b9859210e28f0c32723c210e29dbc99d12d611429dac327276721041ea53b18e5a1a7a9d7c2a907ad4d661838438a69f06f49ac491392da244a81bd34f206d4eb635f846ca75706c40ee53a9890e176a9d3c1431ce5408e81184e4a74b20c447253a390224e863f981431ce1126e2c6849aa73f1adc80b939d8d1a203a8c9c32723254e6e94f9399a076196a9cbd1690cb54e563ee880ea7271d343a4846ca7232104449538f8baa12e29c6c17303554e2e23d852aa54f025c1d592a6a713269c981d0ed222a4c0a9c3c60109c94e164fa9383a2d2197295ac74925694e0625f88e4a6ff1d342b787d4a6fb011c235537b8bb2069a9bcc61d0a194dde02386c308dd4dd623a92d6a6e7038c011530fa61e164a9b8c0d903dd1c6638c88e4a6df1de44d9536d847e01929b5c09103554d9e32985d50b964d9a9b4c3330fc94d9e44981e50c414d96363908ca6c726044d553618e421d529afc89724c94d762ea8532a6b7186c436498f889a18b44c7925ea6b30f949475357808e11b29aac7790a554d4e2ec81e8892f25cc24b53518c5e04fc3f98592a69f112c099859ea69b186c287534b848a209c3715349816e143a9a3c825081e224a9a2c4e512f223ea9a1c01702ad4d06420888ca67f4a1c31052338fce48ca99ec3a325c94cee30d850d0a0e011c2375339a02a1314283533790420cac3f253358c0221d2999c60510ed4cc615383d6a4cf225c93350fb8bd643ea997c1c303dd4cb600c8156a6571a3440648c7918e27d2944c7e72511149e395852709994ca623d852ca64f20d44585325898e1422991c4750a394c864cd89bea63f0104235531d8d7a1d4a98dc0a3018d412e0be904a922b037448a531981d214ba95ed17108ae4af298bc0e902394c560b281b103b54c4e3bc852ea08341042c753118c56196c0d889a520ce076a987c6f9134e196a986c61f1125264e226925f09c225e44c9530b934e19624b8c62d089a25c492f5309918e276a983c17500454c164158876a607488c4284ec9889a3b22980c9f310a14bfe40485a4a5fb1b0c2364e75889a39d240bc4c30a55204640b868510214bee0ba8130a5f3102c97352f78b4a41f41b752f591822672979c82511194bc644b91d4a5df1ae423652ed8f12146a975c63722814ba63ae92e7847a0bda972c23d071942061219080a5c7029c06352e1a3e612ca96fc8b323a94b7639682aca5b70134363822ea5b320d444652b7a56e222a96bc4bf0a354b5687689b8a5a718ac96452d1864e0e12967c4e10c02214a966c04b08d94ab6261852ca4b308f41c251a189d618828c6c51b0c0607428c2c75f0a35457e35c846893e327c43e95147826645d2886c03d0082167a883c17d00b6176a87fc1330b4543ee31c866aa1b301242d150598e6a214a825c177004540fe29d8739206b138428d902392fa25d26d1c5ef255916762bf859c93f70e5492c49f18e4241624f5c63121f527a60bd90d893cf18a488649e58c6e43fa4f1c64523192766322918493a3192c8af49cd8c62451a480c64512011fee35787fa9397194c82549c98af640fa4e3c625220d26e631b919c936b0f9481149b38c9e468218ec25d1b450836106831c8977099425d49af8bde40d20efc64b03bd08ce10482328cbf191432f4325841a0c92190c20d06410c7e106831e8647083419142a584160a92228c44308a1114e221845288ab110c22a451d8c8e14722c9c57b0b25163e2bd858e8b2b15ec2ca465d8c8a197243bc64910ed076e32581da83c3192c0f048798c9221e243ac64910e9148632385208a37191c28d451f8c8e147a10ec207043926664d789988b7f26bc2df48fd935e23f245cc9e51171233e4f288ce928727944a1499b93d6266a45bc9eb116d25964f5896491d327ac474490d93d624324d1c9eb139125e64ec897892532764494493b93ce24ea45ec9f1117925de4f8897691cb27ec472412593f604924a4c9fb1291254e4a989d09343254c4e3498b92a6262a4b6c95312d926264d1898891c3268c47048d1934623424a8c9cd12a125164e689448cff27a433f48b593d222d24cfc9e91395236e4f488da903b278c40e467f936619fa4cec9b90cfd266e4da867e8c0f26843034999933e181a472c99b0c0d22f64ce86068b7f26642df412591ca0492004c8bd001122e645c8008a3ff20cc0de91fea5971b3c11cc2090471195e322865683bb192c0ee52c98bce19663228658a58f006419b51718bda18fc8b8487b8c9221ea90ac641242943de32890f6a32319348c8527d914249f28e6c203239946ce32891b2a36319348d85091806e424282fc6c520bd41be10a906ea0d30d6c834502d8ca240b24c1c64f130508be107822e845b083c1164469888a11a2237c44508dd1f962c187e4826316140984229841e08a2115c20f0455089e10782268ce31934338466f8c9a19ba336c64d0cd919ae326866a8b4b))) (q (ReplayFast.packedGroup 6 0x1bcaa9cc2051a3d2f0602a952e977301541194b6797722d9c1f18bc0aa6f015411c5535a10e08caa99c6d30c9e194439087a70f0954c61d281aaaa5f1b4411c52cb80aa4b2aa96c3a1071954ae0d8862b039d54a60d48204a7ab177c9ea5527a4e62be2a92cbcb178e14e45e25523919e24baa90c2392a3f1bcc6aec9a1123d34de69b8d5d1a9609ac6984fbf8be619ba6aac3471e4534de69b8d5504de34ba69bc26704ea34da789cf131f7e09ac7bc551d84d609c46da551b86d2166c1b350718066114483880c0aa3312a483e551780ee54564b688d2994b0fe4652551382760e5c4f155118be607fc8c8550f88ea14f428e550d8be608040d34ca583ee518a648c30d03fa10da644cc91191214f46524c858a8e3212643c53b0a7e321a642c5410a923212648c5390a863242a85c4610a0d4cfe321933eaa13179429e8658aa0f04a40558022a94f1794a53550582f60fd40fb81ec9f7715043af8fbb10ea16b42dc865926c6146a7ddc9ff140226048b4851b0b561962044c5ef011205440d24fb98c5644bc32d44ad9bee3be41608f8288db010435c84ad08d93dce7dd8f730f2e3ee2a81c7272a031b043aa4edb9db63a943cb8ed6a9ff011406354fd8202043c28454fb93ae26aaa7cc6410c864232a7bc0ef05dd532624487089b531afc36188669b3b36a4135825f04ee36726d4d4c904e209646d454f5a9ea3e22a64d4c91b3d53d679282bb1c3153ce7af8f1d055e3e02a78cf1d1c220aec7c054ef807a0262a6ad4d51e4953b678d82b51c1d3e8ea768fa31be60adc6f24fa385723e8aa76ce131e3e0ad47b054eb8d82219aa74c00d00320562a73c00b002e0562a72c25904be3be2a71c7a7215153861d69358a9bf007400980c6a9bb072431054db9ef63c5c15e8fc4a9b31b041154dd7806a00e40188dd6a9af07cc0f4513b8bbe44ea2a9c5530cd5535670c94d3856a3d92a68c2012361533e3628228a99b501c38554cb9e36383c15d8f7e9f470b047784f09808a089a700c2af05660ac47848fa327863802830c641100a41848b549eb836e27aaa64c2651dc144d69fd91f4927b0a2c113434f869e44d449e54c780320572a62c62b02764a4aa61c6c104515306021815ca97f18d405f81d483af18e42f5866e839b07342ff81d6a97b19043a4880510c952ee3138658a9730ff495b54b78c4e151c32c54b58422083c14e54b380921692a58c049009a167aa57c68900221a6c0ab880f22e552b622b9446a56b21ac95a8868a9573e540848dfea86750cc4d354a98dfa1dcc3e954a78c521962a52c7df29471af440754a18bd618e4a4dd16b293645caa4fc63f0b4952768b9916b0256526e0258156a933183c30883d682f340640bc81ef13961874241852c82f3175c0bc852d292f132c011502f8bda40baa4ac5ed0971524e3458708a923010c023859ea91f02040708114a56f51dca4452b5906a4ad495b548d8d6a0a72a45c23f05dd522606c9049a8ee07b40f581792091521e8e18890a90b036c0708022a907022c0408022a90345fc8e2c88d238a223aa3fc5e70cb54d4e0fb9352a8fb186c28340e38906038c2964ef3857a3bca5bbcb750a722ddaa23c095288d51ee7548e3706823a02a3cc8a3224d4abe95783bca8ef06fc0ba81e8a8eb1fcc4e3530f8c4a4c3a489c91308a14bee0df92faa8e70594a1054718de601dca37c8d1138951b64d39118a8d706fc3105103827e440aa34c83b07a9519e30d888ea8cb04ec71b5307827a38da976c179260d46162a284bf08ea46124c9c545097e4bb44c9546381ca07aaa2dc63b28b551861f6843ca303227c8c0535387f203940f65181a6a619bc2e385c923014d4e308860f07fa4d4c1fe888ca8bf17c42b98672a8bb06c4947545b8ada19c2a2cc7391062214aa2bc5f10ae219caa2ac6930ea9514e2668620a8a30fec448544f933227d2881c62f2205443e8878592a89b0ab4173883f112547262f1862f0fe647249a8544b8e7e214aa23c7070aea12d2a20d4412892511c7a45449855e0aec6f95447856a37daa20cef928823bc2a22c2af057a3d82a21c2b71f0551061588de4a87f0124a1ec6c5045d23b60b288ed251d50ee2fe865a894712bc25185daa8731b5c36a85da931f15144c75437a86a2b262ef85e30bc22b22a1acad30bce330aa19c97709c9501e35b9406a8633fb47d583431e49509ea138ebca85f1b04117542d889a497aa15d2a121c5509ea138ea8a853157c338542786863a02760c44d1d8150960db863703a54a7e315929ea8470e141ac8298a84304ec4f1541f900e219aa0ec1b703a54cee912863d0ad61d3499d9126a8370fac19391d8a83323c48db541791fa253289dd13b27a9057e321874d0a0d056e0af800f02b5505609e89e2a7ef18c49fb900ea5d3032497454138ade0462a08c3a726b1503e88a8902a81b27d447e89b8a3c30fac1d091e0a817239447a54098bc2264a891c80722454276183909ca80f1ad4433540581d614caa01c82b2221500633f8962a7ff1c9c84c50ef827a18c487753fda54a4fee81d9118a7f304f4318911927ef269c9fad0ed253d43be8779118a7e71de43e953f1904a4f729f7c777111d4fb6306866aa7d70e848f753e98fbe204a9f3c8f1030947be1f991ee8aab155429753e5889218829f1c6c510194f861d6829ea7bf) (q (ReplayFast.packedGroup 6 0x914851904d07a9264e06e84cb0a5925c623a86350bd2113409e925f12e226344be8992984718e42cf4c1f847a0ffc1c649cd8b3611ba42bc5e313991ca636987290d3d213e42785fd10ad2e3e39d87a0971b17cc8d94b8b874210da5b6c909140621e25b4c23d2a5908ee11d82cb2ada337c4578a8f227e4312457cd51115e350a547c3ed218911c602386bf08e10b2e11d8d51059634d411d82cb2ada0abc66f8d43218a0ffc89f45d181024eea165c64d0ca60b2c68f8d810ba1174e3b9876d0d3d17461658d1f0ba25574ab845d185960d642e885d30c1308f41c542cb971a0b2a1bccd0b1aee16346b242cb86f20b2c11543798d821b1469242cb809200fcab88d1e84770ce4328864d06f20b4416b82d905960c44186860906a60d7c1b088b10475182618682cb06f2550c68f42cb86f2554c16595331afd0b2e1bc82cb1a6a33943df8d7e86f3357c1bc8b6d0c1219443278c6d0c9a31e41888c7f0a823432304cb6d16d20f741bc864f0c2a184c329860905aa0b4c16483d719fa351c60f8b8f07ca35245c587c90a2e3512304cc2316da0f741bc85d10c9a174c32986090b860e341c783a506aa0d5c8b98205151d308e5b683dd06f20f9489f8c2496db2da45b682c91a2610d46a44b6d87ba54b25b4d5550c2a184c1ee82a307ae33fc2e885d316d2308c1c6838f06a6340417c8b6d1a6a03b415a8cf69a030a8c69d8d3519ca09646b64c2386f2185430983dd05460f5c16a82d31a02307c6b9864f0ca20c445c78d2b18d92e3e327865307ca2e2c3af8b8e983f193c328864d1852308460f83111a4e308a67fc3dd0ba2174c128830719fd34ae28b8d0d9a3e044c6b54d0386b20f52676d56719ed33ae175829e99cb350c15b8d7086f3549c1bc85d10ba6464a25dc20909752db66728d3504ae34ea1bcc4130c9a194c5b683a5040a0de25e8c213055a1a5401148af855e34d21bccceb082619446818b6d0c9a34ac4568bd106f222bc30985cf0ba21824676886d266e43143d487b70e9a1d243a182f30dc6537c051869f1a0f00440634ced882619445b6864d1a5622b4675836110be33b2675c4130ca2340c5b6864d1a5622b45e886130c121efc436836119d52f46329865108262db41d2864d11622f425b6cb6d0612347c6bf8d0d08262db411e88af01de04041798d07053d343668185d30ba22db411e838b0652085445785cf014e0b2c17182ad1a3e1a540808065053201140114b6d882622bc6868d7f16da34b48628d3106b6337e6b88d51057a34d25b6cd1f19be340c45785d10ba60e2caa482eb1a0235cc0848b6d0a2e35aa696cd030ca6104c1c08d0d1a3e35fc457864d0ba6170c077810105e634b4698835d2a5134b6328864d0f5222c2692cd311afd337e68f8413115e34946bf8d2d19f6040466f4d2d9a6e011411586c10d8a34c2692c107115d344602294d89a07340c17e8d511a1b22bc0838d1e9a07104c2e885d31abe2da467fd2e507462da267dc6bb19f301141154cf3935a403a11dcd0d1aae361469e8d031b06048c3ec80550da20c8483b823a99db344469282bd1a2d33ae1658d111a4a0adc6894ce79a920ad467c48af915e34046758d1f2a4e22bc2098d5b19ce03d4676957099d7347c4578cea99db0d64aa44ceb81f634025c6c64d0ca62e32191c7d90645339e6738ceb19f634bc15882e31a5933ae15d82b519fe0b8c69f4ce799ce33cc67582af05c633b2457c8af2a4f347c2099526915f22bc6bf5543821a55c41ac9542aad71adc3875563837a4a3aaaec64d0ca6558aaacc6bb2ad522be68f88af2ab20324209955d2ade1b0432686532ae600fcab1822aaae7194432681190f7a22c2ab8c64d0ba6194c2e19528aadf347c457956d99ee55a669a82bb1aa1557667b84132ace5574ab4556b85265592ab4c5d10ba634c41ad838aaabb54cc32685d30ca6170cab482eb0f9e043caae8d30aad31f0c35d82810232559601f822a915f556420988af2aca550aab3cd35058235c2ab2c10d0c9a194c10286130ca219342e986090b8606a41ae955710d922be20986510c9a0c4445755438ba2174caa1555999ee55646adcd5b1abd558e0488204aab355646bf556180ee24464688910aabf1c34aadc68b0ea9556608684130c9a174c32985c32ab2556c6988d352abb0d94a944d318c2618244368d30aab7104c328864d2aad5566328864d058235c4aabc7bf1161352e46d80d09a63194432688ac99c71b64670c7b72151337e6718cdf1a5e09b46704cdf84e6099c66f4ce39a9634c41348ce2aa7306541025527874a549a683c7af2a650936347824d00452e361d29538951f194c5738b8d151e04f468355559afe10d468f5553885210ac695552d8ba2174ca96501b8a2e406aa93c64d0ca6081289fc6150c2644fa5f2c10f03512eee028807296db193c328864d0ca62f7c5b68bbb2a4e2f92aa8c489099e15e2485c90b1781356e6ad8d50aa9f0244aa6c23d053136061d882049a4f1d7c2a08d2702263602aa5c62927892f461028d2a96e718949e24b698ca2194c5b386510ca62dcc5b483e517a12dce328865307be0f845b955498ba2174c174838aaa8f472c0d452718c6e20c4938554580a654baaa1c2d1071555060298238aa67194432688b09adb54cc6b6553fa10e23aa6adc4151ab554f63c8953b8d92) (ReplayFast.packedGroup 6 0x4b5aaf4c7752bd14e76340939caca33c347d083411cc1593e3438699101d593636e829eac971a1c347870aac931a243488708ac8f1a1c3478708ac8b1a24348870aac8705cc1c65641847a58fe1c6838510420cda9b2c04d26c953366d48468a1ef43dca66563d86be58ee024822cac73025414f5637809250bab1ac6830d0a211ab19c12b066d58c634486970ea958be83e913aac5b17ac85d92fd184558ae82585daac5320ec1ec83d5151e109c435447f88fe42aaa2ac68528a9589e39382acac4b0854198824ea5ef202497b5623888210dc1fb88a8a5df129c977562184920e3ab0fc12b07a958761d3961b860e10dab0cc6c10459585e3c19390ac2b171c2e48388ac271f744235611847e0a72b07c6830d26203aaf8d5f12945583644f92f387ee4bcab05c6830d262032b04c6c519f1581e4129605847a580e1c2838d02ee0cdab00c249071957fe3618047211957f64128890abf7170c31055f98ca241ac0538621107e0ab2afbc23d05dd57d63ef95c8abe71af435f85a4abe31a143498750abdf0c3c22053a58c964e92af6c53929754dce074903081bb03749b955eb8d8a08b2af4c5630a5d579e35e880cabcb1f9c18d836aabc720d443555e187e63f22aefc5630ef24c62aeec64f08f642aaaedc0ad05ed55e681c91408ab7156cabc513da27a4f72aaac3f72aa95766418944a8a23171c28855d7a27a22741fd93dcabab0fcc21b53f187ee22749f8534187e24d02990c82f2641574e1fd8438aba314e463355cf83b6032429955cd81d20bda820c543089a410432c55c98d8a203a395c6210e56572282dc6511082416c1eb55cb8e7e213aae4c7830999508e11e9422a5ef45cc2f692f6ab8f4e54407833307a957161078366a13b0e9c84e55c385520a9c127459d90da17b42ce408f84260c1c11e82a9054e1c1404755c184420dbaadfc6c510d956f691d918b28fd56ee1d38c1eab73171c2e48c1eab6f44340d255b593ae256aad9c16523fd56c6901884ea8b318cca2c9203083956be1f190eb0c0a445a9c3d38710a556b6ad38eb8a70f17f49c355ab8e72213aad4ce9b1f1219a47bf55a79fce19a47ea55a587fe4b424bdc97b13b54b6644b92d8ab471bf4381917eab433f147b083b91f4d567e156959d8d0608baacdc4470b02176aaccc73d0f41565eac98539164952d634486910e1252d2acac6510afe190441a900aab2714dc2a18b40ab2342a435a955a85a30b541688892a45f0384124922eab1f0cb4098558d8d061a2c387413182da04c29bdc5c726f5562e0b88064ab1303849b6c47f26d9561e1888563262d5616a6182290d8a2192ac1c21504220e2aac0cf7d1f0e163472b52298b8a48a2917c47f00c9356e049922f1ab555fe2bd93098c5a22f203ed3090f4501ee03d800100f954c60b99530a74b06f49d2557d82e602441d581aaa5cb1034412817307564b92abdc0e92653157499455798ef240c20f5c1ed03d61724308866caaef05ec20581ecaaeb03a43c18530aae71d7c29d87a0aae3158433685c50b9214b430e81e6a85b18b4a16548f8d22084410986970f0a0bc27bbc309291d3dce7bb8f72a2071fcc881556f8c665162a26c0ad28994cee450933a931f17844c7551d8fe6279a5b4c3f316d10936108824c991332146444c878a82321aa7fc6b71231510e137951c9aab0d2c6aa53b5855e510a2bec403276904962be8124a20306c488049cd8d862732a71c6d329c5154e31d8552a9af05bca6b53c9814e53fa49ec03f127944ae1d0912aa4c705ec931440188024f229a8c5e326a10fbe0b783ee984717ac61154d18be653428c0c1fb230150fe1b2943ea42b17b490a5567907646eaaaec32f22f154361d481732a194fde0a193f6a26f20ac1f191369a930ef44a6894b120e27f46a454978a6214bc24194968f4b195c2a489ab13ae1e92636c3270442087c6365555913a10e21f7c1f307dd44f6411881f22fe44f444750ab8afe42aaaa9c53d2a9311d428d5543a0ce192c4189113037a16d447245278c4202bc29351d1904a4742250c5d70b921c1c3d884b880b7016c2508486a06b12fc81a503f897e18cc81f552d86de0d9c3ef880ca2234a543029110aa53070c329883b0c861882a87c4bf2a1d549e45281d6a9db0c3408f53d3861a10da9e7cfb31fca0d2478f53bb87da10da917c68f0d0e1c3c686870aa32715bc284510f8fe6443a89fc3f305ed44ee2f5863922d541de22484470ac203a42964ffd888a112431d856d0a0d3fee22284470d1e1a1c2f88573096212cc6c2c0950e15360e2b48d2c9b03111434c86870bde167c8b58153101d35de2f08a629adb3fec7c7878d1ff93596145822a9abf187c4354d0d8aea34b218ecd9d1a1a0c7477482691b5d356e22284470bea12da6abd4ed1eb935260de8d4787ca351643b8d3f8b7a077269ec013003a031c69dc56f02bd34de1e486209a6b0fcc21e4d31951e10f2697c83b10d529463288581088e2936412922e9497292c29c85431499292e528853d1495057e222844902bd34b62228447012617d42594d2b8ac6344a693c4450892190c3a6850e9a4b14dc9e74d138892111c9e94d0d9b3a36e478082571e6923de31288f727a9342e1468cfa9a034b4c81d91f499ff44ec0ee4cfd82f60e32672c2b705823d547038c7f814e0ab2636c3850486)))) (q (q (ReplayFast.packedGroup 6 0x521414c8385053e0bbc19986bb2b855f5e2e4933cafab0e441c457d38df61a7abe8c17103515f3e26380b4900f5d5c400869f100e5d5a9f2c58127c95f36412917508c21724ba5917eaf971edc95f52a7a0da1b1c953846ea7c74f8c1b357c99fca3d8c1598f86af8f05cc1d58608af8b18a487157c38756307abe0c74d0ace141a098c33102615efe12495a4ab8b0854ae257bd81d25eee2ab97b9898614ba9adc50b0a1a166c9ad57b7906218a4b6397b5a072214a2c7c6250b1d5ece41897b18e76214a04bc09720895ebe38384b08aab130c2aa51eb8c9e47aabd6c4630b3d5eae0248298af5310d415057a784960bdabd2c6f308a25e8e4b289beaf43130c2a8938aa89b5134178579f880e4712a08c3f3282146a634f904d23515e764129450af37042408387d4af3321ac43487491025120624089b2af2f11ec9b751bf8c8646fa24bc53d092e5422bcac6d32cdd5dde2a49776a3af0c248eb5793881a0b441c657918c564e64a95558b8492562abc7c54118a54a6622b9298af1b12042ed539b8c564e6a998d0a32662008abc5c34b03a148d630e9234a23b0ffc88e5789906a22548935787827a164abc2c0b703995e0e09e929eaf03004400f8156aeff03a4b2d577da922031a99cd00b018d1bfe3218569012a45c422b87ff096a1bfc99c8704aef745cc2d285ed20f95de6184954caeef14f463357758d7e4232bb9c2b71d295dc688b9747ae8e106abb7c12b00920572bb6d0870471596e11e965a939b012c4e6576b86021072bb4c48500c947f641283a308060c9c8fe576792021072bb2c5490cbd5d8e14f82990e0608babb0c3ab1d5d420e8418232aebf254c48f52fd8b3e4bf48b9575d8f7a0472badd39712b95d660248226aeaf4cdcbaad01510d95d4e29e8b42aea3255c210558f8292563a057c0af022945662fa815122b15d3e87691d3a3a645caba6c33102b95d2e10a8211071d5d2608a811f019214d428e574792ae43b4911574585b65a0aba1c90108355d0631e88a10aee19c2b9fc80921754b668d985c725b15cf63f390baae771ffc9b4573987fe3ac2b9bc25d2a895cd631891b7027a458ab99c8b11d7d5cc620a8e9aac4305f4b10572f88f655d2917c08302fa48bab96cb0b027e2d42b95c21504260f42b94c7ff2db147c640491f0a5ef190497b5727864e0db29b7c0e926dd5c96876929eae47036c08e5721904a100c9c8838f05c20f6ab8fc2a705f15c7635f86bd22d55c6e8ed971982664a7ab8bc04302b147f68fe83d0ae2b4a948b0923aae27100c193939122960e3ab88c6bf0ea547f68fe9390ae1b18dcb86570fa05e0d8c8b8570d8e7e5bc4b85d1df10a54ab62ab92ac9927183cb2f4c37a7f65092617c68b0ea530ae61585490a7a30da615cc2b0a8230ba646cc8d0a9214f465a4c8d99261504646570981220c5c08f5707a2d25422b82c6970ea55c0e2318508aceb18bcb3a57018ad2115c28456ff90064cda8cac6292329588e1d09622ab7b18a4ade56fd87465b5ab7dc41d24a2074ab7cc02b0439563e0e2958eadef226ca2b56f5817e377ab79d2512de127762b6875a8cff19fc4ee56f18c6a02fc0e956ef86360ef27dcc3df1f715bb630f965eadd706f46a456e98ade142a106c20d1187048c461565f904a1034b2f56e790165b9623085a4adc722b4b70c8412d895b7e26185570a1943ce1d290f29187230c49c56dda0161332b6dc301084159ee39d884e909b1384b3d884ca2b3117c88694912962013a445d15903b9199633287750abe1834307852b0baa222a9c3c8fb11fe25e44fb9386a6eb14dc9ba56d9a29e5a0ab6bc23d104a10341c656d588ae17b4857808309655b4e2b9875aada317cc33656cfa1461882a57c01f295d5b36230913a892f125c4d456cb8d3e1d14399c4c505521ccab64c8110c36183c9ca84610d7a141ab63c6290cb55b163bb9682ac432094b1056c3854e0f6ab60c7832d055afe4d289a721da44540e9863311ca5af626b8852a17f167c85f9172ad7709ac75b56b982ca076a96fc41325bd4b3e31992cead6f477c0e956b58aea1f52b59c23d0769366e7538d9b04d23a32294c5290bb55ac69288420ad5f0f8c1ff8ec4ad5b0c0c21056ab8aee226c33956a98e722d4a768c4d91da1585e201961688ff05c423f5695ad2a1882185c3ff047a0c2c17b52c3904e4b0ab53d10d03515a9641296a388064e42b50c6bf08d15a7e0b983ab03515a76319944aad37201c400869ead3322ec46c5697904a1034b3f56959082416c1eb96938e621332a2cc3df28b15a46225849489cf4a8c273568facf6139a9ecc40727b142ee2f590baa15f111c857568d874608f4ad2568b8266308ab44c5eb292258b2b43c45d045d5a1646b88ccad0720942068892ad0308f41d18298acff226c9ee54298e7a1392332c89b0eea157ca1486650cd559f62b080e2acf7112c3f3913aacf31c1c3e756778ac21d6ab3ac13f221d59ce412840d112159c61578f24985320ac4188c28acdf1ad4384566d8f520bcaaecc6332bb159ae25d80530dc159a617e8420accf0dbc35e952caccb18cc39f841b21d6598e4ab860513dd59864038801229d597e44691e7112559764029172acb70ffc17b5659900a1d244365657847a0c2417756558aba40c2a9ad5351195594e04a84b88b6312fc4be88e50b62) (q (ReplayFast.packedGroup 6 0x10dac5ac5470cb90f66c4a83d8a8af229ca2b58b3874210e2a5dd0392975352641981bd07ca3522c58c13b27f962be31b89dab15b20c480e575baeb610729cbc5ad272d62ae4d29067037a0f7c889816130ad62a6209965eb14f08f4179586987fe3f22c19c1f50be660ccc3481e8b14b0e4cb565333a66a26924ecc95513b2240489685ad2665628e7f38f252fbf0adc7b2526fa4de351c4d253cba796224a99dc56b0e9a228431e886b10ce4cec30d97deb1430f8c43d9156b13f1d2c34f44978bca11d424b589da21a4bf2c4dc639221a58b2c4cc17b241d625e29c94bb308a26929dbc443276d5cc675897311d5562561f682acb12757cc2d291730a0617b49ab58919c6e3af41a58eaa8ffb1abc3fe588f8d7211bac46c4d9091a1142c45c5f30ce5422628190788ffb163485690890ff91fe62c690ad21121fe27d4c78b0a2e152a1dcceb107723a52485c7bb21510d36485821c86830d047218f23068a3c2a1a0c3411cbe0d0c7384341869a0d047d447e18fb61f841b641478246051a257c4af0e210c863ec8320924f034447089269feb00341154ff18d520872761cff11d8619a47fa588982f6610430f81eeb10f0f8c4e858858ae617c4335588383fe3efa042c5f5215e008c04284b2abd30324af45881837e079a4f7c7390c6e20ac8c289ef12fd61fe1008fbeaae31584ab8587d812617d431f8457205e15a48ac84b3029642bc0619324b0f71eec38847fb8fb21fea0a2c12302893ce612b82691e7161e67928e7306823eaac3bcdc909223f42c3ac6c326ad61ce09481c8b06b05ccc1a4b358c4a189c3158b34b06b07f4c1a552b8c5654acc38d0ed134e1972a19c633286508b64dd822d0d7612daa19c4bf0a721ce4a19865ca1e307e482b4e83a1e242ea73fce831cfd23ce84388f32a8219f4190586f8d4e124403d951508a161b681d92a4b0d727d48b493d4b0d306ac0d38057007a541ac33c5850afe0572adbc3f9087d3ffe7ff8f9b0f1e3e527ffc7930f223ffaa5ec69900260cdc0ae937b07114d4e2f781512b6d47960b7935290cb1904a5e91e510c958ee1b2963ab0cb0144c31c02700ed618635186cf09261e54379585f8d4e12ecc18c45112ca245a745c6b3121a2594c18821c895b12b474556958812070caedc8410ca25a5224cc5af0b761262155d5db0559090e1f58c6d064e0f441c2836706d2091412191f91016200c155869e98db0fac636585d8e5e0ab2c2dcfa91e460cec7da585984323a02c2bc9a5136225244af83bd08360c6cbea49f990560f8c0d8888b083a16f44fc533592fa44b499a585587c620ac43c901f251d614e317981ea2070e5488158518c6e43b488a92a52e7a4502c27c8f513da4a94975973d82665cf2c26c3f5074210eabfcd00f20724baa756c89f03ad3916393872307ad379e1b095ea9baf016413f80989b9f375c7228dcf006e379a722c02f0066391274ccef71e1e097c7714e7f9cfa39fc13a8e86895b3a6425682bb1c253a6616082bd1bed3a2e78f97f909593a0e741826b04ce3ab2741cea104de3a6271ace8b1c6a1634741584b8dbe4ea2c24c8350c7a225c43449db827627424e9c9d313b625f48b4865d0cbe17ecc23c5ab0a35611632386272701610e0948156b083209444953358a42147c2dc9334b07f44644d8895f134e43b44d289490c5620cc1f081b7077e1074c1ec2b103a555c6073957103f21834308852d0bae079ac1dc6b50e1d60e63bc97bcb06f229ca2d58358752410ac0ac89d302960ce0b781f503d960c609f8452b05f009c35184df305b1244228582b82863752c14c1b11115609e3f9910fa21e44162d69104b04b0f8c1ca841ab04707f4abe53e3a7c60daac10c62b0cb5607e09e89d0b03b06f41ef81de83c30f8c0f055cf82c2175cae7526f837a20cc937865e83c344b483381e0b03718a432e5819934e44549b6c6292f65021e043936cab130254ac45817872a43a2ab8c1f92ae14fbe1fd93ee82630714098458f8bbe163a9b4c82126d150b62f0942ca9ff1ebca7f508187fe4202636c20f18d944de314913692e314ec4b85711ae221422c0ac3fb27de1ddc18793dd107e1f443a591c2a6bb4d7444858138fa613d43e658118c5255e4b63580f86b660363ef8814b01718a4bda4d47837a44b483388331a8d60263f98c3eb00f0f8c3af887a83c3077c0f086050b6d601617e83930841600e3e187b70a15600623e84b0afff086417e8efeaffb1d2c3ea49f993f2255243dd067225a21e443d86051a7d5fee3ae97bca8771b1440a49d987c625544ae89d9225a45a4a1d85b68f4b1bb43d257f9857e3792b3dc7f32cf55fde024822ea317462c0c257f58e4e1d4abf9d43f2c6e21b2bf8d7eb1f113c5678a842f08663c1a78acf15086a3bdab72d43d2dca08babf7c7e72cf558961999624afdb20ac42951ada35a0622a3cc83b28f15fae15e8f24afd31e0cbde521d8ad248728d2c281234919fe33f87f4afcf0a9c05a57e186225f82bc7d03305b65e82bbbd78f2eee315abc7c5492f1d5f9618485d0ab830eb4ae053ef913a4fbabf1d169120e51fc2ff928eab7b179cade57e1a90a04624cec7e90fde2672befc6c30a0d5f760b281e0afb7179cb6357d9904a1034ba596d8ae5f0ffcbd391a68abb1574b9740978762025abe9c7012fa5570e1ff8309047a) (ReplayFast.packedGroup 6 0x1874283599782764a7ab76c40f02f65bb4907466591361992ccac5770eb5664e410833307114d2639a9348b3230ea49c6512590f64492b8dd0ed2e355e4e4129792a2970fc4b5283270742452c968518382de07c48c1598f8cb616bc889598d8e7256b2cc5c53b0e7220acbf6875f317627b2a27d44f2add66260b7998781ca079acc2c783321d439e8738878a2f7010c8bd8158b16f0c9c1d098b6b3070e5409f923ab303103cafe446b88d64c7c0d1597f8ac26552cbed4b1287965ee108820f053565e60d88856a1bf06c494f90df03b951ae2c2946a835b06b41ed59658c5e6592cbbc3f3087d65d68b08184ab6f0c3cadb5121a2420bd284fc837213e5152cb9c68d104e0cdc1c4597187ca276acb7c949203965b6946996ba2c246da7fcc02d1ff158e61899638a6d707f49b555d787ee575abfec7012ff965a61fb838cb2cf3cf41358f2eb2cb17842c955e9897a57a2cb1c5690a1911ae025846aa8c30c3ca305961803a00840e493e4b2bf1a34387595da986533c433595b83f6447acacd4cf2966089acabc1f724c565560ff988ab03f18c4c0f58dd8bc66372ca9c1b102ca4802476c1b111d96546876928cb29f15dc87d52b58c8220d495a55498a7e5522ca6c6b50f4e1d4aca5c33f06411bbe353848b0f1e1144bd186eeaee71c843d687548cfb5dcc33e8e80b293233c039594789ee4bbaca2d5fd104a0b54b0159438a2a239285cc047217165064e086f6a09f188441a904eb27f1ae49ab593d8142145c493c9270549249649282a4aedb232c039551faa3e618233ec67d1d2a0acc39a99271d663a6c363906d1aca0944146827b1b2a3adc74886cf00a6042c75a98612eda26f203cc181005201e2c9dc37f0bb564a636486f32a3f64a44de49e18d9e09943798d5d046d277e3c586d10a2e03443b2895311c501d6028802d0d56123403a988c8ffb082c050805111691fe62f7916a8feb09943fa467d9d2a0accbb98e811d3619f4128828b051a09ec6ca8eb71d221fd63678491005a1aacc2f84bb0e7a547a33ec7352ee63a04c9380451d2a0acc74d822719f6582475b87f51c6e3af419c89df006e1aac85687fd0ff225ac39d867d138a1bba3fac2b31d36582475e804519f63adc113833906be0d647558ea90fea277e24889de8feb1f641598e9b0fea277e0818d948feb1aac016827913c2114439f873d0fea277c37b49e192d225ac4f089c50fea1cec37b50ad806e42b2479c12311e564e631f94b2aa43096436780552a411bc636780550de10c8e0918322aa83421caa05927b24e376ac9bd7731d7143263dd90c8b26b1b3c3784295852a06641da4d65807e3592c99c041275964c674a82b51d0120563498814b25f0d8414494c2b25b1eec1469590b257232cc94d0870975649e75c82b91d29649674d99239bb60ac474a5921af461bdac8fc6930eb1612e124984ab23b07e4c865421872a5082c8dd06d0b4564660f8990cb22f07e488f591580ce4a4abe1c1732f85644ec4e81a8b1bb0f7c0de98dc90f70f8c43d45b793fa240c41985b72225615e0db985688330f8c43d8418b22316b40c4578582665e124c6c98d285952ce02694b2b21f498c30f9346b21b0394abb590b8c6204f41ef89d0b2130ea4412838ca2af0f8c6a39156b20f06f44455905906621e2999d33327a9640e0d8888b083a16f44aa8957225a43b49118876a66f20dc99b590181de0bd2a25c6372895497e09e925eb1ff0f8c92058fd83ee447ac7dc05102ce06124c6c98d12fa4dd2c7cc637036e2394c2752a3a546214ab47c8fb11fe25e44fb8853109e1804b4758f783ee10dabc3d6f10c0a5a72a33c6312f0d4c064c8860526014d76a33935cb1eb0eb4b0d58f382660732c78c631027a073ac77c8a50ce163b609583d0a36307ec8d858eb8c9218c42bd81b7251a20cca0558e98c82188289bc1b1226d477e8ef929ab1cf23d4876912d134e639643b85ad0cb5638e0d883e303a623d4833912d275616f498258e1840217cc1d781533136068a0ead1df03a9637e04881a8b1bb0e5409f88ecb1b70c3421e5195837a4652b6ad8d90c3a18442b4902f2e0261f4094984301865b548fc58d98c3a18442b4845b018a1422c19c16f306558ee362963ab05b085410883849ff31a9cc1646f1847235743784dcb9b96401c2488ff8b1af18fc22b8506b1ab104407588930c36187c29985d703dd4a06940865ab1a731b491b58b787d64b44c5b83d0b1a341ac39390c30559633e150829f043e08fc998512fa25e4462c04d809189963362c18336b1972decc64cbab0fe62e7a03ac96d11a601d2526c65114995b76b6e86209ddf0ae47774c2f8d0230bab05d60b26395be66408c6f0fe62fea358c6b12df1631e108821305e5631666c8c150fe6331a395c65110fe1caac61c3e3036220ac88b98bf8b7a43aaa22c5f303fe55f27efcfbd0e2117e67ef85f91fa61e247ea4fdf9fae3f7c3ca8fe2a76b041c07881e69de33bc4a2293b51e913bc677c8f1f05663bc287bc83521ed3e86c5f8e6086870d0c19f83491e150d0e78683431f4163066aa98bfa5623ed2c5ec28d2331507e3a4941e80ff05cc0d4838d00fe024cc25419180fe024c0c893a8a48718c492149c3928a270a0c7c19f031e176ac5dc97d225a4b5c2dcc5b910e95ec631b97b0b17310cc74d58b78592))) (q (ReplayFast.packedGroup 6 0x18e4a5b8a62b1170eecabec8a7040215dcc454d6194e218dc0db8831088a55f4505950f312e673c529865d134a269cc2285a71ac1625e538957d1416543c0db883114c615ec2ef989714a629c4418863714c64f544d3911510a61cd40db844511ee63e605b96e8aafb06dcabe911914c6269c8769206b07b080c0eb550f8a7a343452754b78af618dc0db88310c8e04f495288f511ca12fc529820328b53b0e5388a1d0c6e06dc52b8ec32a1e66d4ce78a6b14a655bc4c089f50b4e45a4a5b550f9d8628745388a57141655f4a878a6aaafb06dc41884450bce44644d38d6114a618fc9a4550f888a543a761ca1d14ae004c0108a631d8629acabe8a0b02b204f43c383bb14ae1a543478e73113e29e43c2875f1cdd55f652b8a71143a06dc31b8a630af626045298ec32a2229aa761ca710c6e298c2ef85411d861962903c62b240d55e6c8782ed03d94d2688c9349134d543e611913b268b04cc3f393449f8318f432691811f814d2631b8445089243b488a81d32692214a8c9c4450892464aa6bc1f707f210f28c9c63f2325358688a90ed0c5606dc4189425312e214c26f8d60a94f1c3c3e64a1f8c8211140098021143e167a1fec3fd29ad07ce1d481f29ab70e84aaa4623852258f22c8c5f52afa356a1ddc3bb1492295c2c88a630c4629ac3128a1d294e29b42a0865d134a269c89690ed337e4a3453c99c91415529e2c88a631a1a282ca27d3fb251941661c883992dae28ca311c3bb0c46282c696cd0d1ff5188e1dd85f114ae29242c88a630c4648945368a1d251a642c47a8a2b225a34b441299bf14f1188e52483bb14ae16445318a71143a18bc418857b0c8e111422481b7251a23d447f88e513ee12fc529863b0aca41642834591888a16445358c23227604cc3f3862314e228749a2c63725ff4a94680c8ff13ee4502311ca7b0c7249222c8c5ed0b22188c53899cf14a614e4c0d89a7222a3434ab78a6c8c47111450e862b0c82167c099916511ea43b489689a7339a29e432d883307c216b443b4591941617b422280130042164409986230c82287e50f916a8c47179c53886292d8e258450e45918bda11142cf85a3143a188c32087e7223255e453843bb94ae11141dd8591268a513c3208a6d14d6293c2a085e5294e282cbb289a721da28743158d0122ca4bfc51e54a78bca11142f78a1d0b3e18ac09989612ec94bfe09992fea6c752dc9b19374a89f29241dd8591268a0edc52b8a6b14da298c2a093d5134a269c89690ed337e29e43288835143a4a34505944f24b66582a27ca4f14ae111432185791a4a294a9a2c591077629b452b8a6b149e29c42a09819294d3b0e4d389ffa22a5eca2c8ca490b2266e44ff4a7b888a004c0108a7a93ff19341db89ff0c7a20d444b99c094f7308c89d8a1f9012055a4ffca1d141629c441289ff14c6642cc8e8a2a93ff17acc288d2d1206457451549819062191c25f944e8b230eec536869507761a3c3c28a4914ae293c53c853f07c266fc3af89ff1302461452985911456102c7614591b37e2804483934f2a22282a1ddca4914ae0eec5278a1d268a287c2c88699076e1a5445088470aee19342228a530c763ff4cb087b703f23acc75b848b1d6916469a28a1f114229ec2bb8647097e14dca87817f14e216446b398f8aa1f287c4508577088a282ccda8d2514c54d1644d8a1e9f8320d4cb04a1f8aee43eccaa8a1f1416298cc858a53145635de0fc945a943f43eccaa85918c6a35dc5058a63089a1642506c4bf0a6e18d4b7880bf26890eee5278a4914ae29ac2f283bb097e189caf689a512fa543c9ba80c90eba28740db8a1f14f22834c448a2a943f57b44d2912d10660f8443b85b3312d28369e2954314f249d453843bb94ae0eec53545199eca3e241598fe6877714f42f283b7088a1a5400e831114a634ec2b782ad307a287c41886290a323f6c7ae8a0d115a0eec2088fc0b07b06dc3158f5d1efe197c4d390ed307938b620880e505e9146618886471fb63f2c6b38f7f1eba22b415882b30eee383c7ea88531fae1edc4f68fd311ca124428c8dc301da38b2ce7c63f1b0167362c084470bde2932ce5d26b2dd967262c084470bea2932ce3c1f913b967162bb81f90eb5670e611943f227562262079888b3834354cb057af82f65bf22b8c445088e17c42b897aeb0b7274c3d150418bbe4102adbc9a52bd90d0e1a1985a83e707ccadb4a0d837a06dc5065829860260a253dc833106229eacdfc3e1337b20cc3af88788cff0e5433f56ad87325ab28b1c1b122c648eacddc5e32ce966e62f98a50b36f17bc2cf59b58c723602c9bd9371d01566e0fb990c9a5b194c0bd959a949714d46968a4ab35f185c30985daa51717949454d5f8c22357a3b4c83b335d1d9e45c894e8cf71d9c33d8768b36701c494959b18c563402cd7d1d910d566b6320916ab35718ec33559a98c7a19aa4efc71713bd669e842916e8d630d24358503f88ea113481f5389a23204ec9c4580f8d8a603a6f3c28f1bcd61ae314986b27a16696b6385ad2609668e4dd9426a9d70d84a75822aa463491c91859a1a2d24462c26c8a330994cce2a0875f266556d6ada87a0a49f1d7c927445b897212d422d90aeaefb0464153977cb33f22848cf599d84aa3dd299bc801266d5bae41996ea8cff519c92f86af0cfd666e0b295aeb333) (q (ReplayFast.packedGroup 6 0x36be6d78db51dfe097c7954db584b2094c7c74daf9e8e3ccc1358ee69b5736d46d5902504ea09cc6d74dab9b6a36ac79782771e7936d66dc8db504ba097c6df4db59b7236d41328f749b73096c13182611b71099e1338dd91d32096c1318f0084cf38fccb3826704de3cd271fcee31dc209d47744dd984a60964cce4dd38ca618842e681e8902b1a0c40a4dd19ba6376419f8dd09c773b6c71d878d0f223b5271dcea30f123a826cfc8bb046536660bd963e9b071a1495c4d818f0663526b0c4110f0603ac9ae98d510fa4f2a69dc1ff0be65aaa696c3b131bd349e1d481730bde4daa21dc43708760c644544d0d875e004c34c868728360c9c6c0880d06d25a341154ce990565c32536c135117128f61f698da8d2b1a543438a3c86cb45ac1b2859e94af0d641ad85a494a7055c2d24a4f888a004c01081572c9e168a525c13d261d29161d295a489c70c9c1d093e283974dd44bf89770c6a12fc323844d131a55fc0e584e2947b1d4c7fe4a338406517a4e4c1b103bd25c63af8e7691ef50644ac4591812641122c0c27504de367a1ddc5e526ea25f4adb41f38dda492a0afc1f31456057c9088a4483e728742c083bb141605940f984450026112401081b10b2229ac2b691910c76277495485dd0a12298c0ac8a4f016e04f44e498f11c7623e424693e68b230eec505862b11ee06c41dd8a0b03e6057c5228a570b2229e44b88d3b14e220ac90393490c7e298a4b8ca790b02295c34a868f14da1e143af8eba8b23195450581b110821644524897114da597c3158a0b0bce196c4d8895f2db6481c82c8a630b92287a4b8c62b240e074c53180b72325164632a89708b030eec50581d903e6057c5228a57143a16044208591040a25c68de8a71108225c4535862b27de29b42a092c9134e44540d884450e764a7c903884f0266298c3f3949e92e34fec53548f7a1da269ca3f45918d2a1a1c7fe96c524ce1d4a2c0ca790776282c0f98445089206c42c08a6b0ada18ec1018509149202dc1f1928f1206607c8768a632d1607322c0c3bb141618ac2c09067134a51fa2c0c3bb03b219541028a0b0bce06c453c81f302be291434a86990d1e1a1c2c08a7110561644b6390110ea34b544d34591a8364d222c0c3bb03b219541028a5714160c340b281b103b6032453c81f302be2914222801308921a5434786870c8651e4a7e8a6d0f0a1d7cb2d8a330e1608aca8982ff147a3e6478283a128850eee0f9815f148a295ca888d8314d6293c2f2853d077607f45248a1d0c5619644d2858114f2601c89b8a6d1a7629c21ddc15f148a07cca888a6b077628742c0c6950d321a3c34399cd242e298c9fb90108777295c0f9951114d6360c527853d0d1e1a1c1dd8a330e1e25c400986870ade0c441158e9f1d9a09ac74243bb94ae07cca888a6b1b06293c29e8091077634ec2b79709143a673c05b81b111ee298a1ddca79149e295c22286950d1e29b4b2387850ebe3b2c76b84911b3107ce0af8a4514ae294c1dd875114d6292c3139183145633a45278d0d0bea29b42c88581088e07f432e8a49134a601c0f94ce994ae294c3a88a6b0bca57b44d390ed14f628723a8c3bb14a6057c5228a57088a1a3c34381ff1a5a293c29b8751288a28cc38789710aee1d6c7638a6292e329e452b86950d1e29b43c2875f0dda3b5a3a8c1ff1a5a293c2f98a53088a1a543439297236629b453899b50ea21ce47648a628777295c0af8a4514160eec535897114a614e450e92d3134e43b488f8a2b03622874b788a5292e3282c5298a57077629ac29c8a1d25a6269c876897103ee28ac53dc1b12de125c652b815f148a0eec90882048ae3163473643bb943a282c52983bb1492080c2b88a6d1ff6293c4b88a6314f63ab453889ef14f115c610188a70aee515c0eb8a4f0a6e33a21ddca530c6a282c2228447077629b42bb8d2714c6178c09e8d610a6e293c2f88571096628cc0338399030623bc87686f9039a136c92f4d619416349c531813d002600840ac85770c6a11142238ce91c76293c0fc85f10ae212cc5158a3300ce06c41cc92929a4f15dc222913b0eb643ec3f381f9113628ac53c8a7b220229c2674ca0b088a004c0108a6302b204f473a43bb9416294c34a86870f0e14ec7fd8a4f12e2298c53d8a710ea266320f9ca4d14f1057e52b815f14da33a45358541077635840f98a2b237a29e43af8d271416179c32f89a5266a0324a824d27877607cc8f28a2a99d3295c0af8a6d077635840f98a2b237a29e43af86950d1e1e1445291b103f617c452781d714c61114765844d28b6294a0f9ca1d1ac20eec0f98a6b24e646f453c41f3803a00840ec83b7039235841dd815f14da295c00984490b021a3c32694d114f618f47e08a0b14c605648278a79027a1d7c1018e3e82bf35841dd8a5703e633a45058a1d27e229e49a79067134a057c535863d2399057e2f392d32bda14d40af8a5299d3534453591bd14f228741f288332a1e06f46748a630af64f544d298451a76294a674c62b088a19042f7859f02664a7c86f90ed0b5e4c2a0f9c3bb1ac2228c51581f3077635848de8a791066295c32380130d2a1a64010868f0d0e282c50e81b703ee61340ab9011027634f46938a53097e18d4a5f80bf11ea33a44724d6194e20eec52b8a1d1d8629b46b08a6b3116473450588a7143a) (ReplayFast.packedGroup 6 0x183c54983951d560ed45c292a511f223fc11e893b13ee0e3c2e481772936055c3f3804306a221541608dda956f187c58792630772210471b8ab702762a4c575c3df15712ade30f8b0f24c62a06578884107be2c4a53ec61f161e498c1dc9505106a21040ad8a81102229f2540caeb28ca2a441ef8ab694fb1fcc7388143027e2a041ef8a7c961f5a2c58783dd106a20f4672887f1fb2203cae486b7061208f417b80f505393f6620983b9040a33943338669113621fc1ee8b0f104a541441a88411052183c7ec90bb293a526c093823d071d3f660ad964f1ce23f647f483091f0e1e4c56d99bb02762baa672c4130772081441a884119ca17ac408968899cb104c1dc82050c1e62141ee95fd161e209441a88410c2e1944335925702260424087856119ca4e7436d85db02ee526cb444ce582be52d441e8835108245fc11e8ce52b2e1b1c89d96899fda593ec6483df3011565ea4684ac99cb572480b829c961f0ee44129505106a210441e8b0f0b0e1fcc6724fb58db6121a672c15b08260ed44088fb4961f0ee41ee8841107a187cb278ce52c666264209883d106a21043078b0f04093396b2783b907ba20d44208413107a183cacb820519ca2c3ea8e8aeb961e0f7c575564f87722104209883d2c9e07641ef82052d5620f441a88410c1e5a2409d951d156d5a262098841076a2ae41ca8e60ac9f20f442096892d16593cb55d63319cb104c1dc8205104a0f7441a8841107a20fc307815b0bd6056c20983b5071205dca4d87e719ca5a4e1c983951549593e20983b92c9e0e541da8e60ad170f74acb568987720f7430f813302766264b27c413107a20d43078205152254762f590be877320941ee9505106a210441e860f077257ecb2796892b6e2044738951d03e22e7aa8ec8292a3a050c57881f516a93ed673883dd2c0635547da8393082a3e1c13d8be902862bfab44c841107a0f7441295fb106a183cadb81f13191593e420883d07ba20941dc95fb106a183c1ef95b730120f7c420883d07ba20941dc95fb106a183cadb88111ce2593c0a18b12ac9f210461f55fb82e658cc0ca8388877320d4420883d0c1e0ee49728bbd07263aacafd8ebd1022203cae486b72b6e3a0475b819904e23652afdc7e7301217bcadb916b2c66668a1dcc61f24c620d4420883d0c1e0f7c1dc96332b6e2044c648ebcab6f17bc85f43b987be187c9318173104a0f7441a883d0c1e0e241dc838e83ab18dc0db81d525d50ee61d595b71d7a203cae486bd1d023ae415e83b8ab6f1f9cc6494270bde26ec8b54ce59f6a203cae486bd1e1a33947d9540d836e5034975416f82de07d40f452898c6e20a430790ed222a07449448850aa0b56dc41a95052bf62eaa1dccea91d360b241dc55fb906a21041ef8c4caa0b10344208835189a5414adb96591d62593c41e88350c1e4b94afd8fad032a58ec73281431995599e3078eb111023efab2cc8351755593ec0b8adeac8f3eb44408fb6ac77067c0ca90bea91b1b04a4656218d821af46aa557f881e05ec0fa957eabf70e4c5f755edae221d5aadbc40f2b2f187cc4c557f904a0e24b59838eaa27220475f550f84e23b92a82c83516bd52e62c298cca96f024418482a0a93f102cc1954958dda3adaa33c3e31a7f34fc98254438f1a475a9cbc83307c2106c88b939712b9508e0ad93a6a8330e940d453fb8b0615fc9fd540986de217cb3353fb90be20329f3c25f25954f564a2891aa7a309d45f653cb8e421af442f8752a12b1b24352827521294ecebd186f2a6d7421cb9b45c18afe172c2e084b7097213dc9b2536980825dd29aec6a904b21b3c37946f789261bda191c3b70645497e248925ea6b7014403b53498b8257ea1e9c45107a6152a4c3c4d9130d26be83d8173135d4cd63688bc12ebe1d927a4c0550a2e2f0477ac91d11c203426facf831bee0ae47a44de19bc20aec15f82b11de937866f08de9055e37d26f0c2b3057a3782987d07d2c7645aa8e3c399176d1496292852a9f4317848e345258c9e172c29286209aab3e846aa8e43069239c269bc6b710250f2e1e58d3693bf01544ef4987a0ee12344b389871f51277e04e89dea61704ac0ac52d5b016197a964c1c327654ae6248845293b30f8c4ec52a790825e7a937c1f72971344e6899814a4bf00b4c2f4e8b805a61ba01ac0351d1547961ef926e9777009c5dd4a4b8bbe292a8ebc6372fd9464e4519460a2a705ccc84511d8bc6497a856c5eb313541de355988ca083189c8204ec38d663b0a358c26d0d610c8e1a28322a0b71c84ca650598bc6519a827c6af2159375e01f8dd69dab210c76a5045881a5882812d07702bd379e01f8de6816702ccb494d139a26057a695cd2b02bd3ff622297cc9ff7631cb9748078c86201a7e0c6432ead023e1d3808e849f60b4127459d8c8216727a3c64126b53cf61d194229e6b2104b9045b18c8e16c2799c04d254d3cbe31f96e49e572094b894eff838e416a774c6552b2d3b9e31694089dc7190cbe04ee18c5e4f4276dc5e52ec93b5e04091d69dab2084b9d4ecd904e4472765c63f2e013b2631c96889d8f1904b2c4ec38072115274cc54130b53a161ef99069cef06f431497669ceb092c1c64b0b8546454a559cab3027a2c2a71fc84326d13766024835f044d36fe2f988b29b73011c2388503292a4eb26dac63f2f59))))) (q (q (q (ReplayFast.packedGroup 6 0xff441a8637036e183c41e95b7026634040e84e3d9c7a58ec36f83430d8e45fa7f4c60f31063fa271ec1731c793fa649d8bfb106a222428f83fd036e24ec30793cd0cd6158430788351276147c44483fd036e4f3433588290ada2b140db8637137223d462f8c690c8e06dc25f8fe8a79b17742f592951582056c09d8c3a9fd335e44724e3dab6e58ecb19838a87fb24ec4208c2507fa21049f88c4887fb24ec4208c2510822fcc28f88891082183c1fe8e3d161e310a71ec3fd10822ae4621889f23022e140d889b911f226449a8983d187d0ff6420861f07fa2ae409d9119134e43b494f995717090ff641e88351082187c30783fd1c7a3fa2931cb8527ee30fa7f4c6371052214442987e730121ce45c285ef186606c49449171134e195c6184e3d93ea23f45c293f7253e30fc09995b6911321045898889151238f41fb8b07279a498c28f861b18d6439443f85c50bea17bc7f48b55296a61ac5a754b58a6a15242a0852b16493fa671e83f7279a43942f785f50b8a31ac44e887f0a3e2c1c931861b16a62d34595986b0a6a14f42958fe898d731acbce5417af6a1962872c83d10820fdc0b983a921ca58cc0d353cda79a07f471e53cd91122a22931ce3d1112183c44f987f15112226583888924c62d529dfc3a7277d4e661d39604a4c7147c931882933762d3a931ce3d226b227cc1e4fe9a7e22d0a71ec93b163d2e1e09f8b1a911324ec58f8b0711120e5c57f882507ee0e4441e88412c09222644483f71c7a1f9c5c38e3d1112179c28f8629107a20d43078af102ca56f4a3f8133135242fc47885c90bda46b4596807115fe3f661d396d69c7b210458985e73022147a5c3c17f03ee187c30781e928ee1724a4d4889960e179c28f88292cea2d3a443c56f0a0d16c6b8e89e30f99147e41a8b5f0c3e222428f83fd0b61147e41a88870a3d2c3e44f987e910f221cb2c49e38d721adc8b5488791122c3c41e88351082183c2d883fb104a05cc1d483892c6656dc41a88873042269c87681b12486332a444cb0f127620d442088891c7a18ac4f19135184d278e71e8fd911122c3c1fb883d106a21044f18391072e581c5f749e3906a2104315813b2232278c4d3816521da47d45c34e3d906a147e2d88cd30a3e38f27ecc93b106a32044449181106a2c3c6698835108218aca3690ed23ea313271ec89f2f39222641a8ade8a3f20d428f8adf111216c443f81fd18d70ea48a982d5087d221e2ef8cca8b6324ec41a8c808a3f20d44208c4d106a147c669887f127620d471e85b121f660f42b08c6a8b63183c71e85eb02fe20d441e951d1fd25c74340887f03ae3f64443875d161e24ec41486510a2644bc86785b124c6080c63052638bd6186c30b860f2056143ca488157002e049c9d445b1836e18d42d888f523e944be34086170c1e526c8b58017024e11749d44fe98c1e20d4a578a4f110e20f4407917f29361b6c09399ae9c7b2c3c09d817f127620d40ad8e3d10fe183c7ec81b7161e1d7441a88290ce2516c2b08ccb0c62490c65f8cb10b6223d27eccb0f0a3e04ec0bf887f127620d429a8fe91fb244ba61dc811187544be41a8cd29fd314d428f887f106a183c3388cd29fb343ec0ad8e3d9022080c61dd6f91ce11486080843c8a3f24ec587851f0eee14825dfc62b226914863c185e70276221c444883d106a21042908e3d1876312c2a092d3135223c40c38391072e580c11e8bbe9c7b20d4cd88fd919b1148641a88410c3e05840b281ef17522e1c7ec99b08a3f03243ae88351082187c71e8fe925a666c44d28c271876419c4be85210a3e16ec30181db32ae2e1a7f4c0c91fb21ddc31588351082187c6258c7d23ea06dc47a906732ae5ae45d44fd98bce18ac41a88410a823f6461d4e3d8bce18ac41a88411c7a3f669cc91f49c7b03242f380e7170e0594988449b893638f27dfc825279933962f690be961f20d460c493b906a0d4449d8c1895d707d47df4ab7859e3d9249dc61f1276498c0fc883508265bb449d4a7d88265bb249dc351160e29f449d835116f62adc48189a7222645742d78aaf2d8e303c0ff9666956f18dc8768829036e252c1df9425222a20a4540c2b910a5230e091802f11860c8253ec84106a22fca49dc84106a22fcc1ef8b7a8773081475f435186a2541441a83b90b0e1fcc55b43b9927610345408ad32a0a0ee41a88a7d0836255c209893b106a21045408a8915726144b76820495032104a828351077229f420d895520ce187c5408b132ac662645784a818836255c8768413107a210431b98af027644bc8fa8b851cca310cb19957e94fb24ec420883d07220e4c1ca8aa5104a1034b02493b87720d44a828835108220f4414860f14fa591c1c9893b25ca2bfa49dd647106a20a431b893b10a227d447e8a81156f20447e388811fd92a0631b883d106a210430b860f0bde56dc099963303a24a940d88b85149a103c8f9493b907a20d4420860f06960cfc5408c3f2b6e2094b19893b2bf52a069529417315929f61c88195083656dc4aa8957187e2d3c4a490ed222a06dc1de863724424baa49dc8811f552156a878f4087730d44a898eb086a3187c587926315020ee458795051082183c1a883df15d60e54ca985e70bd2310c82b8c3086a3541431b8841107a2adcb19813314fa187c5879263077220941ee84131052) (q (ReplayFast.packedGroup 6 0xf6a6fecde11e063d3415a8dfca86b52c411353fd8c564f364b0900ea6e3310c8078c3ea617056c9858368a65b402c86853198e9e143a981c6412cb94bfe0de83df2e854b260bd840b26e14b068fc902ea54718dc9815135a2764b3485d512f8286490c81e942c881310249644ffd8d5600cc228488d91261ecc4464fbf856a34ca6eec6812ab535861328ca499cb190c2864ca5804e59aa646c67d1bba3a5c15a8e8898d718fc9604ac98d760a3438648898d760a3438548178c861422407c15f29021e1228fc0530976124c01486e089cb18acc3881cc895f180c30292a309c9126e405917287fb158498c4127824e1e0c30f8d611f7e3ff42688c6b0936222428f83fd036e18dc41e88350c36183c4078ee131622b4c5498adb104a32340e89425026602dc65290bf30222b242e287e7102e169427a84ae991b23d48769067134e573c32b95dd1595203e30f81271ac2126c7df87831ffa31ac444851f07fa06dc31b861b15ae333c5d191f502ca23d447f906713ee076c064956f0a5e155c65541279f7e3ff426883fb09360ff4444851f107a20d4420860f104a4e640938ca5225e203c1c8860f106a20f424d8fbf108213441fd88252732049c6528c8d1ffa31ac1fe88890a3e42fc2f68ce5226a2b5cca98ba2a26b5b1cc0898b113521f9c5658aa5159e25cc2d2854908ea1bb4b484ce5974e654c56d480f908220f426883fb104a4e6409388350c1e203c672860f106a20f424d8fbf194a3ff41fe88890a3e44be0db9295198662c45694ca58bba42fc5cdd4350bbe178c56b480fa79a057c41284d107f620f44209603049645fc9cc8127194a32347df8ffd18d6126c1fe88890a3e20d49cc861b0c1e203c85f85dd173611845f3850f061a042421b4b9b836e18dc564813b23ea23e44788b9b17d60e5c89a4b9b991266c2564cacd15ae4cb456d480f836e2b24a1b8b9b15a5049e24d815b108220f4b198133104a13441fd88890a3e0ff431b860f024e0e242e4817729361f9c97f41278936056c0998fbf1112147c1fe81b70c6e0e4409385dd0bda4a9487689a72d8e2b5c5f599b31935049e24d815b108220f4b19882502be4f3426883fb107e20d43078651024e44bcae488410a3e0ff444484d109360fec41e96330c1e056c41a883f279a057c41281270ca244bc3f38133101e02dc0ea480f994a20fc24d884112760ab47d1412782b61a7c407824b2936049c1c74ca598d620fc41a87530e6a222428f83fd036e18dc652813303a2222428f863710525c2a89ad29300e248ec5c94ca58e6a222428f86371052183caf9970b1ffa126c1fe88890a3e06dc92189b915a53236268861f19492f9e30d860f2a152e6e6468b9b17ce0e5cca94c8d991a66c27dfc4d1113e3efc268889f093644d4c1e815aa26b44d4268889f1ffa0fec24d88890a3e0ff40db8637107a20d4307951d104a22443ae8ad3196e04ec0e888f512fa080c82b945b192a4dd4653513589a23ff4444851f07fa06dc44f860f040619bc2ee92949ffb126c557851f11120ff4268849b1ffa44d409e8c0ca30320f441f914f290d44d6557913527fa303a89ac3fb107a210444f9181181a2dec2f1971507226514101843e9ffb13447fe9135181d3ff624d8aaf18d61344444851f07fa30542f381b70c6e20a46809119265a269c8769115254a074c8a08853026602dc3f38735180612be30785a50b8e17141fd883d1082186c7fe850d04961dfcb0186e3074e12ba9e6c83d107e1a24348901109365e0426883fb041e085441e88350c1e2094ba585c9217e20441a044a5894a17da9a8c1b70c6e5adc97553439aaa58cc1a150e5a9863a027f4c5eb293536b6108821305e12b26564929498d74fc42684b0f80164d0a43ecad715962b3c1dd8acc893713449f884d1093607f441e8835108220941fb8173075243941c485ef2c662044c48449b8a3e22241fe84d103fa3fa4635887d161e126c6d685ef21c9126e0fe883d108205cc1d490e507124b942ee85f50bde58cc5db87113042300460681a31352152437697f900ce25cc24d532d8a8e52ecab74b0f89a2183c5878c0e98d73fa426881fd18d53fa61fd84d09b5b06dc60a8ee1198d215642a8dac9dc3177c94a4245848a0e32680d28928d92b060a1813b158124ee006932c8c2f5724b1745a782e6612c1c744d19112147c1fe893b1a024d445fd888110fa20f441f88351082185c307865109a2226c2f98a49148e31ec0b985a711fe27dc77092eb2ade31bc3f38c5f2b6e5b34b198fe88b4f06dc9529243026656dc63744d1836e18dc414860f296a56dc2f78133251207444d388f511fe27dc42992eb0fce31d432296c73036169c2f288e518b213448b88c5ea6a3222428f83fd1276543ca82950f1a02220443e88890a3e0ff40db893b107a20fc41a86170c1e194444d93cd158a29245238c7b137223e447f899113ee4d44975956f18de1f9c62f951d293a526cb6681271fd1543e49d8bfa9fd31a7c36f838e9a03340449d851f11120ff47f48bfb2a0b31d4c588ac49a0320d449d888907fa3fa4a5a883d1082183cadb85ef2c663402a5ad6f917f631bc4f585df18e938f610786c720f64b0c34f4d018c1e210441a883d127629440b988250c2e19445fd8a471a021f9c8b58e3d0fce3aa4a13833f2ec226ea680c51f1112) (ReplayFast.packedGroup 6 0x6429bdc8a3003a07f49bd54798d0a657aa38d42f287a219a9f5cd11075a4f0a9bfc25f23dd4d560058015018d4b2e02986cf28e147be84992ca90cb112443240b58c1a184405a51dd85623d7a8c9c4911ac1449e7c48d439a863d92806d27b10d5243e46f88e3121e254c10e86751f4319dc3b24f4b9eba0abc7bf4e979d0237ee74a82af1d3537be7b296711f1114ae22384490a56057a6d7c29119f535467b88e07057e3eca69ec32d21353316223844902be158c9aa4c3d814e4314605d85d10d52a86087829e953f2a7455083bb153d2e0e3b986fb0fa52dde8c982ac96cb029c7a747e190760cbc40087e10fc92b468ec88689523029cc4a49f18c5a3e8200ec01d23dd1d0e7868f55055e3dc2027c641106e1ffc434401d9aa2572418c8425003a013c1e8837305de03bca20437f8e3a64f2027c04f1146007476a95c9084a5cac41d837f0e92354418c874305be0dcc12583d524f61874432c4472b2e057a3a1d72b2c760bdc07794f48bef22ec4a7401d86fe1d0c3a4874d07425724212804f063217dc1099627003a20843ff963b198a1a7a410c93b00320034320949b1ca217b49d645f786fe1d341d0804f0c82354418c85f728821ca68be98928bef57242128d51063217dcc8094408bef013c3ff837f10ba5724320857f1aa207dc3d387430e921d3418c88a31bf6510445793e50c42341c80589f109990dfe1d383a12b92109402786411aa20c64451886710d620143ff883906fe51040848d3d2f361f4436987290e1e21948178d0686ff084cb1d87d101fa15d417b824b294d013e9f595c915a23544451804f10ce30f43f387df02b62082027d5c923de228c1f98ad11816056c1018d5106320dfc02785f71c7e0ccc3f38821904261e46068a4b155d20860ad9879160d17deae48d5102b60c6410191ef07e6302c1bf804f1042160c3a191270722228ca088ad103ee46f474b90c52ada634443187e506360dcc15587a70f561de408c806715222ddc5b28af1036e17dc5c14b7783622dda548c15b15222ddc6d785f71e962fca6d7cca717d232dc29c8dae96ef2cd45448165201a2cec29c8b449523056c5b28af10bee53145484b6596ee36bc5b2404f84261d0c3a483f30632013c6f7512787e657248f78c0b1aa2080c18c883b106e20e461e874906fe084c6f7d627003a49ec2e98cc584960aaa61ec3191146219c6f784ac98170c644518c3c95a33544ae481f7040646f445191ef28220e441d08c0b15a130f6893937f0e9a20dca03881310cd2b465cd815b17462d546078ad10286390c10c8bea95a333145688c3d02760f9447645f7828660ac72182bb1cad0dfe3a49441115e040407781091a7a11c468382f505de1e9c3bc85d306fe0df425a85830bed37ee30886190c2a187c6af98d128820294afd81c89817572410191ef0742056c1c888a31aa207dc6fd804f1c7e0ccc3f38ba316aa61e460545f78bee612a605cc0b23ba2ab2027c74907e65caca3c883b23de0e8418c88a32f324764a4c833106e60a9c027962f2c771de40af85d2ac5f1f4cb02c0fd05ed013e3a1831911461e9c17b80f501de03a4070815f00465f4ca66804e9bf70e8418c88a310ce581425683331bdf5e6ca0388129bd706c40b2996b31e1341e00d8d069aa34fac6a849f18ac627c26c6cf871c2e0ac47b14d879b0e097c12e8d8c9b0f361c13b8dee9b1336246f582651bf537d66fa8f70ac0f1b6417b560587d61da26face57067a3daa6a8c8a3282265726a1c2b11c3133de6a88d43056233da6f9cdf51be658141588e12ac0b3d846f9c2bf056637caae4c3f32b91580e00c95fb801e031a432c15b2f022192ae7c57f31d1572618c88a3087956de34d882100460cd43f24e97815a0b9cb138e970559565e2b1852cab1b004400f815c90cb4a1c432557f875210fa9bdc3191eaf0ea4cbb4bd1814e2f427a9cbbf15c1366611e8d989df7086417f8ef69de717bc7294ea382e6496411e963f071a04ac9bd4e899de63bea72dc67d1d12396c7514f4f8076031a74bc7d10f9a15d4ac64e898cfa3a5a72dc2af1d1137c66c183369bc337846f84e55914a516a729c64125b665f4cd64e518c821692726c2b11ca6396c19f8e549c97392c7268f57068a3d3a725ce4b1ca20cf47a94e4b86960cfc7255579b2fa45aaab1c3e5303d3d2e60d8b7b255e2aba777c23d2ac537f609781c89be337f46f882c11ddd37c66f182b71be13bee7a58efaaac7040414c50b7801e04bc85b52af906606f41f292af269d531e88c8ab8a87350e43874f8d8dbe50e41334f4b9f1a0adc7a552c7801a531a7b3c6830d0a3c9e96382ac9de73bcc79382af1ecd3bce1598ef2aab71b149e0551385024662a87c03f044d542e8de8b60aa0b0f9457854bb874e0a82995c681265552d63c28e3a825b005c09693a8a8a724ecc219452a90f0d84a67482387e21c2c48c88232721520635d870aa2a71dfc41196a29f8f0fdc8a94fad904a05ecabc838c9f4b27d447e81cc9eeb3eb478b8f7506920d1c7e390bd1cc93dd67d68f1706763e92787c83b26613c06787826d04e63c02787cf7504d23c3aa33c63713f2519cc718903222a0afc8eb54678362519a9c2c6292ade151c9c2546d8c3261cc80580ab02294a16261928481af035c45b88dc8e3320bc38c8852a86f080c4ee4f4d9082))) (q (ReplayFast.packedGroup 6 0x549c758552d84064c62a93cebf08563a6a9c4c3f327123f229e9c3f327a551b61fc8436a82f0f94af05319899e4b566468cc29e6718a44189416991b00245a7416791664352004c0093232059a52dc1330b21059e65381670012296c64681b70c5631bc5cf83df12025dac6634c8daa4e49d46468c6f173e15bc0db862b196a45940e98133016e38f4b62860f0c36142271ec3a51e660dbc361952c996b23d48769067134e663a646c65518e3049cb2f4b9d85ce046252dc167001258b49f891bd306a331c6658c9514b320c4252c73b0bca152496a4321824e4fba004c167036e18ac1db8655194e00245698bbf2232269c87683210ca220942068a5902f662646c0974b0c22186430e861f0382057cc20877b0efe5bb40e980b7181a4cdcb6c9015055a4c6467284a51c7a51b46464a5982ce00245699119134a419c637915d173d0c860b3800915a644641908b9f081605ec6378ccd117f2694896883307c221dc40c9856864344644d2906724e64574638400982ce593caf88ad32232269c88a90ed134a25248338bbf237a18ac653959b2fd2002488a97b3199500260db8a5914b6332465a8b9d10624a94a12885110a64c5409c81350196033400488bf0641593e9f8962d82ce57c6acd9527aa4e3332190c3212b870ae41e05527a4e62e7aa5bd6ef06d551b60898de0a8a726944d3894921da50de88a88c295ab230c56a5389886a3dea0b3c167169d4e0e77784ac9c830fcc1d48c9082cf30fc0b38e4123062e7a997c23d2b720c2492c80910662570cbd5969e829f0ffcac78327029d4c3e06184c7038e036cbf352618e8a627a720ce4102ce329c0b983ff18de498490b83a5305a4c3c531916ca4c331bc32a926123da4c3e66691371995498663792612d4a49d497287830c56303465b8be9198e62942a0938312b9498663783ff261e49841d597c324b208f4adc85d5104e0cc404883092d3e41740ae804b25754c3e637831124c20eac11e95b901220a64bb180492d3d49863158c0d17d20e4c6668be913b259a28b6c83b07fe0c9c76683d10552201a720c1671c730ea45d0c3eb19212de6299815e94470124ba64a218ace59e20b3cb4f02ce30fa3b3d16d237d059e5d08ad302ce484432a91ed0ecd059e9088ba115a61954653820502ce2884b9996a50806450c396972b1076454c3c1815f100d059e32a8ba1040a2b4c0ad8a2118de288c438840302ce3032511cc6f0caa22c45bc8ccc9443486c3b3cc6f199a63fc5cf43e9873259a20b3d119135223c44d390ed0bce18ac09d83951c7207340c39281247607441f4802702c6059c5118a21036a1d9a5bcd8ff16f23902910c5672ff92e865d08c3ea373269cc104ba1b1fa48845698ba12372452c66651b9973e0e841939119134e4454876862b19964a7c8dc90e297432b4c9108ba094db04e45364ba1981a44643158ba1134e43b40d889b919952e865d098c9271148865698ca7244263f461f5221987e48841f5972b10760c9c1d09143070a0aa412582e1100e5ef40af5221973e44644d390ed332e30328dac0c324c13ab62eb932e9cff62e47c44b7982762de2339c1f9236a15dc30886730b92661a5dad45d203e519a4f4c1f50be666444f4803d2a19230e0db98ad0c6e4bac95294252442230a4bac16507c620acc1287eb0fe20e544aa895712b2445c875906710f6445447885ad103606e40dd97dd2fda46b491d871700a200a497a484d8c7a63ba057c2032da617ac31c943712ea02bc30bc84d261d02be18680ae87673f7478e82c11c2102be31c85eb015e080ca4891cd286e549c3ab84ac815f080cb6994372c5a02bc1d986390eb61584a93857f0c9a2ed473f960f0c2d39fe10196d3286e58b405783632ba92ed610180af10161af4b6994371cfe58b2057c63904063ab4812875b0ac250dca9385eb2da615fc32690bb22d644d402586830d122ed4a2998b72c6a3b24a368621099a402c05754538bd618e4a1b82032da644d4b8e90bb1cff0eccaf84bb584061d6c2b08ead0c7250dcb6991350d0617ac344916b2176012c4ba83b3204a549c3268099002a005c26689e9293615fcc5b963529b925d61018313074e5752426d07d06c9185e9ca9452876750dc10196d331c20ecc1d482032da617ac31c943731c24c3c8e6952712ea185c4268bb5061a39fa426c2032da650dc30b98e11806080cb699527286e3ab43ad85610c2e638460d85351832213460446178c2e0ea430b939f87e632421d9c2032da6549ca1b8639239a25d41d994b720fa670a764c3f9256d25d631c85eb273e278c89a46178406549ca1b83390c2e0c34b698639239a47ac764484d8ebe20ac3198739097e62ec4ba89ed109958661f299bc83e717a403881f29d9357c476484acabe345f425646178eb6158431c85eb2da615fc326907d2962185c611913b0d261f74a29530fa9624c3caf5977aa3d717acaf8971d2269428631d91ea8ee3084c10a90a089031dc42404b8784ce36ac01f961895830854107834095072b045c38a82ac8f375473682b91c9d58fe6e48f2504e23f82b17c2b91ec957eeb4991c6ab93047401d811aab2f219418b948302392cd659a865a81c7038c2619354a38f2abc8e38bfaa7cb057c32793e4a98b580ca6054a79e463e1c15d8e169e9715fca48933883433d2c78d41918342) (q (ReplayFast.packedGroup 6 0x4cdc1128ece9f831dec3bf841326321d0cafd969b1f8249941b753198ef61dfc1da83732d363f041b69265a1a251026f8c63124860744251c13d155d0a5e20993910826128c2688df102f60a5c81dc3b52f2537c63bd84110826128c813989902f606fc6f883b5050e62640e080e5055a0bba6f8c8252dae37c41c444a388264e4481d84a329c61b4c16782db111255dc92ec1071f4540ee2518297852e0a0c67ec825081e33f2806c411330a51dc0af948892f338dc759858d1d79128e80687110aba0394c44841309464994b7644a3a01a1044b22964b0e22161c5cd86510c62220cc4c921102f648bc2b286191396128c0468119016e40ec47d90ed12f2269c32d8ccf195632ec29d873d24b94ab6448931911254036072900ca5170a04927c41105ed4036c44878320194626cb68c42a07718c481d500da01a0844109841101ca0bba81dc1cd283a04f455c500da01a104c36984110ef6203ca0396eca01b057c369841311664034b378721266e1c12806c87f110a104c459815f2cc221b430898989d1f3a3c75082651b2513b627684fb0c413d3600b816d27511bbe36486ee9d9f1e0c0af914e84db09b477c4c418222142a61ad7e9309530b61ef89ff883a27fc4ab4c2ba5160342365c14328e916ae6158c41185630b4615853f1869138607397ba88ef40fc25f853b0e72191c2bd88f511f623fc4be897913ae27dc28d84e10f421e74ad588530b5611dc35383030d961fa49904cc781ce4ab265bc31b2b8507ce29f81f2992b15b4cd54c8d85c23d324cbc4bd0deb1e0c1fe46cda0764a32365c6f50d961b344cb4aeb873246da569d11512ee1ce4ad5858d259d05be575861102dd297699b969b24f640a2482c13514ba5a5c7678a5d026a32345698b9f199a06c40b283e32756240c48490ed1406519c665863d1142489492b8c950b8e17242ee890522525bc46534905999a2e7c1f18c3f255e0c6c4828391073218245f44905973e05949d5890511e223b40c4813b00e230345f483a30c113236c8e8a5c94c320ec99b83271d9a403209accc7026a298400e918918de323466685f303fe51145f4830313f2332c31e92490cda325429a85610dda32dcc03924e991b31bc9728be90606499c6659511194e1ce4a2c8c3f242e5a944178c0d0eba32dcc52853b2b69298609a8cc30c5632342a3865d134e43b4c8c8cc314c232328c4d919173d40b62038897205a59848c4546183620f7cb7d543781be0192511c3ff01220c24b4697c3075608f42e392590532288cb4f5391ad06660498cc8351165296e1c88a5a992f49440e64135998e2b4c52e8ecf192e30fcc8b8ecf026a297464b8c3f25e233345cf816507c660a296ad06723af2554bb54c97abe22cd68ae906712aa2b561ef976a94f75bccb6d4a5d95a6297496a8cc32232269c876921114c329ec5cf4a5d95a64b546619669187d15960bd989901ca48bcc6c89ca88b317c42b28458905f101c2b087832aea17549c84459897212d42ea8459229e5a8a09acccb026a19545cd801d191a133c59a89a7222a22cc66393850e7230fc8eb91d5199904d600e813518de332c5698cc3105e30fc52e9917173d297631b8a5d14c24404c61897507323034b468be8905f332c66395f10c6e27e456a8d470f1a27b4bf6482d929650da09acecf192e333400e91d51166645c5cf8ccb198e2b4c0d896a50eba1e0c65b8135181a0e544dc90ed0273255cb6d41358c6e06c452e8a612d1a2fa4180873b073210844aa895712b6419c876911513ae4c540e897b10f3e032c0668135027220b441786e90dce4bd28f1d8d921453b3e00e8c6e992f30fc64b95f11985332690196da992f00746378cc715a60f7c0b29828947b0fac1d4865503fa10ea4f7c3af17410076720801d169d24560d8970c8ee306c4674401d922a1dc400e88a70406518248ac9150ee2656c00e49158ee2245400e88a5147924565698b9f003a4c643b889ef23c6080c1868ccd198e325c65b856101d24c5cae4811b018e4d5448a89930132175c2ea95ba992f080c653853b2d16325c2b9875719923b3ab45c75f0a7606c441598bb316e23d4b4951e3a3c60072664c73f0e7a33224f7c01d2d16227c1019319194e33344f78cb70ac2331c65396b98a8a3ad24f7ccc713de332ab45c01d0ee228f61018a3c8ee30074c8e8ad32632329c31a87712d160e8400e96b784064f4ab45cb9f187e65c46064771803a080c66683f7061a10fe44f92f3074210fa00ecb4f15a65a2c00e8770ad6702fcb38c113020e38723b8ccc32d1659c498c8ca7198e1dc42a38c0d02765aae05f84e48ee31dc41f683270742450c96891f32d224f1c154824b05be0b84299815f2d355a2e569968b19955a4e4dc8c0cad23186c30e83d4ad174c646538cc322325a264d39679a22a43b4bc356758c3621a2979c12725e559c6b388c3ea85302fca145671969e2b4c6619319194e59a688c9667934e43b4af0565d8652520aaf0c1b72de154b629c8cb6a8cb20c40db970ca6334c64a888b4f2a5a578456998b702b6519460655e1abc230fab2cc17322d9593e7d982bd1e1958b63c78f8095ab20cc1f28d4710f223d44f689fd1402252c483934f15a957c6c8e8b9e93d30ea41fa982d13d1578698c952d2bc2516c44f8cccabc34c64a96991d173e0f941f98eb0aa4f) (ReplayFast.packedGroup 6 0x51140ff8c4918662ef40d381ab208604cc0338c310b7f1bb44c7458b8b7e49d42df86e70b16212c1ef8169074a05cc318887d0bbe32d47dc975b22ca04cc2c88835081a4b94b4187830e2232242bc8fef06024f4243ec6e70b16212c3188cab199e0c0405f94609097162c0d88169242e161c9b887ef1865162e0b4858b242e18c45ca8ba3170a177cb33865a8fdf269c3cfd0ed2de11b9e2df8169106a485c32886430b1665840b983a5104a560cb41877b0efe201a2dfc5bf0dce1e7c3f783df22a9207641881b10c62252c88a8a81077d1fbe3738169242e104c2c39371134e44546268825081a597c9ee88292f6231223cfc169242e0e940b9863117462eac5c285df2d8e06dc4d390ed03a204cc2c8882502e6103497293dd071a57f45b890550e222e9c16a83031f351b9e2df8169242e0e940b984130c6215ec45986e70f3e192c0d887ef103a23d465a8cd31956212c9d284bf197520760b48173242e0e9432581b10fde18c440e81d29097419c9d295e9303920761ef864b104a104c2bd840d2cbe4814414831b31560ef4807894d1292334c655899913da5af23f7c6310b0e15ec6219371189a30cc4d390ed12ee44540e981d10266164461890410a86113496784d7109622f23cfc6310af62e8c5d58b85172a19142ef865b106206dcb5f46e7882622cc37381688dd303244e446e79a5615bc0b983a5104a560c206965f240a0e34307861b107a0ca4124824b24c246d428645bf82d2162e20783a503e23eb223cc1f5202511de1808bec858f2004aae42c3970a2eac418941d05130afc42942239f9210547db416984460a2455c81690c62209420692672cfe2b7c56d991d15260f7c18089fe8513088c0b4858725e22b7c144815b27462aba144c3270446409c54981b10c9605a49788adf2d4a1d7494b8adb08060edc5028a071412282c43886312d1a1e0c5528301159e1cec14481d103a65bc409b8141016e02e456682c308420e4496891d12c2a5a941768841104a0b4431d930f0ada26b482591910232187402094fc8587192c2bd895512ae256c4ae911513ae213c38c879f0b161fbc3f486e713364bd440e816b08f216fa144c73b0af623d447d90ed11fe24a44eb895713ee1e7c210884f0e321ba413786e70fd20b0c16389b7013e2492111c2890446161c0b4813d02b611dc51888f9132241642f192671282632c888990b17e511de0fc8e3684470a2441281690b0e4a5cb5292f10eba204471f902708ee454c3c1877b044511de2f18c19175606c4232d98322c2490a111c15f027a178c2098631222228e451d8a37182a2dec6049011036205946f888f908ee23c4601923b030a4c3c1c895fb00ce420411e830904460a62144c1692d2e05a4144846510fa499c4a0487d88ca0a2409e85e302d218c49788bab2d1a2fbc1cc888d247511961448465146223e4478813d0bc628bc1cc887d177a642c5b8487d881a5bf41848161030a019c79e887c946304f4318928d03a206c45c24a2f945e05840b296fd174e2e145b8928d06065ac2517c13d0c6246dccb688ef27ea2e124d6d6a508060c9c6464465ad4a1d74201832710820a2409e81690c625a343c1904502be26b41c88399305a4b448e88b7117da2f8c5188a2f05c205840bb81b132f20f6c0e887e70c22187485184772aba2f74b6c856d236a119428449ad827a178c318888d247646dc5d381612db63cd44ab81af239d223647788f121da25640e88421036213461808ba6851364740b4c413051205a426896c490fb399420a8e5682d30a242c38b9b0c6205a417d887d135a2b5c549888d15720f7cbad488d904a2104201888c92832eacc858c4c82d30ce443e89ad140a28245498ad7082608141448587173618c432d89a5134e26a44d8906721da25cc4af8cff15720f7c7dc9113303a4594a0e841d02d205ac064809d028202dc45b81150236250403385350ac615d41cf8acf159609d49254cffadc20a224d6c87d0512161c5cd96e10b5521f614482978826672a144c58705120a5c366c15b0d9a21f249bcba316f6196c1ca89ac90fb2b5c54993f7155d1b362098205260d16ae49b863117462e14366865a852f20941448413081a4ab43c18297059e0b5481d887d07220e340b085ab15ae2b6c5498acf157206c42a083df19fd16ae1cc83090b5524dec8593f9188521f620982050b0e2e6c7e08937027a21f40b0838f06aa38da81dc40d22853f062c38b9b071a56940b0887d126f2b5c5498fb9157121f6a0a9188852f104c1448205052e0e8c43e8e9a863f24dc18f487d90fa2b6c1818aa490fb16ac1818ba727f2333a2d5cbeb27f22dc214bc413081a0a2410297308513104c0bd8fc1052e16ac268979305120ed22d5d39102f6103c412974b31325bb46c0877f0ef6184430f933702be1a7cb4d86c110d90a5e7e0841302f64c6414b84d120750a5e7e082fb08264e443ae817b081e2094ba59027052e6264b768d810efe1dec16782d5321a187c99b815f19fa4974086810702263b3c40383911aae1afc21084b512ae21f4ca885aaa6330c247e05265ae960e8c1c4965d05413f062099391081e409cc4c877b03820ab441284132dda36040af840f3132070430f81af272205ecba580e52cae0bbc12489cb1f8249946f890ed12ae269c8078ccf17d60c0cafd8420a4cb)))) (q (q (ReplayFast.packedGroup 6 0x126409b892503c2207424c41378932078409b816b14e62fca24cc1e102d6310c09b8c0f058720cc1f081430c62459447a8949203a43b44ab912d10ee106c2d6833f13d5078609b816b02d218c466a8c1b1476313a0b5c16b026e161c161900f1362257c908849903c24fdc511980516e1078680789a50bbe18c45bd83ff07c644940f0975b0eba032417d92e705fa2eda24cc1370b0e1b321cfc15b260d0b0e0b5921117460ffc1f18137181e06c492188f520ce4eac2de81df0192050c503977110f60bec1c9875d25ce2faa0b5c13702d2335460d921127ee2eb20a0ca0506d104de4a3833909ae1914539900f135225cc4d390ed134a419c2ef8631058616ac53b8ab3170a290c51f8ab903a2074cbad9131224a07849d58173074a04cc0a08137013a05ac2c888b9116a30c446f893f01a20e7c28b827304ea1262161c9470586191426b900f134e43b40b4863108260c9c41d83ff2e560f540d796f1240e074c05b8ad511625ccc7e4820507c628ac91f4ad5864e0ffcb959691237e331491f8acc94e7403c4d390ed134a25242ef8631036e20cc1f0941d077e0ac4bad42c3928e191426b900f134e445487685df0c6229cc559975b15a64f141614ad3970a44dc6264ab387c20f8c5c24a77836206dc5c24a73a01e26c44af89a70bbe18c4b468a0b07c644dcbad82fd17dd282eb468a2b144e2eac5b8967905fa2e542108b8d07322a4a4a3c64509ae20760bd900f134e43b490899190816258445f81af240e2ae2322c4d70c6219145d181b107c6207462188dd9066351c2db915711ea252ca0e82b1077d207626b864517460f8cc0f8ad714ce29ac91f968d19a62fac17e89f88c8b135c9088c4307c220cc0db991901ca102c56b928d11ea43b44a4912d12ae282a26bc16909ae313c66a81b70bbe05a453b8a73067218c480789a5134e26a483390ed12e6481c0e981d115c204cc0a0813702e60e942c88ca132322eb4c0e911325fe0f7c04e816b2eb6230445b894711ba0e7c1398ab289af135c0b48cd502d210045d68a7514f24fe491f8ae089af20740b48cd50c8a18c42c3857b19ba403c4d289a721da44545698c4f036e4a344189165283a2b844728853026602dc39a84d7196638f4b744ad382d2335466e881d15a605a48c18bad0362403c4d390ed14ea29e4b788b8d19652b4e66a900f134e445437c90ed0c622b8409e911d244607342258853016e1cd426f96e9196520760b48cd516162eb49fc8ae1201e26c44af8cdb103a33745698ad5189d2b4e53a8a79247d20760b493f915c2403c0b983a5134e43b494f81330b2232842a481b10c62074c53a8a7915a632cc5c68c4f07be20725c6d30f029d2c2ec8c816919aa403c4d391150df243b466d863115c204f4946911d189e112c20091f7223e3374911885301fa03bc39a87390a1632ca559c27518552a06048969e94b758ec224940502bd105e20b916491ef0e5409e9771083616f447b4a3b82864f3251bc1b710660f8451b91648e3f0e5421046058e3e63aa06bc6030c0a06d40d98fbb01ad28de09994b68deb1bd48b24a2f889a3f420e5c75f0395282e20e8879077e0bec585471f90ae23d447c90ed129244b44c88957077e1c7c1de4a0987c6640a4a0c82b11ea23fc4a04a0787c6050cc814a05a4660d9a4ffc5bd12aa255c89690ed1393488c43a4479873211e24dbc63110ae4c0482c49ad859a3d924ccc14315652076807881d134d1c7e38f87d90cff178c31888770836206c33f498f82f6102c45f4961881662624aec82b0c624a341f088f511fe27fc4a0d12d13ee510c43c49298422083c14c48fb8c621fcc882940288cb06c42f18464911b43e4a164593a856164a37ad2513149162e3ab8f8309a73ecc20a8fc488f33324bd841a783861014907416982d2069c09396c482d3134c0d384790b1605a42c3951103fe2e344088ebd0fe66024c628cb1036e44bc64f85731d6a14ec2ae8cbe89a7069c23c8bf3036e162c0b486310af634eca8881ff182a300c5c68c19106255bc4c08d1d13da27d460488e511fa1584a0e84d31d6911e637a81690b1611e444681b1288a490c47f89f721da255c47c89910286161c0d381690b1607fc5c688112a2234ec31888fb225e24a4c628cd9193a213c2ca85731da124a6c528bef0fe656aa47dccaf314a2f72446c587034e05a42c581ff171a2044c658ebc8deb162c0d386f5105e302237ac1690b1634ec0d38c1503fe2e3460c9511180614ecb52875d207e30042b98eb48b17162c44688fb0dea24960a186310b0e403c4b092628deb1bd490d88fb111a162c0b4858727ee403c5d389b112be62945118b7091f7162c0d38b7b111a049c0b4863111f62fcc1ef85df2eb64b94b628bb70606305247dc58b034e2dec44686f5024e05a490d8c15201e269c4d889ab21da257c4eb817325ca5a0c5db875d0f060c0c60485410f461bb4600929f14b61082446c58b0dea069c0b48c0f174606c492190ed12ae21f641292e522922facc528cce90971c1cb5a46f5834e049cc54458ba4b605a20d3c58b24ce162cb4b884b02d2485c1d2858b034e06dc2f98a5102e62094ac186310af61034a4f838906521bd41ef81ff1d611bd62f98bab172a2e9c0ff898103562e648e584cb0de9212e0b495110b151b9e44d919e834f17cc0b98d3b2a22) (q (ReplayFast.packedGroup 6 0x48544c68adb154a2b3c56583010dda3a624c6c62b026e04d488c89a7136243b44af91652bc204cc7288461195e5ab45ee495b98922ae488c817b2dfa26c44c68bbc8bb3171c2ec893f241d17ee9088c4315ae256c6078395027617ec66a83e1124917ee56b895b181e04ec1ca89610c3e102c9088c43199e299c5358825308236043ae8cbb1be210844aa895712fa43b48b285fb0c6a32ac2b29549193537c61808cce92b7102c9088c43199e04dc09a841312b622c40b58cd492b7104c4b0861f081605ec56b8a672dda2094c2096fd266e36043ae8ecf17d60c0465d92152d5a326c4ad86ed0a7e486243bc5b310ed34ae71f83ff1a3b3b340d647f78fb21fda0d6d04d035a1a7a4a0c63703624404c6189412f1533fe4aa895712fa43b48c649f983fe59da4a0c3e3128227e2664d13b0ac215cc2b69135275a4bbc3408683296932361f18ad4985b06c4c5f9770985718ac65a9164983b0f8c4ed8395027617f446e4b9b8fce451a585c15f0ac614aa575d63b22412b8e07a948502a206a256ac165072a43aa539c5372645139e39f80bf2e1a512c30184e688d718ac2354a6182a236d251dc40d2d0660b47674a31aaba28be76796a28b5f4a7c86f90ed0b5e46e2503c6370362630c8809467069644e2502c165284127fe1ef924093d70c0c616498d92be5ab2075c40501d63ab4296496f95c62efc60e495da2f23b3a06cc14b02a203623f5c7eb25e9251e1f0862b1066639c8b2482d905618ac1f0945331ce669441689fc927f18440d791d291ef20cc1f088f6924b5d1c46e48fb92c204ec90948f782760e5446ed117083616f42d6921e911b013425a446b8a8e19744d390ed12ee44542354139acf204e243dc4bf0a76611a235d5ab0fce1ce42358852903b14b40af44d7a5b64362235d2cf2446112c87f446585fa59e4ba8445d88ba168a161d02f268a45c20f0c071092d077e108821305dd0776842875283b7112c0f041cb8aee65520d5cb7b072a2a4a0b5c3e11f9105a61ca83012db61d7c4ff89fa826f072c0b58169036204dc0ff95110be6076c31881ab03ba18f493b92490cda14d42b0846b0586490c6248c39300e23d20eec1ab03b605a41f181b1026e54442328bf318063064419970c8357076c0b483e3036204dc0ff95110be618c40ef863d24ee492433685350ac211ac503924311ea43b4833895703ba106c0b08391072606ac048847688d7300c60a8c011812178422698070ebe11d481a896f31421e5c24a41df83b605a41f181b103be11960ed813711f6490c876944512ae48f45f741df83b605a41f1813703fe54442c38c031832630c1c8817307fe410c2358ec1180105a609b81ff2a2217cc0ed81690c7a49dc924866d0ac264640ef4169826e07fc2f981690b0e104c4088ebf1d7a22acc65857724da19b20efcb7b172a2e9c5c98b9902861d7c4c6416b8396076c209816b03620f8c6f8981f11ea43b455790671a8e21ec4ab8a0703be2ae43ae841b05f60324b2d95fa82d7072c232816b08260ed4afd858702b62dec0a18e6088cb072c2c3815b026e135c232927d11424e9c5bd446583b605ac23244d7839604dc26b991d03b62acc5bd88f71525135e09b83090b0e056cc8b8b7b174e050c1808e5688cb2dec5d58a93105666ea0e5c465039604dc0ff951103b617cc26b81b10c620e940b990f3208604cc0e888f511f2351c4c88c33285a30c2322c15f2909135e09b81ff03b60f8cb9c41cb88ca135c09b85f303fe19140e585772e8219b49368baa8397191409b81ff2a2217cc0ed9919170a2e545d38bab106618f4924866d172614d42b081cb1731191609b81ff2a2217cc0ed81690c6220ac32285770cda1844cc48a770d9b5c345ca4645909207fc20988ab0c8a49b4c4144d7826e119486d8a2b144e135c91f8baa89af04dc86d81ff144e28ac2f981db02d218c432285770cda183c30884d68c8b2124a888b9508262e9c455998b32fe2e62232c46503b60f8cc0f81b10c62191446e8ab88c8b076c1f1981f026e161c322864715be4894450933b15962b3433fd4cd145d191e4fc968d05fa2a92322c1db07c6607c09b8adb0c8a2b3c1ff83272d220c041fe875d314119160ed8adb07c6601c8eb4605877a21dc20d847986362064bea446588ca04dc23c8605323a2a4a302c1db0c6205ac5598a2514522e1453b8a311066215c47a88f921da23fc4a4912d1322255c4fb83bf077a21e420e871d0fb219fc2d5c2b32fd911e609b8577322e2a4c5158a2708f22eac31e88a1335217245304479827a076c318968d16e20bf41cc842112ae43b437c91152cf2073488e97ed25562e52232c1db08ca11e4424816b15662a4c5128a29170a29dc51888330c0911e60ed816b15262e145d3895d175511960ed81370c62645c5498ba7027a11945d583ff2d1a062c5b881af24a65ab2232c82b2d1a11e45b841db82d205ac5d681b10b56306c92190ed12ae23d4833846515c204dca8881ff288a32cc5f8912f314a0e4c6508cdb084215cc049922505f6047466e80c9222216bc0ed45ab826e05a40b58bad08ca2b842f981b10c6254440ff8cb32a6243cc0498133111a328226bc32707fe5b0c0a74465836205a4318813d3216059423281d1189e306c47c968d11e22bac5f844998c8e4e020f0c4bd0a0d05aec8e813782d6) (ReplayFast.packedGroup 6 0x5ec18880e52bbe330429e8475092e125403380710dca504c5f8977b24c911869088c4302ce33541f08413115a102c7e442978d0e1a6452d41e1a22a43b4bc38cb282cf036493a80d9026e241437f816714ee0a5c31581e115722a4c56f8cb507be39dc0e982b108c1078688c89a520ce20a4b62861b2bbe0782414cc4d22ba2eaa0f0c8290c1e18ac53b9119134e43b40e88133222a269483389011a0221442e485ed0fce5bf42d2844b128245745cc8b9303c22dc24a0cc39186207845de46ffadc20362230c1b7106211841df44a58eee38b2230c8310c5604dc482894d129245a447e89ed2232196c32e941d254a450442985dd09ba04cc3f39175159910065cc847517250a5e0b38ba30826081406c96e1081a310c1ef8eb0841b225495a4167852e036606c8137026a059c2f7820d199e336c3158461174e44dc4ec83e319b246bc60a85af083604cc1c8839302e606a40488bec841b04dc09a816701b2104c4588461041a10040b985ef0dfe18ac5288ab3094a27649e285af08362fcc43ec13307220e4c0d4809117791296559862b170a2dec2528947272e20cc4d2833d32dd1bfe09b813502ce036420988b108c2083420085ef14d6299c66a8c0f18862e8c43e8ab31282351cb7583ab047a0c240488cd311ea0c6c14f969f0c825f1c4f181330daa459438486350dfe32aa200c137026a059c06c84131162118410683ff13f617bc52883ff13d618ac2f78b7b080212944d8895f314a2dc41d5823d061202447298298894b197476d85410a8e2e4c5cc91971729100651385ef17561004415987d094a2e4a528c62b175a306c528865d1db615042a38ca11982465c6594a51934e26c4876895f253e62940998a8117e127ee66a8ba313d70f8c7e4420d82e617bc0bf8137235e054c94883a5035234b40868101041a21f431589eb15a64f144168baa93d72eb46278cdd13d62fc243eccd518862e8c5f5830322ad083619c83b7064e0c0472e8f6f1bfe00bc1064461b232059a20bc44708922de206cc4610ca204dc09a81670bde15fc20980d9199e31243158825081a4ab43c18417174e30ac97f8133072201fa20bd25b02cd03662308137026a059c2f789fb106a05cc4128a51081a5a0cba5878318e204cc06c8a77082e18ac0e890ed134e19742a08b99185630e220bc5ef14a210340b988252e9631c406c8133106a5a0c3c192e5235e19442bf8c43181e2e8c5f583df10fa0c0c1c98955082e25242fe8635203a32ac18d987d0b4d31c641a864126065ca48b940d9881a05cc412974b0bde29440a880d913964034124819519f927ee2098c71082622cc09b813502ce17bc0a98173104a2944b2f840d2e96183c24d846ba3024712230c137026a4b7c0b384070c8217bc0b988251daa5d2c51788052e3a40a2200cbab08d62e520b3c4130802059c1029732880310040b384610bf6104c102890115262ae41ef840d1d6124063158a77223226944d3906721da074409d8b7b22ba2fca2fdcad71746310cc0b8c0e88c317ec3158167080229dc2308a9315b62ae41ef89012ed511862fd862b02ce100453b8413040a04dc09a9119134a269c83390ed13f649048ae83dd104a4ab423088b31d7d11865208809266e3b3cb7881d1186604cc2308e5093f717ec88c89b112be269c876862b0802059c09b8135082628ac5138b8522ca29f4099823d2dfa0e8c412840d070a1724956832b229e4c0c649849a8bf710040b38ccf15ae2e8c59a8c428803104c20088b102ce08142fd8a932d5e2b822fdc1670802104c45885fb1be227ec71e98ff140b281460d4e3da23226c44af81ab2db537c609b81352ace37c45498ae10c8e2b7a6f8d1191362257cb468a7d31fe336cb568bf094fb2e9cb568b708bf7104c20088b102ce08145d196af19a910068ea81670802104c1028137026a104c2fd88b293f72e9c5028c14931f104c1c895fb131b4964adc949c8bf73b5432096a50f06057c4129153080e5cac5178805242a40a480a8c890af23ad2200c41302ce081456b8ba302ca333c5338a6b22a6210409b8135315210046078ed52db2485464d85e9060227ea200ca6714d62104328857f0c82202416391f1202a32ac05f8ddb265a624a0b3c5fb0802059c315841301ca484447d8ae115724e5c0bd840b072257ec80c964091f718ac88c89a721da23ec5df898f1835059e90884010bf6059c56d8c15177e31220b3c5fb0802104c09b813524220394208901902ce1904315898d15722abc0bd8825272206dc6c0875d159e150432e89a5136225244be895f314a2a9411e9657071e0a8c18d906f0782526c30085ed2aa62b2a4c6c5fb0802104c09b813524220394208901902ce19043159119134a269c4d8894912fa43b44af96ad11f606dc5df8bb702f620949c8823d2cae36043ae838f0546302418d906f0782526c30085ed2aa6300247dc8fb17e5059e20081270826059a4adc40b02d51006200841312b604dc09a88b112c2187c8dd495b880217ec09b921112b62b8456f882d1571256e2fd8401242244644d3911512b605ec20588bf19ba4db466d495ba23226c44af89a7222a43b43158137026a31246268c4f2d5a05ec20597c5177a1f9c1d1823d0bb20e32200c413026e04d42fd8a7d08022024208895b02f620949c896fd266e5d2c6c0875d1d9e))) (q (q (ReplayFast.packedGroup 6 0x59e567813b181103662f5924903fe6274915407f80fe120205ac49b0d3d01fe315816701b214742dd80b5323205cc03f85ef235e06a49e28c1b0c564f1497f8c2b07220e4c099831e835318ac5bd8bad128e4e5c0998391072606a40488b70816b02d428e81670b7646bc06c807f0bde64640b9862b170a2fcc6278ab313b2106c43e85ae8b7703640b3851d00fe64640b9862b016a05fc09b85bb0bb24f141ef92ff18563374a2996c7072204cc2f285911941176609b8bab105a2eb22ddcad3189d14760b399190c5602d40bf80d9026e002461f8b9f278a0f7c66692752d8a332c30d94532bbe54b4c0d44978ade41d224ad067093216d48894481816a310c06c8167026e330cc8c8ba307be0c440db817f00fe3354b758d470b6e0c6c4aa88f513da252c20d88c319a646bc6078393067a2fac0e881cd2f8e024431a80b7103232aca0980c9136901fe2f7857f0ca2209420696c50c36049caef8153074a01fa18fd8df17e1062632788272f1902d618f816702e606242f780d9092a18ac24b80b50a3a16ec3208ed5090227641f185ef0bf5120632083111456289c5cc80e90ac64c4c3bc84c909021a7c93d89e30f9d16ee06c96e1063e059c0c485ef082622b42dd8b99226e32fa2ddc31101d2158c9898779099218342d887590fa1147624a8497016a18ac18f816702e606242f780d930724c3c0af8b9914aa176205ac0b5092e1254315831f02ce05cc0c485ef0a3a19042dd89d907c617ee2d7841b02660e442c899128b7719045ca862b0a7219744d38977017e40dcb55451d816a125c24a862b07fe0364b70831f02ce05cc0c485ef082622b428e913713b20f8c65885af08363b1429c813307222f947f9451d8c562eac5ca85392d12197205ac0d90622125c24a83ff063e059c0c485ef016a16ec3a68e530a3a084c51383e31d11147606c816703120c7c24a84970b764c3c289815f0c5605cc2f7851d0bb327641f185af083604cc1c881312a8d1476c3e851302be18ac5c984012a1214f44d289a712fa43b42ec80c90a3a180c25e87668bb33b54987831107fe17bc2ec81311b6a4c0c8e5802315d61214ac545d98266052c27291cb016e504a2ddc56f07fe5b8420988ad1fb63f24b95853d07c661f45c94497892a0364b70831f02ce06242f780b5175a306c1888497196616ec66080e90ac65e5c9898779194218341858543286a5ffc5f845bb81b25b840b38189063e2eb424b8cb3036218ac29c87ef0cb9125e0d896e114ea29e431585ef0ade60e4987987d19823284a8489a721da4a7c0e98133016e04c46da91cb2fc1125606c8167016a0624b708cd5063e2e8c1f18c0f140e334c24a8cab0c6a06c418885ef1ca602fcb7d82fd17d60eacaa7449586220ffc2f7874d1ca6536a230c4bf14e5062609b80b5181a330c315816701b2460c5cf96e1199a27641f1841b0726288c5f440b582ce06240a985ef01b205cc94883a507fe60b40d480b501ea21920c4c167026e0c7c0c48cc3173e44dc6658a5f14c648fa0c4c16708c2062453a8a79016b054c2f7958f02e64a441d28b8d029e06a45718591313a0a9c08080b488c3059c09b921719990c7e8c181668313485c0b3c41302ce0624102831f15ae2a4c570862b07c64f14b9c8ab8863f062418f84611202062418f85fb08c30c7c0c48461092a63fcc1f8b84892b04dc482846103122e8c18f8c4322ba2424501946719a62024320883314ee2acc481894b077e4abc18d90ed02ca43a48ff888b07220e6440c8beb0c12172415898f322e5118618f818902ce33545d689ff189d0c7e2098189040a0364230831f092a18ac2f398ff223224dc0d58b7b134a269c17d813b284225f487692810b7607340e88067016e180cba495871731125618f84610312303c60e8ba2863f0edc19c8189064e104c1028137120a125442488091d7a3aa43ec831f0fed125624a8461223226c44af89a7031263fc505449588c2062409b890501b22e8c0d8816507c64eac481890921da280ca338cd30c822024814874d2de232aa230c18902ce33545d68a0502ce3354315947f1362257cb4683e917e106260b3818915ae2b84315921115724e5c1f08833128e1184557833d203a25344a5916913fa6392230c62b15720f8441998e7128e04cc9cb8391026e24142308641101245cc2ee865b134a252451b4461957204dc4168ade8313059c9088497031244644d390ed08c248440bd8137120a036420589610c3a125445f95df12c206bc205862b101205ec0e885d9127e04cc99e85ed1ca2112c4a0449592c2070430e840b031244644d48973134e43b43158137120a118440486412422059c06c8c4f283a45942ec80b7026612520c4c16719aa4844621883307c211840bd80d9081625840e0818907322fac205831101ca4b9cb2b876d055906260b38cd5026e241420d8925222e256409988190b7a16b4478908f267a062464d807117d51186908816708c2125e47d816719aa310c47b8c0e88c3118488c89a7222a43b4315921102f6059c09b890501b2102c4b08611035e18740e88133092e22fc626929b0fce45cc2ec85a50bda112c99e95df1281125e3159119134e43b44b081af03a602dc0e8813303821874308840b135225cc88a8c4f19ba4bac3f385d9092b45cc2f68ca10b4a112c53c840b0bce) (ReplayFast.packedGroup 6 0x2eb46278cdd0bf62b821c1c31101b201fca8885eb233e12540af8a770c722acc25788330b1611e40be8177236a12641df82a30a3a10042a9838301b659b424b451d8a3a2eac56f98171831147603f863702721474549449980fe252c4a485b7309e2eaa23ccab308f22eac56f96eb21d256cc18d8391073220643048bee88f320cc5598a7700fe04e4c28984f1526255c4fe894908364c141de83910732206418d860916e110062c5831101b201fca8885eb233e15ac31c8499080205f40bb8553236a003424b84c702321ea476592e70131100603f840117562b7cb7590e908f256ca24cc58b01b201fca8885eb0192036c07085530931162e03f8a27027229ba2a9d1f91b6a412a257c7671899126603f840117562b7c4da96eb21d2206418d839123e6414a24ac0d900fe17ac2098553092a5fa44554495b072036222fc8251b01036603f991d01b110061f08833036e6144c27895713fa2524302431f90ee12620f0c3e30fee2b8209cc63703620f8c880882b0fce42ec09990dc8263052c098407d8ebe01f48c240d983c201fc31c85eb01b204e40b981ff13f2511492498830eb64a449a992fd0a6a04cc18f8401036201fc2f5863925fa04cc3ad85350e22117c24a9267095e0bec5048cb31982328439e8a0c892b104c6588c19197e2fbc64f88ab0c6a629423a96a50eba33fa22fc07f19b230545f692670726336c1f18c2c880301fc5ca8bab174e2dec5cc8b71080218d493398a5175a1d7c67f431f827205cc03f863903fe4d4c2f5924925fa04cca22861703c21c44948988301b20c7c22f849524ce12bc17d8a09183661645f844af8eb614d4664885f2b5a3adc3cb8e9a892b2fbca4a8c9e88bf01fc66c8c49182a2fb493383df072630b466d431f972a2e145d38b7b16e218d437a4139827203640f0807f063e12540d8845f159a2b7c31a926715c20f8c18080bf2df5117e0d8807f02ca117c25792670b160c0453d888b07c61fda2c5ccb3191a300a257c1b100fe32c460c8635072a04ecc4381d119ba23d447c96a5105e25f4478875d197e21ec91d445f82ca06c403f85eb2d1a0c0444583e3095e499c50f8a7508bd12be6588bef073229ea24ac1e101b20c7c09c807f172a2eac5158a27152606ac22f8b7b027602fc64b96da88bf0ffc31c88092e7e05340aa8f0f227640a491793ac827303640f0807f0272117c56f8adb1572499c57084738602455a22fc13902ca29dc06c81e1063e117c31a84731865117e0f080d9063e04e40b28a7700fe117c9338c4d08e70f7c232c3011115117e03f845f19ba313c1ef981713a2306c099973e88bf05943258a7700fe2accc43945d15aa04cc48189091406117cb9f8bf323fe20cccdf85b310f2059c45e875d097a0ff222fc6390bd6104c62688ab337e19ac2b08cbe863f01fc66c9267063e336a09cca7701b2078403f8b9517562a4c5c28ba70c6a499c5d68ab3027243b44ab976a827307448fa81332e7e2dea06cc1e100fe18e42f5857f0c9a104c42480d907fe04e40b981ff13f25114924988325224d4c8f586171156209442096a5149a454c2d38487002a1cac99c83cd1f4504e606c81e100fe04e40d8845f08e61194566447383c2036409c845f036218dc424807f08e61cec24a895721da44540e8973d109d125618083ff2d5a10845ee83910612162a239c07f0272078406c845f0362119639c8637017e5a3cb78445f995e59e4657807f15b6117c66d882f197a5a943ae86390bd6240c4bf931526ea032464e857308e611945f6447387fe0c24b2b80952ef9117ea3383e30dfd04e606c81e1172a06ac09c8ba681b321240f0807f0c7217ac2bf864d0826117c0ff89f92492620c94888ab01b22094206814b0b4e0cdc83786852269117e53b863703c201fc366845f095e11cc5668ae1157220c4c2784952a86265c56744738c6e01fc2f585fb1866313c39c85bb081a01fc481895712fe275498a96ad01922ef418492e70eba1e0c61c853b26ea4b5c3ce8c3108e61b942b99652895f01fc62485fb15b5117e53b8b95170a20c4b8641e180fe15dc3ad90fb03fe228444d81e119622eac56f8cdd03620f8ca2e879f1205078603f857721f6226c3ad81ff0fde12bc5d68cb303c201fc2bb90fb11361d6c0ff8ae10fee0c44481895712fe4c5406486470eba1de43d78cc126ea3284210845f10530bf45f8445f86225a3411e9447012a0a7422f96868fef0e541cc8c1b2d1a2fc2323c3ff25ce11945f844af80fe15dc3ad81ff21f6226c3f783ff0c6e18e425798c322021f9c85d898f0266621c32344af80fe15dc3ad81ff21f6226c3f78b952cf201fc2bb875b03fe06ac4ab84af084106ae5498829035512be03f85770eb607fc54987f7173220ac31b8ce9017e1cfc27382fd095e112c5b88537288e2e4a414d68d07322dc23fbc3ff06221de407492e716e211961cc84648fdf01fc3668bad15c217ec62746cd94ee01fc559882b0ece61442db86cc8ecf2acc5c28bb515711bfe80f945c8bf76144481915c8bb315b431c857f09864284b3e81c5236a5c0c85145bba1da44540e8973d2b551476415807f0a3a44547418133310e06ac492451d9206255ca2e81ab0835120631b90ed222a63cc741431f80fe0c7c6578ba715b618d4c4381332e7e06a218fc8a1329d06a656d813b1829)) (q (ReplayFast.packedGroup 6 0xeac1ff932e8fef61cc31046cd858e454c321901520525984366969a834b041c08181a48c0318041e047f1855e0ac474093c31bb502d641f860f339a17bc0a980b48fdf45d483e47eb8ade1d343e7479f90565ec23cec8352d811dd63188635194d156607485588ed714fc23a932325d2146a3b3c3df1ced1d86a7582268e670e8cc6947198da21d9237fc3a318d91bd62959496892f030c24b46e9862e212a366c8450e651a5620995fa8c8f00b44c3435186720d4230bc6a72571182641299688c0b0e441a14465867a11922fdc78f203517661329860852f111c14b45d389be3ff22dec2031ca916ee35e93fa8b6f1ea49e545b586b657d22d6c6312239162e01690768aa7080cc1b451d803a2c6a268c5ef14c113060239946895f1dbc3b5877502be1a7a24cc929319d008601094bc892b5cac99842438746090a240c633270d11e62a089d288ef0994c9444738bca4d8a232c26111e5118e35495208843427c4334401913a575a1c1c3e50b6d0d3eb1d97a715d5078682685d32d9506d642196fe8367145c99a41ab838e131c8d4406f8c723fa40e2817700dd06a60b99418830f18dc87192eb171105a639d95b12db5059e96d99c282ab1044235413790165b3203fc1ff332901ae09b806b00fe04d4b4b8ccd120a5444c8c81ff0aee0c446538b9f2e8218d41f18ccb28ce638c50080b7120e1ba408d413993c61c2206cc1551b6901ae03f991d00d501be31c85eb0afe1934b66949d1a5501ae06c807f0bd60e0c1ff806b00de46bcb9f818b143e05540e3972b209645b2037c07f01b25444035807f0bd6287c1c1883b01b2667c93383ff0ada325403781b102d20c0409c895721da061c0b390510bb2175c2ea974a830f40bcbc292bc82d3336c56d8c8d1829059e180813912aa2564478816715c21fdc0b441679412601c0b3416995c2306c6508165027617a40c341398842078420e406f80fe01ac1c180d90bd6287c41d999f24ce289c5d38bad16f62a4c0d585d92db604ec5cc895512ae05a43af912d21da16b44e4406b87060ffc06c807f0bd619342098c95261e01ac34a88ab104a454c417806f02720c9c822972b23f206a20b1c2fd08ed04e6209807f0bd6036464a88ab2d4a1dec4179153104a1a54987856d2a2218e4a57813902c606d409990cf036610844ab90ed039a02dc98e850a8367104c1c895fb061206ca0dac8250c7217ac326951d03521f7c82241b3847a420488694b10531058e03f80d9082617ac64a88ab0c725444a57869502c60c0466c416380fe0364a88816306022b6a0d4c57f205e36d4243962a82c718dc17d807f01b204e43f381b10ada54441ff85eb060206a460a839532a6058c94985e9047a019c94c8c9c82c718dc0d88825072a04ec1a792a325260c6c4818067208a0e3c98a8177019246d408c406f882601fc2f580d9192a01ac45595110706289c5d58ba7035601bc2108957222a5fbc09cc8252d9a38fc517406f89a201ae06c807f0ada54441c186390bd65a5c188806b036201bc66e8ae10c6e05943fb8163027210844aa895712b2419c87688f1262a074c0e880c9016e04cc08c902f00ce49fc650416399ba18dc53a81b13072057c60d813b32a64a4c2f480671942115c8b896d5096a4e744f191a682735a34414406f836201fc1f1813915be059456a90eb18320e64b468bee80d70364c1c815f00fe5a5c1c1930f0ada544431c85eb0afe19345138bab175a2a4c0d58637105601ac210895712b243b488a848111e24a6c74180b70fce04cc89d96cd127e060c23180672fc2412c1988d2a80d7100406c807f2a222a4c1c1846516f604ecc1c8b9903565a5c5d68bab14522894513815f0bd632542b6919107fe18e42bf864d295a2e4c0b181af036606d403592a30fce5b3471f8fe9293a05dc68e406b8bd208f41288bab105628a4512831107fe23bc4fe8183030e01ac03785bd116e21d448b875d046a0bdc79f8f3b01de124c6f68f41057e0aec3db82911e3d058e2f4813b1056192431b89b92526480447a88ff00d601bc2da85bd02c644b44fb86070e3221d494d84c10ec21fc43f54465ad1a100617e8b70877b407cb0c438380fe03642f58383333e499ca8883bd18922e1455c8c4f02ca2accc1443bd81b201fca8885eb0706667c9338a77077a0f7c200847315c20594232440187be01fc66d8adb106616dc8ab981721da252c60a83bf056263ccb9f43bd975a2e9c559883308022e643af83bc88035ef43ae83bd8602439a1c1c383092a057c53b80d900fe18e42f5864d082654442b68c9511560ef46248b8514822ae462686370932240c4ab93152d5a03245de8309080205f40bb8479236a2fcc08c83950276645224cc637148218e42f590ed251226e40e88bf3026642ec24d88032db10ef6209838300fe17ac06c8c95115615b4a88849502be18e432683bd175629bc56f90e9302e0e641c88c1917de11e4b6b43bd88260e0c03f85eb01b23254455840d104a15b4a88849502be29dc31c864d30a2613c418890312ae25241de83df144e2a4c53e840102ee11e47f48b7b0fce503223cc17d02ee46d411e8309081a15fc2a980db098e0bdc177850d10fe6342200c23d081a20941c796fd293a1f7c85e90be877b106c1de839106360e2492c8161222629f4549438380fe5a5c06c95110706) (ReplayFast.packedGroup 6 0x5fc0ad89db02fe056c03584e70402384c63d873d18bd08060bf815b09ce01ac10044e78ada3d1a05ec8a1114a18f409d817f00d602f472b84e7120a272442f8e7118f627ac05b93c31c860d246f589f7b23a2e424f5c06b1cae0bfc5e7982b017e0aec1588c5f1c86393c2b6942f1cd2022c3c9811905ce39ba4e4ce6d057a0afc1598e433056393c022955b014e40a4acf44e782ce42ec721885f057a39b205ec8a5027605fc03584e7120a2724c1580bd017e217c62f856d1cd227ac96d98bd127a399c25a8d8f091a31624f5cd5513c70c241da49c98276041c71b40bdb0562724b2380bd017e4b6cc5e893d0592399c7358d8f1c921244c2f44e782ce139c4edc10b020e1d6a4a0ce9b1bb60aec74048f79be612b4bf988ef90766172476ce071e1a0ad47aa48bf9cda217c728989325b6375415d8e4282e317ac2bf88a10c7a193442d885f2e3a44ec7f48129126605c2273d0bb10be2722037c4e7117e008403788fb015e303a461c727263922fe273806f004205fc0358bf9073e056c47b8bf689cf23b4010817f00de04ec73984e7117e3e244618cd3027639cc4158ccf12821cec79296371fcd22fe18688be91db00840bf806f027639cc2738cd3117e0c64461806f1f1200840bf813b1ce6139c31b882b29ae2e8c4a089db1e4a0f7402493df044d230e010817f00de04ec73984e719a922fe010817f00de21f609d8e7303aa139e0ad839f82ce17ac31c90fb03ae32542bb8109022621f2037c02100de303c1cf802100de139c0bf815b003a20449d08cd290a34f2472746058e761cfc65444e7804201bc669802102fe139c49d839f00de22a418c813b19aa20ac3028e9b12823a04b1b804920125fdc75c8157308619f439f812b312a0ab465583d50ade2f9a302c02100de335441586490c6e22a41cf843303ee2e8c0d8997113725c3462188f519562144c1c90670ade3ebc6ac8cbb32864c52273c39f004204ec0378e37086607dc7308cd510a2334c5d18c430c6e65c21cfc021115a01be0bf806f040602bc1cf406f80d62fec0bf813b00de056c27382031c6d139e0bf806f02b604ec0358c3a80df02bc0b385eb0c7204ec0bf806b1156230ca578a4f338a23bc45f87e722765274225860511da0f944bb86371056139c612806f18bd22fe0d8806b117e32024e4ce431cda0b046ea485180420e5c010817f19aa2e8c5f58cd3036220acb8688bf19561f9c31f8850931b5c740ee49418c6e0af415d8fa510a524de12e8eec917f477c4dc4201817e317a010c2011c8200820d1d50f044e01240d14877a99e135c11345e187ea63da2dfc85f0e5116f6342991e8b2b0f9462144d59c32379421a8349095a217ca5343ef904e39d2010c02115ad08060ea802180420fbc100863d29a2229426a85bd015e2aac00e98850cfe2aa226ac8a529a221da100c20109aa06c42ca9511183220acb868c028b2b06c4a8880af003a60d4abe85950b7e050cb3d940313ea178447e94bf191516564a08cd889ab2abc0d880af126e0072100c201114a534426a85951519135626a820090ef02bc43b44d5914a534443b94d10bd646c45494201917e080426a8b7a840354440578201131a1e1c3ab801d0286204426a98cb172e02fc39e8e79298a387a4c6c7870eae00743f9873b10223f92100c20109aa55f45d44201815e0074a0185e1040213545d3945717252506a0185e1193922fe0578941155d0fbe010898d07de18f403589c913c627ac09a88bf0be649240ff8bfb18f6316462f866d02861cf42a28ee70ac212fc63449eb93c618f403589eb13f2492463d8c5f18b231a439e8635017e151425f9023230927ae2f5857f13c618f40d8864d00d62b0c55e873d0c6a02fc0e988f51a8e2ad441d8f4b1c32384c42f971d0eaa42140e28fe893d31d54392938a93c718f403588a131062b124e8c06b18dd272603589b5aa222b124cbcf1f06763e9a4cac12b29810fbe03588bf2a2207fc5fd8c8118be0fbc05f96f9102231bc70b94c52741263e4c7873b0e7a31824c7cc7d0e7e31724c6c06b1722646445f487d895a5104b8e907887df075c03f88aa82e342143aa402180420fbc66a416d8186368c0b6817123690fbe4618ae118365344057801d0362050c43e83ef297e337447f89f72b950fbea888cb28043306c0108cd4830f50fc792402187de230c4c6801d15c253440c38021175d061ea68887d0402050c0108186931b230c5708bad29a266d44f443ef918626341f78bac931b656c54b4987a1c24c52476c1650362274447685fd204125de0358c80928f01ac63d45bf8be60804cc880672a1a04cca8898352afa51146588c9f19b216fc5f74941803a20440ad93a115bd24de49b8ade927f351cc2749378fe6477c92148fb82fe23ea494c06b17f524960358c24920310c42178ebe91f700740ad88f7827a39ca1cfc39f003923ce4158831189d23be0358b90918701ac64145a980d62f3a2cac1fb1d7d135686d802087f30fe41d38d9883ab01ac63a41878c6215ec0c389ed13ea26542d499650b2a2e1453b8b931062075447292a909aa2e5245fc06b158921f63f98cdc804308041d4817307ea27a4cda802090f7109c2158f7090ef508c00e487598f61ce462f48659c0e3dc415d8f0c848b209c122485187fe2632425c8052e5120b632195029053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25457d86071f1219c45a985751fb6136c7e8846d1fc209ac8368f248ce30bfc57d460786fe12a60868ebe86ff03fc70c8035166e24ec254837f0aea3f6c08c84db1fa2449ca7a898526ca559c96d437f895200d459b837f16a512a65148e19006a2cdc7ed84dd09b63f9c7e884a9062e1eec57d906d2c7d12a601a8b371c323f6c26e8fe709b63f4435f80ff16a614ec5a0977313d103fe70c8035166e24ec59480ff08d23f6c0888f89224e53d415f803f20fa3f9ca178fd10e4e1b0422687592ace2d2a234c4dd09b63f9cc998fd086ff1cf489394f52a063f9a07fc035165238646e480ff06fe3e24a7a82bf20fa3f9c7e89877091a3f843dc8fda86ff372401a8b29166e0c5c57d837f1fb61f1c7f0963f20fa61da1bfc4dd09263f9c3dd8fe081ff372401a8b291c322cdc49d83b716a615147ed85790a2623ec05d873d1fce0dfc3aa871501fe1c9c89340ff81fe38cc0289079124e3d921bfcda90d6a27fa01ac93b076e181c2bb81cb21f63f6c234988528be12a4083810101de3e246e48e3300a245ec73980351eca52641bf8feb05d63d1412e851f05663f843d38fe6806b11a4a2f84a902023724303857721f6072c8bd8e73005203bc71981071f12122405393c9018e3c9402382691fa2511c9ad8a7f006a2332254c46928be080c30385771fb643ec70c8671021a02542548f89162e0bf457b467188d2181c9128577127619c47c481191a86261617387d10fa60aa435a87588ff7235c4c2446988d2372451586070aee43ec2348dc9263e3f443388fdb1c32282c591848b1fc25564a7a44698ce23e2430385771fb643ec0e584691c324df47e8802d091a2a14593917b1ce6060409f858d1d7e3edc5818fed040603bc1b08b151c663c9417e8035119a4d6a234c6070aee3f6c87d8a2314162c8c249848d1fc23f4438184688ce30c44303c7fb0ce23e2449d8d7b1afe181c31e883b10d221ac35e8755210a1c9c0e38f4f1a8528ae0808ebe8ff728ac6e487fb1c3219c47c48a35146f042475f4a35a1f63f6c9be8fd1091a2cac3cd87930f323f847f597951fcd1fee338893b016e181c31e883b10d221ac35e9079224d19c6338810d0222040c0eb945f1fb638643fd8b3a8ce319c4515d8850c7a181a338c93b0c0e18f441d8869310621ac35e90791eca28ac79282b51c32041c0858670945737746e4992f20fa50fc5648fb71ce63f840c09877150928a60898ebe944765545058b23150e01c457b44a98952136c7f393691fa128361f19868935b26b471944a989ba137c7ed84a91fa1282e87d87fb1fb5282636c929c940f0404a7a4a0592ea438c90198248ff7137426d87fa927724ec5aa81f91d7d27fec3b8fe093fb321c6478545194524ee49d89fd15e22d54ca78d791afa5a5c58f89b316262cec5b08b4f168a06f44198383097e4c224d9d5df01d21de44d9860d0b8a495a4fecebf04062d524e4cd112c7d24ee4e4893b163e2bc45448b13166a2d6a49dc93b04063afa4fdcb5b0ebe2d124fccb3f089a2cc24bfc2b51c3124ee49d8b1112fe2bb24f5c2d51e89272630389c916a9276e8698620939318f4c41497fa82e2d6249dd1bd0c0d23ee3ab85b91fcd23deb0683a1024d23be1d08fb6917f55bca07915c8ff73f9cb508fd08c0f18143ab8fe68c0b181459c873f16b9181639d873d167916e63028cd10e7a32b228dcb572d522cda26ac6a332690e7e89d84f50eb5076e34286930ea5061e3978846824b04f409a406f897e1d7c29d806e817315ec2d681db0c0d01be32488bd12fe27f42dc851a804301ac010817f00de212405c8d7f1af6061c26a815b161e5e042c38641073e2fe451a812522fa010c26791b528e2610c0958f251f5621f428190b51fa2217401c87fb1fd921f66978fe7187a5f7a26ac18701720084739813d09aa0e7c60744d580d623ec5fb4187817201bc010817f027639cc0ad8641030e0494021815728e2610c0958f251f560cec7db9629187a37bc100c1071d7d049670c81252c6e075618694f4830f02e4010817f10f904967f388670582061a05cc0b900de303c03588a517f502f6814886d30ba3bc205cc02100de02f405c812502fe056c32081d50402216c42f84d50e52010c28184f330864d24cd644d58172008403780bd024a0754100963710be216c451817f02b6190449d956d28821c9cb1398950b3a2144007803d2936171c2e488bf11de15e40748115086632ac05f84d51c0d23be42f885b09d6573c1e683430866509a45fd44129da0464219920c90a3055cc21961e840301bc010817f02b6190449d88f722fa010c0ab984302560804bf997f710762f9cacf810909cf19f475c420199be3bc40b888ef2b9d05c6262906b312a5a42092c06b02e102e6010806f017a04ec035820109ce395c09d817f00d62414428885f1ce231d45328a691146333c17f8beb074e39846aa833f278650bcacd823d305600940458ba31c9202e46c781b102ca014c921823311ea245c09288b690a339b44e482bd057e0acc3218e4310a260aa273c06b004201bc05e8170840319040b88e57117e0af415f8e431baa4b6caad8e5082e30c3463a40bd827605fc035863d114a228481280bd02b624ec587978102e2080447b80b722fa010cce391b5308604ac0e688f520ce320c5c8934f28ba30941ee94688403) (q (ReplayFast.packedGroup 6 0x13c6e48f890a32029c22a8fdb01fe1cb417082ad05ca3d141698fe1097635742ec40ff9b9211547ed8799006a133c7f5871701fe41b412884691fc21a8c24989e9137a271484389892e6e3ea4116446984a236bc1408f452e6e1c648438517125a38cc18282e3044511560538dc9006a133c27b8fd101fe3fac39682e1055a0b947a2925f1fc20b4e35d8daf25a24f0207fcfd10d56372401a84cf01fe3f8413b8145b0ee3fe4bd189e881ff1c5c3c6802d0d56110c01a84cf0d7633ec6d793c105023edc19c8f4504125cdc3688917123e23144d188e912ca254c3a0845108aa1d8c42487e9091e161c3178fed0b26603c0c081451f55013e6e4803514ca53d47c48f2504d200ac26784fd0a063f6c7e886b3091a11446f7896d11a64d6c03b8e3300a6282a01ac0350952013a054c5fb05a500d602789e101521b0401f8035012a08aa01ac0351c32146c7ed80ff1fc202a4027907d08d23f442458b22806b146c07f80a9009e278468880950069146e28d804e81ff02a4aac804e815302a4a7a40359f123f6c7f0879b009e278401a99331fa2122c5918b2b27e63ba2054ca2b009f27846e4804f01fe23ec70c80a91fb628d424487c71fa241b4146827b1fc235847a249ada6ca46ec96d48fb8d825dcc7f593c91a22342c0858f6501e2094413d8fe11fb61c747198f450f1e06ca07fc04f13c23c9447d8e1901fe28547f040ff9b9202a47ed88fb1c32013c4f0808d092603fc7e886bf135928563dd86b520f2534a47dc0a91fb63724792802b009e27840788e3300a223ec2448a151fc258fc25a8077008e1afc46580c72ee6267c0538feb0bf63d9250ace331fb6278401a87bb22ce3fac81885171666151c5a148fb93c2013c0548fdb1b9200d447d8b230a8e2cac3dd83172c7e2bd2054ca29009f37244f08f89142a02a470c8a231fb628d451b84b5088a4d942f684b908fa013c3938d42946f372450a80a91c32288c7ed8a3513c21b041078f890232459c2958d430e4e540c05687590e0e1becbe99627250e530c171832f2d362b4251ad07d1fa2136c2468b22944702a450a89e1146a15d45114a359b923e240548e1913c22854360907d1fa228d47f08a5b1fd60dfe3c8837e946b27843dc8a23aa06449a054ca151f1237244f093c9008a4f0c6888f6529be4c6c71980a9146e3f6c51184b51b724d9423e804f0e421c8c3e991bb0ead013e360820f009d288e8b382811fd63d143c9871d0a2e1c62054ca15008a031c0548dc9006a28dc7ed88fb1646151c77495df16552856a7a8dc9146a285451184b5008e4b8c6f74a23942a3f6c7c48f2504d2278401a86b51bde341cb01935529be029c39380230eaa011ca23979715ee14e457c4a1589122784a7a8f891e4a09a401580f31c664d6c46588d3210e268450a8fe10d524f9ca9e8a231bdd28d6a7a8a351fb6372401a88fb1646151c7748b2b27e628d47ed8dc911f600d4591854716563ba47c48f2504d22bd44f087a71bde5dfc8624a3593c253d449380f31c66285451a8fe093c33f9c4f08e1914f23f6c26e8b3a94f703ec75f4a7994522784539ce191fce0afc7c44a6981fa3afa4f0cfe714d2042c07881031fb638cc6e48a732792342c7b28fe10d461e5424989e11e8a09ec8368fd1096a13645914a739b923c9415b8f65014e0b3c0638feb008e191c7e84a6994ca4f2428c4a659f125fac7f3422d845a3d12531c79b23dd29860d98e3294bf37247e8987714a9296e3d5936094ab00b43538a51a6b651bca9e4a359e4a1aa46e48f8904d200acc3b935b1196234c6f7908713424f9ca9e8a239e8a0b847f54a158d6a1ee4509c7550e4e37ba38cd7372ebe1c62505c2df1e8927fe1b991d893d31e24a9d49c985aa3faa4d6cf251b920ad4bb98f651fd61c9c1669079219238cc3c38fe12c7e1aa4364986528de1bca4c2c6c11ac924ee04e80fe8f8f112cc9684b48deb43047a242d385a638ca374c09d27ce015477a46718916114228dc10f1d7d11b6369829325390dfe13b82b11eca009c24886a72a7a4b2c4e28f4511a26194116c2df1c6503fe24584db013f1a9c838408d813e02744d64035927600d450a8b37142603fc1bf8f890ce2146c1168095010602340768afb214611b46888f2504d63f8438087a71ff511b62ba8fdb1fce5ad426c846d1fa108b6338851b0aea0dfc7c480ff006a284c50a8dc9045a1ba438394470fa611c435f8db90e4211f4027c69f009e1d62374cafb1a2209a4792422d9b9219c428d85751fb60dfc7c480ff006a2cdc49d8fe70dd25ad43e884d915f63f44134825d04e6011c255849f1e4a3d147db822d27920bac1a983d08a3719c41bf80ff006a284c59b8b290a360414076803b1fb6564c3e393ad1fa2122c7f087a72c061bd23e3cfdb1fce1f5426c87c6924f1afc9ab451b9b9203fc01a8b290a3623ee249848d1fc21f1ec9f8fd08ce303fc51b8fdb006a2d4c1bf8f890f321e6c3c98fe71fc23fac35a93608c0f03bc75f451b946e3f6a1bfc0ff006a040c1bf831715f6146c3dd89c88a3700d407f810b1fb62cdc49d8fe70e7e13645ab8fd1107621ac0238da90c8242321bfc0ff02163f6c08180f1006a2cdc6bd8d7f16a6151429d8b2916824ca4306861b0c3a13241bf90c9217212d21bfc0351fce21ac28d40ff806a2cdc70c80ff06fe) (ReplayFast.packedGroup 6 0x82c221892312ca22dc152909102460edc7f690691f55088e0a290c1009d02a60188145009e1b04146822b001a342c70c87bb130a372401a84cf059a0b249ff96271c663d14321883b10d261ecc9784891f6e09842344031828a3fac02780351e4a0a2c7f080a91e8a00c471982cd1eca0ad470c84fd0a06088c7ed8fd112d61e3c24589c526b900c6792828b1fc202a47a28259028a3fac0278035099e2f0448b88d712ca088c70c808d00620302111c6a9099e13f42818fdb1fa200e433840a99fd60a2c7f08f250d5205140278035099e088c7b282b51c3213f42818fdb1fa200e4245845112c6267c054428b9e4a05147f5804f006a133c8608f4505163d9415a8e1909fa140c7ed8fd108aa11de0818dc888ab1acc01c825700a61234c18952e851700d402781451e4a43047a286b50f763fac2678727059a45bc71980550516386404680310182236446a88bb11b62f0406882570a2e37240888fda851700d4321804f028a0b3471982131fd635ec6bf84fd09e643147ed852b2f7254a495383cb1076145c7e490b5079a2d2457483e31d7e2c642178384840f014406841459fd6013c01a8fe7028a0a2c7b282b9040d0a2e7f38717099e0d341459559127a3594164906d1fc21a843628f451fa21b241668fed0412110c719805508ee098e1318fb71bb20d4c22a8e7288ef1e24c9a434d9fce3c941608207820638620a2cfeb1fce1c5c0278035099e3724103834d1eca082c15c8e19008a342c7f086a30d921e2423b8fd130ee051401693b704a209e4b0482271f6e3fb41a987d91f5511de6858fe120da13dc13d8fdb1e8a124c23b434d9b923f9c38b804f006a133c1648f45091e3f84351878904ca05141a68e19004e146c2fd448f809e0b247a28053041200d42678d0b0d760a348cc8e19045641b401380491fa239cc22182cd1c66027406088d91176259c45c8bc12122048c1308fed1f560d5c7db42079b923fac7f38717009e00d42678f250d5a0b0415b8e191eca123c7a28257040e3f843c48145069b13dc1668a611fb5081e7f586d104ae3f9c15b8f650582386401586ad0e2e00d428d8e33069a2f0448b82071fa213dc7ed878b0365081e4b283391fce0b0470c86ad040e1c5c26784430c8e3b0c4cd8fdb0b0e1fb43eb84fb1fda21f48a2451b859a013a247cfe71e4a0adc1118f64828b37240a28fd088ab3eac169d0910fb25002111c2c9009f00d42678f89009e0b4c22a8fdb091e146c01f86c10e323f843cd822b04a209fc1478f4500023f442818d4305ce38cc9f39087125a0c14172822280031b3c3cd86a709161bcc4de89bf210e259411c800108a11c6628d9559009d146e24784551fb60b4c7c480351e4a146c7f0879b29ea37bc17082e70a063d147198fd10916118a28dc2d3091e1c8401a8d7b1afe1ad436987a729ea37bc82d82e709e614148628213079620ec40788692066405a247c4551fb60b4c0278f89006a3fac2958793091e00fc360955904561f4c128827f1e8a1c647b291270e3a146a38cc6c1007e08ac13f8f45051e55647f0942f041e4ffc38c8e190e8238cc28b86e88e83015c05680232c4e0714196883b05c60f5238cd5a52189123e7f58f89099e35ec6bf8f2529ea37bc2818fd100721acc2478fe104d6122c22897a32a79123e28284f3218a0f2c24780ed05ed123e35a821300b20b7c01d90c521463fea22ac2d3009e3e2401a84cf09ea13f47e88e190066115401f86c11a8655641158fe104fe3d142478feb05ce38cc04e859327cd123e027845505a61b0401f822b04fe3d14128803509fa386427a8fd10066133c24785fb9c6602742eccbc10b275a64060448f809e115416986c1007e08aca17803509fa3e246a180ad2d1a589a22ac2d3006a13f4a7a42d39f123f9c116848f1fb63f9c22a8fe10d463e243cb8a65009e0b4c2c98f4504be1b3c28c82e71c660b949f3891f210e268449686f3060a122c1118fd1051e41b22c9c2e10a310b4e22a848f0faa3f6c7c48fe71fc21e5c0278feb0e2e14641698f4504be146e0d980ed1c650b4e7f58fdb006a0b7c169448f9fce3e24027810504591156027955914c90b4e71997b90a2e2d0a07fc2bd1f11013e7c48035099e372402780ff05a63f6c1bf8e191a8611547f08277092611a471982df194a3d12234c027013a6194b4280c088ab372401a8f89009e03fc1698fdb06fe38640138d43099e11547a2805304ba11a47f582e71c6602740608d9f11b111a612e8053006a0dfc70c8027099e1e4cb9b8917123a421c46b88d1125a0304c318305013a12347198fd105c641b4148822288ab1c9c360820f0db20a0423495131fea41b4295962705ba1a7c197969123b214221bfc4cf0a0634447e88251091a11547f0879b32423fe2169c6c1041e00d426784f509fa3f4470c8d43005a1c9c1698feb0f560b9c7198051013a030446c88d512ce236c7fc8fe10da6034428982e5101d0b4e393803509fa386427a8fd1005a13e4267837f1fc21ee48b782d31e8a014c12e9737122e247446b88d1018201dc039809b0912589c41d8869287e39cc0c08fb705221c42234c7a70da61c84360820f05da0a04853903305d6203a22ac02d04a20a047a2805300ee232c466908712ca114433a823885a71b6414090a881ff3e247f380ff045b0afc70c40ff9fce))) (q (ReplayFast.packedGroup 6 0xc403580011c6629847f086b514aa3facb9b8a35123a3f6c4688a2b0e1a377461784fd09f2449c4b594f494c33e246e4825d006201ac00093e714c624747ed88d114b634440848d311bdd296e6e48e1929ea6194836987694ab538c00044a78912097400084a714563f4446588cd005a421c4b295370cea114426791669347133c2498053000212ec92f891d1fa2234428198631c310dfe7c4800105ce4d846f7837f1a85148e39085230da6268c3c24a37899e13d42954a358f2623a2515c489094e4d6c0168fd092ff13f4a80471b8e3625fa505c6811415288e1be993a942b1b043ac45b18b8e16c2505c68b0eb127f671482b51c49207640e8d8a8f9b1f342a1853918a5185e016861693371b049e1899b0d3d27a663d806b16b51ab63c1815f04261ab24f0cc89193232a429b8cb893bf04d45a649c998ea01ac5aa49c59eb6393c2c68f62937f57cc3a949a387f610e41d394e293375a6c210497f9fa6370c2488fca92db32144fe481d9b660ad46d044498562383a0bac1753101111e2238449103925ae39394c304560034c4a962708720d848c34967880a0bda4a3cd331a9e0aec67a49238c8659d440b4919a7864f8468848d59baa38342c68e169173375419e8e028f9b315429b8c648f1b35047df8cf48a433c7470882b51ebd1306c988dda81ff1ad4bde96552abd0006000823d000213041708fe70002130407f8feb0f1a0b247c482df20da38cc15f8e19014e33ec67c88d51fc21a0c52f98950a411e36170803100d63f9c1648f891fd61e343e68bcd05be38cc45c82bf1fc2386413b93c91b925ef40828c670a2e3f6a3e6cfe705923e2445c87cc81ff3c947f380ff09820b2400044c18a32628c2608f651fce00044e487891fc2342c15c8e1891df0a1c17584388983130428c48d5808a33ec1138fe104ea23ba260c30d09821462355c6d92901130618889470061123e2478f811ee209e46db427b84f63be46db82711f0108b61028eb880033f9c48c8f89045a13047f08fe712323e243cb803100d63d1400082510d5603b48f78e328d5713047f08fe712323e243cb86a31e8a00041288dc900a664d2260cfe712323e2411689191f123f9c000825112461e1c3c687991fd63f6c36984c11fa2299414982911b92417424488d5005a1aac9ad88cd12ca1cf422849239f123d1449186071c65248e018806b04a20154841830492330c2400048e9a1265cda46cc45720c5231607d8eb889ab044c75c4201820e3ae2000c2011e8a23147f084d51f12097c7f38a650a320afc8368e191fa204149e48fdb099e000226acf891b92097c0298fe70f2e1352462c201118923560798e32918b3e247f388b9857e0af470c8cfb1e4922de0808eb88b531844ccc420184020c342d480308953014cc314201840238647a28fe7062222dc2548dc8916f095c1328f251fc217647f58ebf022603ec7ed89df1c6521f64bc801c90df37b470382611b152156307886e901f183c9a647ed95062a9a3f4c61126f11f5e5e6806b15f91f1e35d908a828b1a642248ecf02891eee0c08fae856f3d547d982b71e191d0608399368e371c6c7e684931b811c6e245848d1b891c5e38b8fdc868f0d1c785833d1c850d1e19d83471cbd1c6634a83971589096612c88548e2f3c7415b8f5e84b31c5c12c82651b411c5e78e8dc504ae3d02356c2e508d5164e13f827d0b2506360ce818d0bb519c600a800d0131191e83e8c6b20f517ee42396132c6a1f8c1b593c08bb31aec48c41efa5da07ba2c9cceb0871146e825838a85a7027416944f79aea358c2c68d08891f123c6e282731f61123e13b82751b7911de15e8fdc84f709ec6d082771e3909ee13582691b89098e74082bd1d71000e00180d0828b111c5bc40a98922295204fc489091a64fc7e7404f84264134c2e403582123ae2018c04f006202a43d6809f130a37241318fe1006a09944f54035809e00c405487ad013e098c7f089851b9200d426781451c32023401382d51e8a014c13d84f51fb6124c060968500ed09ee01a84cf009e00c4054809f130a37243d682631fc20b542958f4484c71b4c4444145930a372426785031a1634447e88fe104f63fe47a289630d9e550204fc031009e02a4792809f04a20b547a2825929c63f8204fcf25009e027c6e4848f1eca040c4bf409f9e4a02a401a809f1e8a05147ed848f1eca25fc029802b099e140c7e886b3091a545c22841459e4a02a401a84fd1c32123ca6940a9806a013c0188fe7028a3f84054851b1c3102a635184cf059e3d94105871b01523c94022847704a25824113906d1fda3f4422182d51e8a1b3c131447788ee0b547a284f72a3e3f6a27bc4cf09ee14ae92f8fd0828b3f9c018804f028a386402780310a370b3cb17448f809e0b3c01841459fce342c79280a9859e5f7a04fc03105aa013a018c04f006a133c7f58145006226146e480a91fc2027c7a282650446386404680270b265512169c0270bb1088e3648dc9099e13f42818fdb1fa261dc3c786a727663fe204fc0a91fc2013c0a28031130a00d4267827b1a2241b470c8fd130ee023404f40a9809e051401889851b921b047f58035099e342c14691991c3208ac836808d004e01247e88e73088602a47b2820b0e3a088c7a286d100a60a2c48b954504c23edcc9783531fda3eac35782d28517) (q (ReplayFast.packedGroup 6 0x319a046c28b13d6000e6e48e3300a2094414582391fc202347f58bc1145224747ed88d111c2124c28b800300ed0236719828b1b9202347ed8ab7046f124c3678051000208dc65289a3123a386447d88d11e4a00ac03b408d9c66023414542399b9238cc02882510516088c1468f2500560a947ed82391fd6145c5e0891d11a2238403980d502fe3afc15ac1d9040908e6719828b156e0a947ed8dc905160a34792802b00021ad40288251056a3864bb985031fa2123411c8076854b28a4145c28b1f12088c6e4803100d60a9416d8f4505da3fac1668fe104ee1e445e642cd85160b6c1668f4485b7088c018806b051637247c4825d17962f341528a691fb615040748bc6854b0a2c7c482231b9200c40358001054a0b6c7f08277179a1e447f582e111dd0b6e152828b059b433400042a59b9238cc028828b1f12088c018806b00023d1412e8bcd054a3f849f3879b0f2224747ed8feb11a2296c27e8d1126c23c9435f802b30ee01da152cdc91f123d1412e828b0002538c166428b85160a947ed8f891fc21e6c11189e885170a2c16d828105be37ba16dc0010d6a0a947ed828b04a23e246e4803100d63d1451a837f1fd50a96534828b9f12088c6e4803100d600041458fe1054a3f6c3cd849318e6315c08c84b50a0636e462e847b2ba10a961458fe11f123724719805104a2088c018806b00020b6c7f5879114be1b2463983050d7e13d4496892111b6267c4918f650e3a0284152876324e6033a16dc2db05c20004390852a85b70a2c7f08f891b9238cc128803100d600047a2948d23de298c3c88fdb1fd628dc9b0428b84a20a2c11e82cd9f1238cc7f580010d6a37240288223006201ac6bf8d7b1e8a2f0451a891d210e3f6c46888e1125a28ac18282cd0e4e45bc3aa864309fa13ac70c82f7013a2eec1ee83cb01a2033c92098d10ebe20d463c42cd80023d946a180a109fa19d2145c28b1e8a0a041708dee85171b4c00087210d6a38cc1458447059a084c34f905b22ce108480b90330d5a1e12166c6d300021c847c48d431bde416c107899a85173e2436980010d6a3724253870884470c341458dc9006200047c48223059a0b6c13482771e4a3f8468886d90f4e1ee470c8feb1fb60ba471982df1a850ba6360878700a2027428b80d111c6262c05f854b09121c3a16dc28b05b638cc7c4800105be0ba47b2843905620e8470c93c31bdd0b6e16682230f0e3e246e4803100d6000416d8feb060a24bc49688cf11b6148c7f08a5f302641b4792802b26b6164c52d452380a2000435a87b91fb6145c53080d10912123404e8fd11c32140c9ab42db80a21e1c018806b00021eac3d38fdb1fc2124c53088d112620c12166c28b0e1a094411187871f120a2c6e4803100d6000471982db1fc20b347f587d314be13d4182892f119e148c792802b05764d6c70c85938912249a291c4f50aea41f2166c2db0a45088e7c4828b1b920b347f082770b26088c1768feb0f222fb2416c1650bce4c42111c5931f1237241668fe104ee0a2c0008e33105a3fac52f86bf1232248c11184f50231248e83c800092333e2400088ef9eca37bc1588d111c3120b61708def00021b04688882c8b270a2c2c9870d85be0ba421c827d1bdd164e7c48dc9059a3f8413b828b006201ac71985931fd61b243c88a5f060a24bc49689c1133e1c347ed84930a2e3e84a9e470d80021afc27a90791f1237bc13e8d43021211022c9c2cd0a460a2a295cf890002350c4bf8dee8a470b842c98dee859b0a2c00086d90d6a431c00086b505161b6416685230e1a1c2c295828a8e1b3e247f58fdb0f26000435a86d91c66145c16d8be120621c32295c28705d210e2291c0010d6a0b6c41684fd1a22284a16dc281050e10e416e8dee859b000447790cc85170a2c187828b0f0e3d146e4803100d63e2412e82cd11d23faa166cf451b920a2c7c482cd1fc209743c3803100d600048f789191c650b3612e803100d600043d387b91fd628d47ed428b9e8a3724a08852305163f8416d8feb124638cc1668f650a5603c470c452b80620ad479280bf20da14aa491c26500a62f04514891d1fb623442498a6085b70b6c6e4826500a638cc0468fdb092664ac530408d821638640468dc904ca014c00084bb194a2474244987711c213d433ac0d108a3144c2bc428b8a4650446e48f4500a6000435a8451059a3d9416d8feb0e3a19d47ed80f11c32023401382b51e4a08ac83680491fa239cc26d828b1d7e245c217954504c23eda33ac001059a3d9435a803100d6042c70c82b51e4a62f41158339009239cc75f842f1f6e09840c0954527aa0e6a228c0010d6a148ca088f451b9238cc2288feb14523f6c33a825704c23c947db90a91a1664bc34590c922de41b449146758a2e014c0009545123a23444708a6101a21234050808d1fa23d948448e1888a3000435a85232822429c22890332ee5114636987210f0a46f482d42398002232c466908712ca08e433a8451099e5dca291d4111e8a3724018806b00023e2412e8a550a463facb9b8a35123e3f6c4d08a791fc225ac35086bf30ee54f253cc0010d6a25ae079882d8002449ca7a93ff105a25aa291cf45282229546e48f890002148c48cc2e71bde24646a1452380021ad4291837f1fb52986000986300ee38640158d111e4929566e48f8904ba) (ReplayFast.packedGroup 6 0x4f1c53f8ae095872b0c494432d87da0c341b595c106de0cbc196821f092a5214040823f09320bdc17786d327612b0e438865507d60e84968982d22860b844f782c9087222a49e3824b05520b7c20b969a93330c349eb492992522664190899912520c646ad4929803a24a45718999145206c48de8ac31dc22fca561cac317e92b8e5718aeb125206c400e90ef15712bae5148929933246f400e8aeb1252403c4d39115182a4db460c4aeb95d62b8c00e944f15b52bae5718aea90f721ec7db4aeb933246f400e944f003a28dc56f4999803a26645758b0327ee2fca581caeb1332007480789a721da0e841f98c912f062ae2575c999145300245c24999803a28a47208aeb201e49cc4d389992e492bae004892916f528a65148ae383fa0ebc9e94a2994522b8c00e4ae990b66342571d273289e2b82514c01d201e269c876800914522a4a56ac06b18d12b1e10a92468013646400447898f123e4a561c92918992aee18a8436953710ccbd44a5f861e53d24dcc64132ba26366f78c3d29e924a60a193fc924b043c2584009ab3625840d78a9b2232269c876862b233a00244944297a232269c8768bbf1372312a004c297001249ac14b959b0caa5bb214bd211052e566c492429794be2a6c88c89a721da002431581b7131a07444048641026645cc2e285c70b920a5c2058961266e5d2c9418abb24f61ea4be54a5f95360024035959b0caa22b40728311184a3e247199119134e43b4315806b036e26340e981d1016e0afc099912729ea3f9c39396270d821d64006856f282640bc1158fdb2ab2375c1288fe114c63d1238ec5e514bd002638e968d00111c7600497af0e392aee308918e8e3b1954acd88b11d7e566c32a88b10002002403580f5021e0434080809501163f6c893977704261c740bc42898fce2024525813480130a24acd817b12c218440d7861f15364cdc315865521de44644d390ed03a25bc40998009101246ec8f88e51116257cc22297d8953701acacd8ac485130a24acd88ee8513566c32a8289321a22cc515c10d00010a265159119134e43b488a959b0c561954035817b12c2069c0d788b32dda074c7c48c29051128ae035959b0c562b1c5618a9b0e760bfc3d28f8315761d5c2b48a2b1efd2b4e8368a5695a30e84567c62b106244644d3911510a626944a485e714b604cc51a87e7186e06dc65b836a95930e841b549f1920239fa4f0c4350445035e31580d692ff18dc4bf496dad4a27c20c9c5ef03251c66128871882e3131c0b8412d8c2a04b20bcc44702f116c618785b088eb14dc23a492792da2782054c2770151129618884a488f31d7c23c4467900a119a34ed1af1de50b2e5b482ca869f140c49342978d3a0a5a0efc1df069d06ae0ef8aea8037006c0d54ab7803242da03ec53b00f92ad62c28f4c8acb102c2b24ab384ca4b2a557c3ab1d4504b62c2812c954f0fcc9cc46998d3256da543cd871b112a161288b868a3f099428f46f184be1bc253fc7e7101229fa422c845275d2a0ea20962709592a06454843c94ff292c00e446788ce394220ec3e3083929f65c8927319052636af0898c94f70c24a4545fd87c617f253cc24b24c1140628090b893b301ac589444b827a16b40e6844b31f10b6e0bd881905b51b7636e87d2883b10742fec95513b2419c89685ff0bfa3512534cb13223e2bc252aca55157129860fe929094bf04cc52dd86d2d8d2956589911920721e7a51bd10b26d928d631490f4945715242a08abb23562afa4c6ca290011231e463898d02bd28a60db920693e310344f849818c662602509c67d1db928161958ece8b631ddc1fd8dad113a1ddc9f783fb27ba11ac30785b093e70fec68987771b5927c6412823d289a4b9a4f5c721308111762f6845c934718fcb73499bb032446223ac44d0c5a11d24c6c7832ce5261e0d8898692ff20c40db88e492ef15cccaa496ba2be5a843ea428d8c660a324acc3992cc91fb62c3806b027a1fb223ac4752069064e0c9989c924701ac59d492180d62cb248cc1bd161923ee4828b4e91df25dc5af48c7881a11aa3b1c1b102ca1ab204cc05901311c7683582e305ca14ba11cc23912ad1c3602c82f6851b1fcc14690e28deb647457846ad8bc6493409e9974831b016c0c6467583622e022d5cb612a0a2c4a2c9c683292514ae6c98ea104e239f2291c57f131914760b281b12e690ef61de934e89d727ccb4e44a780d62a2223dc06b15e1118639d83012ed6222c2ff9662884330c48178c3e86ff0f8c50285ff15a90ba60358b5e85b7102c99e42d581ca045a166c1651d090a964159826851b4a844f8428b8b560efa141c8c708c108e688a969c846f241428e40ff82ca0f8c20e895911e26444ad7408d8a6214bc2e2860d0cd900c659680711511000e0358afe80030a2c53d828b04463724018806b1c660a947ed80011fc2124c0018feb0a2e1e3c11c400385aa0b3c7a28f6504ca08da000c2a51fb638cc0468feb0a2e000435a828b0006088c018806b01fe319c63285472eee316c37a803100d6088c0018bc705163724000825704c23c947db906d325e58f47e88fed22e239cc2c68c62811b0a2c00180010da6429c390905b22ce5e3c87b87848007000c53d828a80070a2c1118dc9006201ac71980031e8a0a0c7f0808d1fd60a947ed878f0926145c11ccc572062)))) (q (q (ReplayFast.packedGroup 6 0x20c4544894f23920074578816528fe60444d4980b15fe2d6c3f388f10e7225bc8d64a938bb2520436a8892951b18fc3fc464581d2191253fd0570c1a55ea53ac2032ba920f641e96fe94b30b8452c4a71a67617acccf4a6d8bde26eca5895eb0ff1296e9c4952694b3412c3044a5581962d7a521cb0901ae3042520ce431e3216347914a3f9152504251ac36f02560da2514d5e525d5289e1cb8b06940b2c4c578954b16c127ce42090a307ad266e75a879b1d6d25f65bf8bbf152d25ce065802092df00c48b88b3a929f179c5aa493781ae0082464c8a5040610f2295cd831a6d10fe29588c91b2209dc743425384a6253c79c893687e30fc421f4253929e369c1298db0929f36ec79c8f06928700f4428492997d62dc45db8aff28e62a92479cbeb01ae2bfa464c52b04d609a46cb476b8c5619743b58ada910f44645494823a93a426ca4d43af976e30543768c008487595c07a909c83530ebc0a995c50bde0c9ca0d8d0d03520d9c24d82432ac9117638888230d02208c865845c828b5cac42081451a7a12523f7c5e702ca2324a3f476b8a8e2b323a8c5e702ca462ca3f471d86b21fbc2d1415f900655720a2c15f01d2051232bc35932350a5e065829701ae12c61d083eb064e0e148a1972b09470c9cbdf82a70552092c66291fa8843452c4544297819607ce1d083eb064e0e148a18655229622a49dc40cb852e128c25880cb0642108414b81f289631dac0658421052e12c4190927312dd12c614b80cb08420c646ad892919b9032e14b80091756108414b80d70afe49cc66e83f7019617bc530812709626102065c297084233640658cb10a8e2b7cb3392d28843313414bc421052e032c0049465172910865148297852e1d4432b80cb075249c406b8421064260d40fe8ca10e3a476a210c0d70bde49c42bf84210c07049c41283f70962224a210ccdb270a32ca14bc75124e2195c14b832108410a5e3a886570362032c14b93851806180c5664751910e195c065832103621d446194887910e032c47944b19f8e20943288173306a12c2479c3a901ae30cc6248547303607f4b8d89a6910f195c0d88bf30c062ae232bc6570ed7298406b475191e65c3232bc75107421dac32b888712864e1456d49438196195c5668887906206c431585e7186e446452d9811134a269c09987e7129244544cd8ac88ed70c64aaa47518742195c9388acf15c11a1e21982228caf195cb4494c68caf032c61946018baa224a258c783309510867a98c1a83e749cc66e4185b05a496450292e682db17b4817845722e215a4405835d23e60e1425884b30db23612065c16d0196195444e8ebf0446043408789f2819705b406b857f019617bc0f98a41030907ce06b85ef0afe07cc5378185b0fa06120f9c0d70bde15fc16181858ca205cc7e388251869032e0b68601189a312455c9119135223c40048a770c062fcc5c2924107ba05942f380d70b0e0e840658421186204cc2f6845722e215a40c2835d00ce4b82065d119135225cc2f38009170a05949889241147e290c438806b07ce5fa44a78c391286033406581f314da0e74ade46018c020a5c32b8adf177e306232bc0d705861d4431598190cad0a5e0048a7715b60a5c60a460182da002453b868701ae18fc1fb83a1305a221c56f8a7119b2179c0b29119262226944d480c9129225f44b9830d2fd232fc3008c9f205e115c91792c10ad205348da93248c0307cc5f792592cae1dac18d82a30c01221e1d080d7058620c43a88887106218ac3a885e53042296c4d289a702662524876911506d650944cdccb710a51d4664e899b15951a1e0048bab0d0e2e9a0b6c0d7146a17bc0b68cdd14ea313cc3e8ca10bca60445cd8a5a82db035c3a88a35339e289c520856f063207f41d4817302da368c06d811a944f035c3a88a35339e134431f800924e62eac513987d0ade0c640fe8b930bca0ea40b991db02da368c0a5811b092e037439a8b990a7a3cca51aca3519ba313c5708bbf15a2306a51ac7510012035c2c38929189a2ae45c283192232269c8769115146a5c642104a35801260e461c856f14ee18ac29e81d32fda289615f8f7e925300249398bab15262efc5688b7a910f1f9c2f28a348ea3035c3a88cdd19b6313c1618a5919411d4632a88a90ea207f41868f568ea31d449398c4d14aa31223a8c00917562e9c5c2868793362a4a301c751223116b632a88a8894700245d5444b8c865d520a1c3eb2afd035e00e80d727ee24a471c801d01ae403c4d397250896128c00e40d78896007400480d726f6632c884888681af035c1d48ba11251035e0048687237a2eb400e844b02b6221c2ef80090c56196c4d389a921da1be44788a93174e16b40048a250286177c31592432446180c06b8fbb01d22e62443c00916f51a1e225815b003a002440898cb14962a349d08a9481af110c0e68e21006663ec06b444b94fe24a49ed89ef003a112c80789a721da1a1cbc18ae08d0f0fb400e844b201e269c37c90ed03624dec2ef862b064e0e84a0d968d2d22050483686872f062b7a343d1150c5659e487797ed159a1cd4443444b93de00742ef80090c562a4c32d8a4b134e1f9c37c90ed15264dec5d5801d064e0e84b468369246259e4360844b17290516343814494ff24a456189ef07d60e849689143059210e432a914b1152) (q (ReplayFast.packedGroup 6 0x1640f9c849052d06ae6938315074e0facadc9259277e553452783330e061bf407a81aa80b305b419080591092032c0f983a92b362ae20f9c16d061e17844248059019605b41908a0481130b7c2884059b1fa0fac4248059074e02240f981a3ab720e22044c3eb00b205b49ef8059074e05b418a808903450e2696d86030c1e135a1c2c3d129320cc44a7408981124e0a131c57f0c7e0314b6741f39a4e01620d1c3eb00b20e9c55d816c81131edc9de405987d605b4190865500b20ea40448aff03e6068c2198f252a1e088a0d1caff034621dca8785ed006236520d1caff03e6068c74641f384322c1a0d1c3910862068c0d4c26313e1068e3db862915fe2a2421f80670fde2bc2044c65513e20bec04484330c12088a044c9f10c52022443b8227299e177402294b32d8e18fc4d391152cf232ccbf68143857e376a044c9f105f610f44f88e81057a3ae41c487b72d7501661f5816d063210e4044805902da0c6457f8a89144e050c11394c3008a35420a1c08900b205b457f8a89144e0c640a18183ac9e3dc20a1c3f702da0c6402c808915fe2a2451387430bce5b1c4d488f107d618a442487b70e4e0e143ac86bd1e26050c780827704e23c520a1c1830fde4ac4572408982da0c641f581fd0346050c0f98e5b02e602242f7938d026260b43de87a9035203b417a405982da0c6402c92db10ee543c11394c32332177402296c72dd2269cb3c848f17b901661fb81fd02da0c641f5982d064218a44248439070a01642568ef1016e537cb01935522fa04040538023008e139429185dd0bda1444b6386d9134e55ac87696791aaa074c0d88b748a47167c2d186110d6e571a272c48f07121cfc5ee40598c52212439a87b7071209ec542810100b25104154875909ca17742f696c729de269cb1091152cf25fb460244e58d7e1af4b8e860f1286168a1c4c62917e25fb44fa99a115490e16c1688490ade18fc1c28cdf095a125c0628cc52096664c1c490bf2c2a1444198824923690e26c16904b332618fc2bf984302ae21440958be707de06b21c2d82d10921ea458583850b921444cc98a78870b1d143a5982d07121a341999993070a09240bb91b50c7e5104ab6801b05be412c8869412871318fcc1694a324c2209c1c443f782da0fac19088490caa10ea0f9c173305a33141538da28353191408d416dab3606a41d088490caa05b418981f309ca0fdc412883d305a5f5c2918757147e0884767896c8a4718fc2918a3f06ca115c38e92588a471944291971d0c3e27ac3a941f387d6452c45494e082db21240d481f3019605b42f687a482db21240d483a109ca05b418688490eae0fdc0d481f301960e8432a9623147e41b43d28a2b0c1e2a4c25b91f306b6195a25bc925096d1c761ad871c947f3bc425680a7055a61743bd968282db21240d483a109ca0fdc0b681a9109207cc06587a4945741b41b247a595fe2d6c17f87a489cb195445483db87e6466a0d4c1a909ca0e9c57f89f106930bfc5ad41a987b60c4c0d4884914560d2451f85c91fb128fe1fb8127308210dc9798825147e18fc3ab938325b620941fb8fd9154e49640bb868520de5fdc2d14a3f8c060e242db938294570f6c0d488490caa1176adc845c929f16d4529445d947e281a1edc4e5035219544a784e503520f6c2f6862915fe2a245138af100621fba1edc3eb305a13940d4884910ee0f6c52c8a2b25e65a9422e8435059e64da22ed6a510920facc1683db10ee12b477880b722fa0b8422e878304ce2be457e943315ed28ae4248a2a94b321240d483eb305a0f6c43b8a4f153e0c34b52863f07d660b42bf84ad1dfe3bc40628a58953f21241f58a2b8caa22a48cd49bf8e4226fa3b5d1190ed513962728849019606a432a8a9f1455294ea598a52953f0e9c42495b9147f0fac1d3982d06260f6c21c88a9024e4e0c96d860309af47642da85a309ae2142515c84901961394503c3eb2c391eee35d90648c074b6cabc44e58caa180c272842f08660004304d50f140d139630181a91092032c1f586291456049c97996a5086a13942ee85112d8e0b844d3949907ae43b40d781d303a202dc09994411be657cc11444e581965a943ae92f3086a0facc168655149e21dc1ed8ef1095a029c17080b7020204243c186090bae05f40bb904b236a010c023845d0966099c4938a9f09ca1eec6e143db8eae18fc1ed4a2b8c06212406583eb0caa22a4515843887b7293c0ed8c2f29465c74a4e949b0d3e41340e2872707b5180e0d4884901960fac31486550c0627c475f88a9024e28fc2ee85ed2d8e1c444d38eb721da41540d881d3057e0aec8728eb8947f21dc74082bb057a376c75c875703b61414a5188228c072124065830d277506a62f783a90afe212432a81a903fa60d4c1192910c0622a422082fb0f4b18a457f8b2d16b61cec3d243498caa28fa0d4c17303523f640d488490caa22a406583a907d64d620d4c3a902e6212406583eb332606a42f7865515c622a40fe9835271a050c08181a306922c0ca518ede96073a3476e82c11bbd2bae1d78fe086931c4475781a31db23a341a483ae95c706a42f7857f0c052b460a896a6959f0e5c77d4ac380422c1255cca890b562bc48ca8b12952f217c1b44a9581de595a4b7c641107621a421688228713526ca4e81770711253e58386291626) (ReplayFast.packedGroup 6 0x446457043f98362190431583f8882f19043158b8912fa221c0db88092e9e269a0e8c31b0c8218ac20b8b85036e20cc44389a5134e252487683c103a6074415180b7026651048349172882f190431581b124e6531c4d390ed07f34a7c0e98133016e45cc42f906909590f6e1fc831483fb068c8de8b61062a022c1ed81fd07e663d455743f987e6586a1edc385034646f4045937b072d0e160fb831501160fd4a3b98f507f10c56acd808b062a068c9bd939f070a46f41cbcb1315122d6c2d58af110664f14bf1862714022cecb0c88792ff62d121c2c1a32a160c561ed83f303464dec9cf80d70c82022c9e98435062a0e5c4048389146a0dd41c2829709590e5e320995906ea41ac14b84ad0212040406198d7055a1c44396848f0bf22fb214bc6410afe216c862829686eb19042bf94411de222bc061885f10b613cc3fb9892862b19043b589a721da0c54cac83752c060e142df8ef0870b41ac05390c50392617466f95ce86eb12b4a20885f1042589a18ac6410afe0e2497b823b02660c5405b84ad15d2510218ac62b14ee073a14bd56d31a1090e0458a548347022c06582968117016432a83eb011646f4412934127b6452cb52884103460ea41d3843308622fbc18a81a90486076ca51801d1486056c1ba4315aa1e089ca619199008a128a121c431086606a43ab8c2f19c218fc21f8943137d068e04591bd22964f6c32a81a30486022c8de80590875090e693845c8347022c8de805908760c3402c808b237a452c9ed8ae317de5a941f581a320da543c8cc838505c236aa0d1d1bd096e3062045c3972d1a0e5c1d381a3011606ac00e80d701160e5c1d381a307d60c4c21b972b26f64964198833320be2d6c5b08243054e0c5484e86bb045e004c04787bb2cb60324074933316890c5608780f5088e520a121c23d074e0fac189843710764deca4c82432cae0bc443680e90e42489a0d5d5b91ca5022e1cb83a7062617440d183eb10760c540d580d714224964bbc8331011612520d5c3a706260fac21b81fd08725cac0d592592b725de41538331143e520a18ac397074e068c1f58313086e07f421c83152ef10e5e1f581a32e560e5c27183a113de44ac8a192d128364cdc51582e105be4f1c20b912289c70e5c1f581a326f66574a67950f044e08a4a6191992eb20114233902901ae526418684e3086604541738e3b16b5138e1cb81a3061a5d64113822908ce4664a878655091e23ca1cbc1a3072e0e84193836706d204cc3f38809138e00721cbc4e3072e068c9bd83eb0caa636c21784e489c70e5c0d1937b09c600741d4815b01ae10c421986550352217c4798b0706eb347ca3d837506ee0dcc10c85231a1e3f7c71a44e3872e10c41d481a326f663f41f584e30355148e10c8e7d1d0e097c73d44e3886620ec26b81a910be0ebc393859c875f1c441d78eb6835310cc0d444d788660e4432a985912510e5e4cc8ba1072e035c00e815b160e35543f389c7027e2a221cbc1a31742135c9e9830d1daa19041f5972b10764dec0d582a705520e5c2ce886d12de1c442e496150a220fbc19883cd04924f948d384952be6010ca7883af16b62a245678afe89af068c5d093d3061a3b54320857f07d65cac41d937b31fa06ac15382a9072e02f42ce871109ae25bc1d785c32c2a53c41e690b50e51135e388862b068652746aa98c1066217740ab865b0086269ca7890ed253e41521cbc64110be2014256810901de111c34f83ef0b9252448254315907604044a184ad10be35520d5c64107a25104778833110be42c4c4941a3862a5a340d58315074e016451e83eb034610ea0d5c31506260e9c1f5843900b20c542d6843b0356281c18ac30d00b2195418a83a117de0e5ca878227298646640228687094737cc08a82df1d1e2a1c15f8eb8872f016418a83a1147a2fbc1c884d731fa0fac1cb84a32e5637bc6bf94f5198a0424080825306e60924170824b05525a448ec87d10fa61ad43ac870f23c646a2251cd9b1d1a019c10c8b0916fa2ac431587ee872f10ccc2c8c18862b0fac21c84d700b20fac18a941b072e0e2421d439787d60c9c9689143305a0d9c1b481330fce271c251801c862b01645f783152a1e4664247431580b2135c51e8bef18320c541cb8ade89af016432a84d707422fbc45484e32a1e0002271c65511520e8402c84e309cb53d4080800089c73a9c74682ff0432305a26bc3eb0caa22a421c44b797de086477c8f0d072e0bfc56e443b81ae2d7a14bc05916bd05062f78ad080b3566c0a093f100b2007406b829700b205048a580d7003a05b45ad873b2216213a0a0c05901ae390455c8e4100b200742ef884901ae18a432a83eb09ca135c1d08327225610ec8f9900f134e1be4b46814120da138c3f3923115922bc44798a890d7604cc25b80310ea1138e1f583a125a2450c02c801d0bbe18a480789a70df25a3416f83270282445418c884901ae271c2c7813309c61a1467c95650232504c2ba97c513f1135e00e80d702da135c41580d7003a05b44f344e580b2007442480d70caa22a48f088490caa22a4408816d1fd9135e545972d138d12c63d483f78c8a0bd214bcb5b146e2c4a0b6c7f3160d016602c83a102da0a5c18c85e0871328ac5699614852f01640b6829709620c646ad8a6115710c567b881831e1a1edc1358fb0852f))) (q (ReplayFast.packedGroup 6 0x105e523806b14310fe6109820f28810cee1868213041e510477886890d2e0cec3ac850314721a6ca5183f8867710ec51c841708560cea20bc213041e3bc46f7820f042a109c20b433b8426083c10a8f251f563d946f7833b055e108c43d443ba6f6084c8de8211061a523c07482ee882f217c1a143f995825e04546958c87e3183ca3e43db97f60ece0358b06875f0ebc8128a6a875f016450e806b14910ea6c51839f9de210d4c9b4397874a28ea1c9c82b16d90e2e755833f1d790e1633e8eb91d2a1fc474d4377898a4214283431587fe450a14ac5fd24710926124913e83a30ffc1f791a6832b080c1f8414b913e516a059d14305c24b4202fc2fb0166050202dd9cd02e620d40a5840d106a6104412865100be11fc0b995dd242a17bcce68013001619042bf8a4d18e2212c76787f922e21a6402d849d2b2a0744293819483a3002c412865100be11fc41a99cd002605ccaee884b242a610476786992b2a15fc2f78a4d0c821fe424e805b18e2541c0cac1952f2604620cac195022d017e3ce8013235e15fc2f78a4d104a19440b98ab5090e612c02f81d123ee103c67e81ed0b4e065483785a083a315fc2f78a4d0026121c02f88250ca2441c00a817330962ad40e899cd0c8220d4638884b081a5a0c3fc838d032a0a540e495cf0e5613c42748116852f248462c4295906a190476a97d92e3a21b20e8c8350bde4184463418993b230920a5c69b0d125f62098c003179d03de516806b141d004e0058189002603dc09886910d1e092c1ff814b0da648bca42971f0045052e23e83ff049615fc2f781732586185430988270dc60b3c1eb40f7831205cc8d780f7075207440a583f332e507461d4817323b610a41f740f783a203dc009847d0d1a1a3c34586912fa606244138681052e0a543da92be852f209c3d692be852b58ec3e541d18d1a0624009847d01ee1a3c34586912fa6209c3d992be81ef15fc2f7817300264b0ca99857f0bde05cc6bf92c2802706241848189061a1904348868f031217bc005801325fa544407b831118e222c207bd1af0bde062400982950016190497e8a6d104e05cc2bf81d130f6092c07b85db0dc634e41678ce681ef002c32085ef0026167c0b9882703124bf48d7829503a24e4c125857f2a22168442e987b14da1a4434785cf0db6121449990a331a2000408680f723b60be41b8987915d5074643599af03a2215214ac107020648aa009d1af0c8205cc0c488270d1a17bc2bf801331060a5c18a886b0c2620ec36f8294862b0a5c32080133106052c8d781730d221a3c0c488270d1a002c18a824b290a0a5441d83ff261e12548e59768852b05ccb19838b052a000218acddd052f0c440c4401383120c44347868d0d0205cc009885b1bba5f64a8888b0802706248d7864114da1a0400582970c9a07fc4ee875b226a042c42c80131f450a5e347868d0d0205cc320829710b25f644584297a64e21b2121cb91163e16bc63a41fd8186131c67241d18222044c91441ad9ffe3e7c803879b20050626413868d0d16002c0b985ef235e15fc34e818904960e341c581ad2586176c24281d107863c9a0e8c6910d1e17bc320857f28823bc41a787f90b3e21740a591a2835b209c0b9824b07160e34ab68cdf115e0f0c86241898d1a1a3c348869d0752062466f86510c9a1a04005956d115e35fc86288b102620ffca4281de83131a740d684ad035a0ea42bf85ef02e64b0c41385db090a062434e864103a220ec42c8c3d1de107460d6800b0afe17bc0b988270bb6121434e86910d1e1a2c320900b004604c41568ef0835b002c1d4857f0bde05cc96188270bb612140c486910d1e190442e81ad069e402c8f4859e835b0ea42bf85ef02e64b0c41385db090a062442f869d29e9062634e86810c8216843fc814b032a4b340c4839f0e9a140ca2094f5052e454c45841898d221a3c8da84ac82a305447c78f970f163e620a8c1510f2a1e3c7ce41518f123e420a0cd6d0f261e6480240b38f221e6c80040138bde15fc0b981890166209c348868f2586176c31092fd090a02c48f4400b82a2119c32091590afe05cc2f78141075606b4a1c85a107524d4ca589491221a13440098011235e002c42f81ff03a212b41d987c903fa000c5798bcb178a2f0c05f85431c1d07f6121806b17f601ac10c8da11e3607f42498c5084872c1c10c8da11e3607f42498b2283fb379478f84dd1e35074642c884b1161002e268815108ce168432091590afe05cc2f78141075606b4a1c83a929625244886800f235e002c837987903a22c1a005d1af02a219040b98141075220ec435846722b215fc2f783ab035a50e4a589491221a4d4c268801129ea5dcc0e88b0730f20dc41b9800b079a03ec17c41d180d658fc70c80bf178906b6320817302820ea4328864d0c8217bca5894911afe33b4aab956c801719048ac84d1001a002c2f7859f088a4c0c76a883b02e615fcae781d10d3e06b426483772751074634581890999068e1c98afe81af5ef45a3405980b2090cacd808b03460e841d483a7237a035c9bd839716c1035e48080d70c8265640e8800903fa228c26b81a9075e27c4740885f052e45c4394944883fb26e406b41d1885e10cc4c641a3862a50440d183db062a07f406b8d2706260e148de808b085a08f492c851103a2105c1fc90ed134e) (q (ReplayFast.packedGroup 6 0xa2a42cc82913d1213e1f59142905302bc6674827885237ba407c35b06b2212a3f9c2ab05e11c4e1ff96008ba718bc3f983e31056443a2d1c5a3105115c609a8b4e886b35046a782af1a6502f605e80a71de110ae23b84fd29e10e2631e886c86cb56044e282b30ae23f3a13dc3650c0509566bf90b4811708a413d8ef9011602dc256838913e23dc4137825529e2338c7984389816e53d2045c229016e53d4114827b016e251c25694412ad2229442f886110b663448de8229011627c457d9237004109ee05b8229128e51042569569057610ac45188a510c2216c1c498d1079a0f0c13d91bd0316022c1c3842f892a2bea13dc22928820f0c1e684ad10b6217c45182ff04f6062c60a8e411d0210cc4a18d54885702dc11494f487130aec05b8229095a228c452885f08560e1c1c4834284f7368413d825d19c63b92215c22906d20e262198e80870f305417f8059176508a62178229287e1b14a67880920be559467c83390712228c452885f070e354421a85d3057e39b42158dc68ba7354483684131ed6395c7be8db70302174c4b1896908ca2514798839b0d56123a2e9cf83305e174c2c58f8109121c4c7bf4435885e08a41c4885f0d8a33e41c38d51114a5594a1f8df71baa362c215c18104e63904407438784520e2442f86c519f2533c404905f085e10d42158387324d0e2618683888863589c6054389871208a4362822b001a33e42189627224d10c61c482290d8a08ac0068cf92aca37ccc2e886b0c7a088a1c4c42f27ad08a6218906d07121b0411580491ca2003421782292462344400e884b08970c9cb134431886246f4057443187121b04ab2906d04560124728801d13c225e21c4c20f10ce4a0c1c48cf90d021a0c3428431086a10ac413883b08964f241eb482798fe139a218c867114a10c43b0c05917d510c61c48cf90d061a04342843118fe139c67d842f0202123a218c867041e20ec814844b2792139c216949887134a0c433822920da0c34218842d071220ec8f88d0310510e26186906d071201243b04389861a41b41c487619ca220a21c4c30d1be608ac34182ad10ce10c42168229085e3904a748641071110c61868df3085e41b421b8431009208ac3419895015a209a218ce5110f908a611397590452119ca618f0920da007418687f087b320ec1ec9468885f41b46ec9487085e530c7848430885f376483694871ca210bc00e835307da47648c3843312f110be6ec906d290e39443b0800d008a10c4b13801d109610bc4bc484b9b1a560446a82b11c9e16347ad44319ca2219c21888288ec3376483694871ca208ac3b086830d8210c421984e718fe20a63f8801c904f0064720811502b2485433844c7a0da530c78484c69043086457f480f80b22a8a403c2612a891fc6ac088d5057e39b47e7858d1fc901e67ea8f1b057a3dfa03acef1095a029c7208b6521a2031c0128047100a03bc08480790fe2088c78d8e251b42390c78c843300e91fc640284ad1de2029c0638047004a2d9405b87f11e063ca46d28e271e5a0144246880700ee2344498880f1e2206045568aab15322aa42a394bb0e0e3052407c413074e2ec45d985470609201e781825d04e60bfc7758f11182a0b8421987d080f320144038078843b558410e40798446371c7368e311faa3e0c7e7843304d2014424686b3030608744888078900f0af47158e571efa36dc7bf89f100eb01d40c08182900b3ae474082bd1d351fe658794ee8fef1cb427447f19bd245f472347ef905620cc62247cb91fa49321d7c0af2b362e8a0e8c3af03a1098e1d7826288970ebc22547b5875e3b22196c3af065916c61d785b0809f0ebc027451b875e146a0f7c3af03dd1b361d786cc8f4b0ebc425479d875e20a20aac3af02a9077e1d781de80370ebc00d41e1875e078222cc3af08b11e661d78a5c8f170ebc8f14565875e15923c4c3af20591dae1d7923e8ea30ebc8da4733875e5962395c3af24c1053e1d7814e8e530ebc964471d875e44f2235c3af08d51c3e1d79482841b0ebc1064401875e100206ec3af01b91c161d796d48dff0ebc3994499875e126237cc3af2d351b7e1d792ec8db70ebc953469f875e49ba34dc3af0dfd02161d780848d330ebcb6c4697875e5f8234ac3af2fb11a3e1d788068d130ebcb304687875e46a233ec3af2c49023e1d7808e8cb70ebcad14657875e412a309c3af267d18261d795068bf30ebc85145dd875e4ada2edc3af209117461d787048b9f0ebc94345bf875e472a2d7c3af23f116b61d791c28b4f0ebc8bf424f875e093a2c7c3af2099149e1d789ca8a470ebc80a44e9875e1a7a011c3af004502be18680ae86932b2c3768aa4815f02bcb5b83a715fe02bc101834928ae28cc2b992a914fe2294302875716b60bfc7c88b3b0a762d121a4c2030692229c69a4349815e12dc10196b7074e1c447508349015f5adc05783a1126d139624a8b5489c7016457d44d78d125c12268c3af13e513364938d568993040c62044c7901e561223bcf1d08ee3e0225bcb5b0dda2cb2251c2e3023912762eb85c92575125619c8020890f5ddc62a8c650a7e31ca242c6bd301911fe34a8bce868b392c1a2844488bb049c45444478d6600e4137848b12263fc2211c63f294616921a2c34b068a108a222ce4d1ba110eea5c89da884738047b4433b8676) (ReplayFast.packedGroup 6 0x3e8a332c6d90db917a632b8ecc8abf0f3c0c3455b87fe5a42265cd331ade0af46a74483876a11fc7318d550fda2c02185c3991511064e415897507e26092046d571122201ac57888370cca1de4074855b0abe02342aa8531090614bc30684cb0e52228445385e91222064c03581ff11aa2bfc5b08a89169e0a2c1858b12906f03a43bc855f0e52228445388ee8327084c0c990ad0b5e23bc0358b3b00d62d845788a89160e0f8c1ca88369223157c3bc80e90e52229c58f87790abe03a4297861d258a19943bc80e90aaa157c39488a1114e24422f4c55f0ef203a439488a7114202342aa855b0cca0c440fc81ff023217a446a8b1f12232e44477877198be1dc464148d580d623bc59d8b6115e22a241f18399106d17a69e481ff03f20c442f4806b11de2cec57f8b6115e22a241f1883707225de241bc1652cc917a69e48837163e2f3c5c888ef18b22b142f4968132a62fea41bc3912ef22f3a3fbc3272d211fae19383b488ff11fc8e3476f9b8e36dc15e8da08edb04bc1b547298a6214bc2e293ec8e33002457946fd805a231a37cc0530dc25cda36fcb1f001231d232dc6d30fed194e147950e8c2714dc7fb45db80d60e54544455785ce046a23fc3390e3211fa270cf0109c209c477b44f189f246821c7c825071d138613b8f00898f16b4b5141e7890e01ac0f341a380d6068a236c23d06120bca1f8c95512ae419c8969115223634fa16cd2db2dd107f63bc95cc82eb30840358b1082a31b7ca1b802282830ab40e181ee822300046b28f8881cf15b431d81fc81af005c0a08d7710f6044406b855701ce130c8bb820f00023f6c01f846d02f23f8416c879b1f11035e06b806b2b3605046bb8017041e0394000803f02f6102c00085db0a4e043c04184871fb50446acd81411aee005c43d80d700d6002463c8feb0eba1d7c2708c6481af005c0a08d770222005c43d81411aee035c3ae84e102a20fc40ba8fda87e3083c2b240d7802e05041f8887b01ae1cec7f58fe7080b1b0485241118002043cc8640d781ae18444b040d7828235dc1f880172b36244c5b1887b02221d743af80d6822313c40a08d7707e2005cacd8913164221ec18084052dbe04442638017028235dc30944c7898e08aa088c6810d06487435d86c70f0a2cbc2858f9f0222372a278c1411aee0fc400b959b12262c8443d8301080a3fac27886810d061b1c942878489e333e4263c3091f11101636090a51fd50fc60a08d770282190c20284c707e251c40228309224d101600b887b09e20c040a08f8902820fc42028017130a0002202c643041e21ac4338d5f0a3210149da80c3018a1b7a309c03f000113c6278959b18e913c6acd8009163d0fc61f8861f12c110c63cd8fe0880b186c321885d1012143ccb1907a87e3050432180e507e2194c435886906b610146bd98d0880b070c202946887e351c400691f708610b561d3844083fb142c28486c1098a1d4a0a0d59b0282011401f81fd03f215b416a41fd802e22c20f3c175168214fc59441758a921504592415196b21d7c5a04141802e22ac321814121e222c20a0c017028222c432181f90ada19b42e4913302a21b0442d822b02ea3b5c46a41758b921874cc3415183f215b4321866d0b92083c285850707e20e2430e955b287e0d6c0f392fb01be1d420a0c01720f6671c458405f82a2017c3cb8140810f1a2c2628612802f03942b780170e9a196c04381192dd2215496d906d23e22482043c0170cb6083c2b7874d01ca12bc39481750d8e021c41b85cf0dfa58ec3f54087802e05d496d856f0e9a039432d84af0e5213c410781fd0dbe190c46a91f1010e41ea0bac56f002e1d34072865b095e1ca410781fd0dbe05d408086430a0e0fc4262886d0cb6083caad83610df21bf448887ea8e53190c836822b07e256fa32dc6430e9a15bc18b906d0a160fc4b04886c802f0c4400b41758ade0394257820f0102079c83694d90b51005e0ba80170ade0394257820f05c2196c36f82eb03de149c308861d047e41b4a6c85068cb7030c0e097ce82eb15bc10780e5095e05d400c81c10e5105d600b876d02ea0394156840b05dd05d62b780e5095e083c0e18405261e07ba00bc56f01ca12bc1078175010207dc00b865b023209fc4b3465b81ca083c2b784af02ea02040fb801701861b7c0d340818ade046c0618080802f15bc10780e5095e05d400b865b018602040fc871d218a629a38ec8ad0fa1196e2b780e5002e046408d955903f222b43e944af808a00fc08c4175a9b208ac35d87ce810305d4acb40178ade039449280170eee1f3c9458cfa802f031406180e50ade083c32986c10a0a536427980810f521dbc257871d0b4e160c46a8621002e0794acb4081841e1b043a285ad29b21b7c072856f125224dc04088810cb61f4a040c0e50ade083c46a8017010201949b39596926f03942b7820f0ca609fc140811d0fa6079444088d50c42091c2c1872a92534c340f7492581ca15bc08c803f2ab21ddc92787cf04fe5362490c09520f5244e035800918ed244637e964c920315bc96d850691e33dec70582b11eb12356329946b041e008c3a8804d0a11231e353848b0d925e92443c6a709222aca43dc9e900b220a243cc9e51a8e352409989ed14510c7e896831e8c5f1914179428b8c5e20cc1f081bd22ba0b34481894b222a))))) (q (q (q (ReplayFast.packedGroup 6 0x510445784d70ce6200c38984b10e551c4e186839f115e510421a837510be0fec45384d70ce6390444e85b709d60164389873715b22d6466b8ba52cf2240ca2e473799a620ac5aa891517451c4e1ee82f5074203bc9e946738d7a528c9ca90b50b79135e26b839f06ea217c35e87592c1e0c34a2080a52c06213c0e444eb80b232aa26bc3fb114e0e7c1ba85b710be0c34a2084b10e56200c1c2842d320112c619d8a6f143207cc53343fb873e0dd435e885f061a10d4a2088af09ae1d5c61783c707f6405c382960a87f70c34a20839f06ea217c3ab84fd034222bc21a86bd078e0294281931d0e461b742db94f30ce621ecb07960b07f6224c2e3859f30e60d741e844718f1e3e121e3c6dd210a07743aa885b21690abea209717055d0e061b78d5507b50dd622e837507420dba1bac45d0c260c341cf8471084e0da41ba87b70702016414d826717d50dd622e8471084e0da41869441008610d4457839f0dfa0dd41e383c521690dd6720830d2882010c238842726160e7c45784350dfa10b422e861306ea588a238c30d08ba2e2c1869441008611741cf8433047228d42588e41061a51040218433261604240d08613086a22bc1cf84710dfa01642758cce8dfb1b743ab885b267113ae21a9441115e030c8b8837530e613ac45490b529e621fc339c78f0f363e12238c84f08bb19cc3098e41061a51041cf83db070a10b423890b131da1172238c39f061a510433983db0dba11c2373c059181d1b7643085050ead117621a9441115e45f40ad90b102520dd422e90b488e35104c4982afa88200742389581138a0abc52046739c820c34a2083390cde10cc1c2466f86720d0c8598d548cb7124c2468e1a8c671e3c37e462d8b0a04a44994613913e02ba2ffcd211a0a163469445e980b2333a2f1c5e30a7e152460345e397fe15045fe45d78caa227c41445d3b0ba1882036c5cd0b96161403640658b8a1724032456b9fba371c13c8fb28abf27f46e6455b8d82012411545539122223c2e3860f0cdd14768de87568a371c9c50a44eb985e59ba264c3b31601052e0a580ae89331c9cc4a447b88f637ba241c42d104d11361d9802116010f6e1ed8321089a11b223dc5192786449a236c0591585113605788a725e5106e1708ef082ab1af40aa43bf88ae45c477192150ffe131427443a38c4e62d21c1c78f118d021e341808681670ffc059437f86724d0a0a2c40702890ba612f8a6285b700b444342a582fa1c4a146c0e114f507f618881fc85171f8c2af42458426196a0cac195015d08e6563833a846f0ffcb95858f07aa211419984e883bf08543ef84e8839734f424c40b5907a02d20dac3ff03bd064e2c28ab681b720d43d240d9ad424d949be84ac81731134309400380fe000c339847a80070f8c03f806b082600c459d8a17143615dc0e590fb151223ec31680b9165a4894477819305162c1c0018188817301ac018807f039615dc87d88fb017226cc5a240b980d62cec22684890a6e0c444b58ff680ff036403f88a1082623bc0358b4f01b220ac06d80b9074a05cc2f9841303fe410c8798297026650b44c884ea81b702e406d863301b201ac583807f03fe2d3c1468b2d245a04cc2e982a507c229a206cc8a1082623bc41584a701b201ac50b8a1b160e66ec1bf8b4f338a11ea001c1652d1a256400140db91420ba206cc8a1082623bc05c80d901b6000c41584132d1a0624b4e806b151227b4833912d22ba4c1416d8af081b701ac54480d9105602e411c8399083503661f083e300d6104c5789917031102e60358b3b006318ec8e6803113ee00c431d91cd163e29c447780db148e120c0bf96970ad6195405c82370bd6008449f80d9026e062419381b5261e17a40f040b9963e06c431b882b0c92178c09e92952ac6215c28e981f249a261c5fd81890fce0e441ee88f911fe0324193914325a226441b482c92d1a02e425794d881b700c4b4b863b239a320a040c7a90f6e1cac9a585d7048900c6b4b806b16c229c40358413090605fc50c88ef00620c5c06d81f90101036e2418a7102fe104c477803108f601ac50b8a1b06fe2c1c41583a307c62864b46823d162606f414595b31a920e0cc2a8b4f10320c6c4a5875d0bd603641df851b0546036c236408181ca0202241d5110aa6129c4da43f182b20db2160d06d29b2142a10dd4410f7e3e8a0ddd53f137906e656a8b4480db0194011406986b258da018c0691aee086c035863b21e22bfc03582fd00620c446db4069905601ac23d83e302ca000c1cc8a1714360fa417e999b11ba222c4ab83f101fe206c09985ff037206ec88a806900da00c4817885311822d3c39b899c843701ac57f8413090618ec2b582fd07320b04264821b0f7e040c28686dd0fd6156a10dc2fd00d615ac26787870caa3dfc77c821b0dce12b4a208df70f521edc7c28f8129ca3cc416f8e2b013a145c06087fb0a991b9e2b58f7f099e1b9c3d487b70a063e147c086ef1ef91b9e0808804899301ac2b5803f2aca41b46f38dd929b204dc28581032b022d3a160cf710f7e3ecc160906d09910b0678682c10206381a241c483160e120c3f6863b239a11fc1da88211e19120e2a987ed14e2195424185eb0dce008241bcd550686056c09594a0890720440ad806b120a5be424147ed8ad61ca64dd8f092986142a36ec50d20d6) (q (ReplayFast.packedGroup 6 0x80c6e140138026204a28ec2130552131a238c5c70baa12cc959446786d20f6a222c719179510a67ee925f1f9d0e0e78c83831e41080e79f8fcb0fea3f4a0a5c2030295100602283ac873b23dc412820328b6017450995d3059e51421a3c3472ca10d1639687211de100de22180370c2e1ff44b1433d850233ea189c96104090c3e35d93c08563350467a82b11a9d061e2bf98d10b62061a183c34b1ba9022e1a28e4b088a022c1588f6d067a3de2045c345060e382202ec08b00ba080c178c05916a9022e02e808b040602fc275411f901e5102045c08b06260bc408f87ad0f52449a183c3451ba20cf4702411f860e0bc40458313023e1edc893411f88e2047c10782f108020164189808b060e385418783a71c0e09442098e111bee10a421c871309ca0f6c34d839d1b1a41a492c439da12a270c1ce4429860e0c4c045805d085a449a187c30701160174189830f0866449a187c31301160c1c08f84712aca41b4178805907e610e438987bd0f6e12d46c58449091e196c5e94307861e0bc6045805d06260bc42168429224d0bc63ab91bd10f611c408f822926c20c4c28e8467060e0bc2233ce110f223852178c313011633dc3ab811f045211c49b08755041e017467891270866218442f90850a4a50bc17882f5047e078c233451d88e24d843ab8ddd023e2224114828101160bc2238c6c1023f022c189830d2881022e02e81f700ba080c393808b0eaa4dec3ac408b80ba0c4c36086b5023e46f49bd887b0a3a0c3421994f101160a6c15082e1021e11c43cd87911fad11c62388f7e811721ec0458e070ec20bfc1378de28a3b1b0418981d4823f01741898757023e0c6436094f4823f0c6435e86c11c8210cc44e87bd0702117408f81570a3a0da418d8059174633546a48c42823f1ad4360803d023e046228ec6c10d7a10cc22e842d0f7a1ea418c8e41054e1ad436082130046047c386869688bb0e0451a812b06860f6a08fc0c901ea0b7c1508dab15fe2a945b8882d17d5017602e8727023e1d64360845c823f017408f950308bb0c4c217c30d1281047e02e872716ee047c0068749075a228c1898a5e823f228caf7405d80ba0c4c08f87c10f7a449a08fc45d085e0e9c360956500ba0c4c18c811e88933d742248f7e88bb117421b83dd0626648c52d4483817e32aa22ec30f00b90dd61a98374875b08bc1d6822a86eb0e9ca61405d80ba1474057405d86ea3774a2a96310eae0c4c1869441224e1b04114886110b6217c27493610e4a39042418525045e0eb402e845c8a4b5104a59804d00920376425801c80bb5104117805d01ba04bc094836a81bb510406e801d02b2212a06ec0dd04f50176a8c92ef022a0a7c02e846681bb17142f6857901ba14ca241c31319ee5154b188ddd28821b0427487250eae4214ae78585003a4d94922884a88bb5154b188ddd28821b04274872526c2046c08f8057007e0254117846708ba149449344678bf202ac304876d039111766b58d69210910be18984c087f70e9c1144375861a1d5c189944104520e9ca3643139a0e0c4c01d81010f6a0c4c080810516ca040c75a8375012a34441fd4375862600ec0638e410ce20404082842f0eae21340818d072c06249c1ba864f0b961bf416a442f862603b45b28103085e1ea422e8d1104fe0bca22ec3130202341c01d8b65085e1ed40a9442f862604045b2810308824fac6f74313885e1174688831314ea088c22e846726f628543908d1106260114063931b27921ef4241972288cf10bc22e8d11062629d402280c726361b049e4875726c2119c44c887b0b7a04742f0857905e60a042e086fd1ae6345c3c88d228bc3029432789830b960f1a2dec42f08ba1b04688936108ce0c4c022931b2792120e21682f488cf0c4c53a822288bb0c34217845d08721104547848288bb10bc2f0845d0eae46f40578e4110be054c337872725c61d54021846728121b9a22ecd07085e4dec50585bd08ba0c642f083fa88bb1c9c97184e900861af41c0442f8f1e4dec21793eb0d7a1d64393831908b910be3c7831927d610bc021931b25c637bc18c84332eb910be3c7937b074e16f450593eb2c061d0c1d0842e88bb37bc2198e96885f0c640ca93eb06420f6c02c98fd06820dcc22e83cd046e1ad418e842e88bb11746f7478f874e0c343ab93eb0f1e0424ac887a5151e1c9c97188c90eaa010c233843f11e51e9618693eb0f1e042474b478f9bba42a418687570f4a23243c7822308664c5a3c7c78f0f4b0c349f58425151e3a5a3c7c30d0eae4fac464878f0866217c08e9723263643440238e51096a249c0d082df063a23ca3c7c757237a37749f5843d01de37bc39390c50eaa1e1441d86bd05ee27fc434474387420f6c19b83408e27229c452875689630db41a083da87f7054c6f743758a6a1c3c4c980c3124d054e186839f115e510421a837510be0fec45387b70e2612c43488a0b273a030c0a985970b5e0d8c39bc7370b02091c14d473784ce01847c6415387f6229c389839f06ea217c258939d061a510450585050a06054c06287b729e616dc817859f0b8a171c37182410b02026421f827908661d0a2c0c4e317d607cc5f7415382a666da13cc2790b011c4e1cf83fb114e0dd442f86738fce135e720801d00b22d5466989b715ad12c6186839f07f6229c1ba885f086a) (ReplayFast.packedGroup 6 0x3bf43778f04835301d418681a903ba0fd4136c85f06ae5292122c7950f363e0a0eec30d100a06a61868433035201740848ef1020201e4053876f018e011c77781dd08ee12d4249844f17ad07761868075085a10cc0d4805d020207744518eef113a1dbc0fb861329b602dc3f386b720fe13ac193805903c609b41228cd726a2311a136c26d16dd09163f783e503625c3462241e395da2c4c1f28b5883bb06a4186805d1de2029c063804701de0424219842d00ea1f7c13c86b7048a3bbcb03870a835310b403a87df042a0c340ee8ef119be132c0f183cf079a14042768087035209e435b824503be1b6407782f684f30c3423b8079086602dc3098e4103ee04043b78a9b096a124c2278bd515ea2f4c54e8b6b1ee6179c0c0979083530c340ee8ef100ea10cc453827905c206a43d7829b0ec109e6451830d03ba3bc403a8cdf0996078c1e783cd09da1f3c35b832720fd021e262808683c70c340ee8ef1014e132c66f80750fbe08548358c7f30ba021c09781f70391021e3418621010e18fc40641dd80ea0c3442f86bd0a0a140c27e8279218a22bc21a81e3216a07741bb889d2c25078e8628153061a16dc21681e305e909e613c843b0386054a13cc0750d7a217c2168e4503be0c9c9ce41a984a253fc1334089a18a0f3c85a4075855e07dc0d4807502a602240c3c43b0e4e017431f857f061a140c27784f52ada188442d83cf0fc6061caf6408980ea054c3938613055e10cc02e81a90c7e0c348b585c30b92022430d885b079e617414587e329fa061c862837f1fb201648b78865085609e45f54089835201d402e863f22d6170c2d28153087639041578433085a15fc18684f1216a63440448119064e250a157c07500ba06a4720830d06aa0abcaea43558a062502157c63f0b4a04ac1aa90b1128106a603a830d03520dbc15783f5886e2a3c1fa8152855f01d402e836f0a0613cc28281a9003a39041578153218a0f3c21d8d1f03261884b8b85fe855f109c03a805d06de13cc28281a91c820c34a3b82af087643141e78dd286df10bc0d4ce410c2601d421986150d1206a41b7468982b6355437345e38bc615c230ac1f702a5112ec01916e8877187c30a86190c220f34c68437f814e4c920d4d4e9089506560ca8fe480eb06a403a4249908261720cacf23057a3e1a03ac30d1de212b40538195114a02f432190d11aaa0dbc03a4195861a3bc412483c3086e12b40538215032a04ac02180230c26390408090b30ede5f942c0826d830609cc1364195861a06546aa836f0dcd09261868ef1095a029c66f906b18fe6174349837f147e0fcc21b805904920dbc21d86611585092605392dd042a04ac0218bd10c8a09222abc5570f9d19d601f942e8ce31ec45ce466985be0462294c8830a51196e38796108c9f179c54446178122543a2f6c7c90ad213822b3c02d092259aa1dfc567077d0e7644f839c88af1d3402e43bf8bda0efc22b86fb3001182e30581b70ce9182e48c8ae68c131edc9ff46058bb62c7a2f0c2810d55172e44a8c7514fa2c7a2e0ce4102b515f64e88b4e8ae30f6c60a40d980d643ec001808d01b22d445988b3f01722d22270c9e9052e1bb409844cd9246317a227c27909c110261b3834718290fc60ad80a721a218fc021984330ce049cafc840710a10d262e3827a858f02b40518de0844b1af486285b7098d07be20686990cae1f7c1c741c79d663aec6ca8eb71d3602a471141a7979601ac57d4011842a004400f83f082c31c8c423415fa0b240f4c7841379ee20cfc7b540cd841e084c778402589fa1d5a00ac4072e56454cb51877b002a28c40ef83d105c200941b092d0804b43f4203972b002a28bc16390d70cd25a8c8a9877b1462077c1e882cf2c2e1ddc17382e123b2160c20496910fce076c0af88411a7a12b40ff81012e2e1dbc1b38391004a57fc9bb922f0ea100962568079067221043288507267200940cb813702c2069c18082fd13be2ce45a18aef1e3e34947188fcf089e033410e41a7963a2c5c29d8b1882c301ac482819d24aa0584795419d95b62afc29d8abc826f0ce47be8f031e6e123412b8136832f263c0358604826f3c0c79b86b300a6087201ec79b2b01005687e80150cd25a8c3bb8407108234f40ff81370d8a1af440586b70d86065c03c84ad1de200f423b810105c236743b784b5053a1f5c249857106921e543cd8af5027a396209bd1fd2d4604dc0cbc2cf062904de00a81ff21fa19a433084072e561e24b518777108234f40cb8137007a067436384050a0e18742be419d86de1fac1b6403d82b2010c01e8225173a51020cbc4072e56210469e87570afa0c9c0e39045004608941b6804309590056b5187772c2e101cb9590d70d9a1a2426680150b92069cb5187772c2e101cb9588411a7a17d40cb819f033a15e41b78225028a19149aa8118802b101cb9596a321ae1a244208d3d0ca2170411286c1028a19148149283002a07bc30591d91a06081488383532fa1170620396172d461ddc86b972b0d9a1a2426690fd062a0a9c2e092830af9170643091670d7e17044a396952bb60f341b4953906d9170608490d116ca0db425a83cd124e35a4aed44cd859e04340898107293240a48b386c10d7e12d426641a7834e08120dac311036916f644b95e28b6300fc4464533868e0d9c1ed42039faa))) (q (ReplayFast.packedGroup 6 0x53419d836302a603da0a6c85f287e03840a6815382a608960fb808e829b217c070943f0d7a1d6427984350a0a22bc27487dd0c42402c3ed8031115a435c252987281ef0844cbd826701ed028e50585050d1a1a2c3d4943f01c210d445786bd2bce4e740a6824d014606d4112424d8d22010c126862e844b028c80582f51102211a070d43f0d7a084c39388c3014e1d6427e84f30a0a038411282630d1a1edc01888ad2bce4e742dd82b10b2e08ec39b85ae84c7029c070803118fe084c02187e703c2013c4568e411522214440184d681c3084c63f80a7008650fc19681e1009e077c3ed80e1008650fc408823b06c61a1c15285f881c31f6c2c1943f0b2e200c1ed8d7f0426010c09983cb04c62144070910722a20472196c2130d1a1dcc332880d273a15fc11d814d0796191417b432b8f7a1eac3dc8105044f3f447c48e331fc23fac0548dc880cb03c40818064838f22cc6f7412b861e04ac0838eb682570c3c96d8fcd27863f74022822704a2071c7e9812b01de0404717871b1b8a00b42c5951526b5071e18781091d6d04ae022822704a24b6c187955b2786083c1c280a71d363adc7598eb90f2e15c40e38eb51dae1364011832b0ca662441c5812b1d510cae75a811d1b2a0b9c16f85670c663a4a0e3ceb31d6e03cc08281c71b2a0b842b38e9085c70c447c142cb8686119a158c433011d057618884ac82af055c546815c855f242c7d142a19efe58b47c2429b8b8e4e3a147c2ad2c2641ac861428b887212643f84279873a02ba0e5c29f04820a84110858f039509be58f8c7517224fdc5fd426d8f9a01ac774424f851e5592069d06b0ba5001e069800701a907ee45385d683bb3e1c15f8e1683a35a4483541bb9c822b3206fc0a301be008a0cccfb31cda3e9c7a18dc708ca00a4029976c830f3e0c7ee87911fc5050e70891dd1f0104be1b6833a823f1414281916b0b8a331a047c30d1d36023c08f830d0376017403485030a0a2a3c393812f086e050c0c3947b074e0e841ed8753114a0e1a0a1c30d011e047c0dd812f1a3e017427e8a8f218a01a40a180a70426010c309811d0c8a161409490b528d209240cc942703a20f6c45441d1861a047c04781bb151e10dc034812f00ba13f468f82130086029c0a1811d0c8a04a42c290b5218a51a41d382490c262a042c087b7087d06ee0a1808f023e029c109830d100a346c02293c91c82074468f81dd03f610dcc4a81bb0e5e1cc41279717025213b4251424f8c7e05341e594dc83f7029c7208613279201141af98432012567c0ad90b307e20f6431f8171120222a20eec08f023e0c3440293c9008a4f4c1d3840120da089ca4389a310f906ee24c9895201220120ccc43706c65b220a1c30d023e023c0a18805151e10dc0dd8199218a077442f86bd06c64e544a141dd811e047c1868143100a2a3c21b81bb0332431402e83a7316e056c8b887f883770c3408f808f02862014547843700ea51ec1d380ed0c2606ec258836d070d06ee7208613061a047c0478a8f086e0e9c01d872700ba1f9c42f85b7263a135c17b83db2e1e02620c3c6bd2be621f20a1c11f011e0c340978143084e100432983530d061b1c63f969123b24f2408285068287029c21b98950d0633e413f9559025e1cb471d8eb91d6e3a4435182e30de2388a097ca8f27d610da08fc08f061a139c02e850309fa133c74d8dfb1d023ad47598d1127d6094421b811f1b2a0a4c13f8eb71d221a9c245879b0d9e06ec379411f84a23ad4016848d023e3a440298077aa6a01da08fc25105023adc31982eb1d75023e1869925061a346c68f808f00d22504360805d02e2047c09793ff0f7a050c1f991d882870f2c2848437009a0eb2097c05d00d205c443082290796587208fc30d011e25043609627001a08aca1783f331e9023e75c81431d3501a608f812f00ea023c0228215014a187c02e818700d24f0c68893eb03a20cb40e441d18d3e035a08fc08f00ea01740c380690a0a624c28184f3278634449f586c1064e0b2c00e84f7078e1884842889d114617ea055c4e5181d023e02e808100ea077496d82150d82216c055843b023e08a40c380691ca20e9c00e837903f6205c261942f007e003c451889910f6229471f805903a2023c84e81730f7613942f18b05180e304c556813d12e107ee27885cd03a1077608f808100ea017411481870dfd047e040886100ea02ac1f9805d10b608a410a83fb2c4e0034a1787470d1e0fbc16585cd31a102ae1f9830d00ea01740c3808103ba10cc1588cf70e8e216c11488610d821494a17811f126604bc195824f015657da0eec3fb086d047e137811f003902061f9807504da41b40ee835300ba0854195808100ba09b427f830d00ea4ffc67b909905624214145840503ba0ca41938353086e22a40fd827903910a2e44e9099080a1c8cc2041f395122b5c0f98ade84f302ac17a426d80ea01740ee826f06b2061c3608215061a0074425872727fe09b427487a90e4e0c9c1f9824b0fe509be31f8a5684db0cac0eec05d00ea061ca1799392c6e4b6c18680dd035350bc01f94c30c1242720c3d43f0fbe0d6c42f943b25b6108a03ac30d00ea06a4a2084ad0e4e217c02e85b70d7a09b498e81df099e21943db88a70f7a4cac9ce94f1030e18fc1ae8dcf0b3e17142e386e30482160413a826f1efe) (q (ReplayFast.packedGroup 6 0x3f9c1868f83005221ec04780991fba1e6c051c1091fa902667f3808f085a0c3401486d301321e141a2872d19f60a04a7b40998da602bc0148fe7061a026427d85511152405c3dd80bc81331b4c0578fe70052026432188a88133130c04785070d7203bc9948708805300a47f3407985be3d0a014c079011e0ac47d9830d1f061e1c2098099042e03041518029014639b4024943f1fca03846e3867104e63f8c182892f138222ec84a95451fba3d0c35d828104550386060830d1f06023c3c3841301ea043caac8e310f9e3f749bf80b785c23d0a051c0990f0e023c1868f8305623ecc2168079042e030415180291c2602fc05b80cd03f635bc6b88133027a04ec0c0801d07b613ac6e3863f134615bc3f49565092e215405180d2816f3904451878703f606ec0f982d88053104c05b80ef02020b147188dc71256014413988fd060a0734497802903026522060c08f05623ecc1868f830f0e104c7b08df301de04240808e311faa371c050805104e60c14497892d1382236c06885171fc61ebc37b8fdc8133023c21682b11f66228c186878703f601d41cf84ad132e074416585330212029c1ed87e70086031c26b863f2a36141a03cc78703f60bc2020c61b0c1e00c42b695ed10a9009604c82fb00d6645c06080250b8e36fc33385eb0cc65a8c562813505ce0474033876317210096017809905f60104084856d004a4f244024041805e0bec41296a305c20b9c02080e7002a040407081ff00f10386017821300d64f249e0812b0d8e1aec34284590e36080c3cd8c5680f300bc328882505f65a8c17380e7002a0fc404c80c10cc2010405382e1105e101c109884100f2038434280eb018a03dc0f7882281ef204471f40eb80d6263c0ce8f4b024a39b2073c11d23222d92070c02f01320bec03580150cc20fc485f96f910220652020c02f104a5a8c17080c10552026417d806b0dba0104bfa875722de1afc33684f329fa0c7414e8bce818320bc0178099014e0bec03590fd0b8e32543ab93c9018e43444c78047184604d4060807932aa067409e8e6c81831d5c08488048133084c019c841006500be17d884107f200bc019c63d112e456c2de86bd0db500be17d83f900d600bc6f984ad013203040198e13032e15dc44d87d10faa0b9caac811880670bec2568df300d602fc019929718b900ce17d83f900d60bfc5e28221043e0aa401940c18c7600c42b680e70a1a013483686c70e6200ce0a285ad002a3dda017c2fb01c202fc15d8841252e101c3ab80c10ada1c9c02097f51e3645bc78e8033005e3c841708ee481c30bec0358841252e101cc8b8757099e15b4a888e0f01821c9c02088c32fea45bc6f296cd294e1afca7881352df22e44706879b0c620ce42c4858d15b6111c8b140c18eae0fe4a2083d7080a039c0e2804d07ed02660b396f91022015e0ee8fe48083146c01893fe805f3be46f294cb095a51044a3956d07f253940178e2505ce02b479080e1150613bc27f80410926368407a894080830edc05686cf1ac236840208057004617e40908621079e3c2c4758917123e24d44d083250cf254f2017c6cf29ca532c77c879b1bca133c256809d01324dfc9f3806b122e247c46b89a101821bcc01786a51c86006ca5340998192532c77c84890926122c6d08f1900820264a72811b1dc9026625694cb09163c6435f8de51df21e6c04c8ee50dd2145c29e8f2129ea1ea48528ccf112e216204cd4cb09163c642498da10082122406484cf28820b741708f2101d6026443240eb9df23c5c20a94cb1df21e6c0758305125e270484b4099850a03dc04c411b84a209d404c886501ef066c08d40eb8a2e1b243cd86770eca273c4cf8989125a152c375830480671d7477c879b0d421afc0708f1929ca00cc24583d31dca145c16f8e2481c33c6426d80330705028e69e870e80970f449ff94f50096006c1e893ff06d21c9c8b78c2f0eae5a4427e91d510f606b43c282e70a5a03ac2e280a30cd654e2051c99b1d4d012ec59801b05620da434d855a80371af4a1f80a307f25104ab689470e4e038498e875901ee071c12a826702e2098c1e5881106c610e421b932b101a1ef43db87a90296163c00d87db139a012c31697a1215e05640c6907284cf0d742424263a87e028c07080f704aa53d4040c081011e10b48ec4255838e03dca1f80a315063904a7441c7a87e028ca20872701c24c7435e875901ee166c2cc94f502971ef404081710a1103dea1f80a328821c9c070931d29ea1ef435e8759128e55b41fc80f71506052c0e3860f0062597c45641c78e4e1af4c68828f2656169a0a5c59b0b320dfa07bd43f0146510439380e1263a53d43d486bd0eb200c428e88ac81c350fc051885f29e9028ea1f86bd0086028c070885d10c6052c6ee875501ee1c9c4579338829b2a4421e40a5814e029445784352169052e070886310ba217c051943f1bde084c061814b0b0a04a412a414b8296620c2df8000829742c48dd971681c3028ca1f86bd01c21d5c98e90a5004a22bc21a85030a0a1c8c1bb900b029637bc0a981c6829704a40a595112e2e43ecce388ab2d4a61ca051c14d287e028c6f7414d808603843a692e281ef160c21a82130e4e13a2051d43f10be03844578435029a028c07b414d90be1af434987230e8a4cb42cc880c81ef217c07087b7287e) (ReplayFast.packedGroup 6 0x3f3c057c311007241b425640959e86014c6e38095012e3f740298dc71f0602bc71880ed01ea03e42ab8df2815f1a9c3c386f0812b3d0c0298dc7000e02bc04a8ef116ca12b2057cf4300a655646e3405380a609741328f83012a3f72029c039000e02bc0298489017a3f3c83e811b1fba124c7ea8fe70f92048601a84ac8237001c83e993f1fce1f1425640bd8f0e0b6c2468fdd01d63f52057c02d00563f3c8368f1e80a7014cb358fdc80a7014c04ac7c51fcd014e7c186f9017900e60038251062e3e0c0298f1f095a02547ee87030e0e03ac9ab8fd51f9e1acc01c80af1b8e123475c80ef1c6201449ad821d11962334843896508a6161c08d82871e865cdc05e411b86723ecc9e793e9132d02be18b80530099025618b8053095a22dc37280951c620c5c02984ad1de2029c7c180071b8e0a741708fe301523f3c02380c6812b0c5c02980e70959014e18b80070f0e02546e380531fba02bc13e80c11e85014e04a8dc7062e014c6f98e131f0609440038707050241f47a18fcf01d63f5408c848d05ce12a47f1936b119503ae3e18fe6815f02546e3831700a637cc7c180070dca0a7c16f8e31023215d47f3907d0ce202ba04ac31700a637cc7098f83000e1e1c04a827f052641f47a18fdd1f9e03ac9bf8e3105ce03e43e740eb80d63ae407a810f1c6224ec7ea405380a6024645b8dc680a7014c7ee878701d63f3c16d80911e8503ae0758053062e001c3c3907d091203de7ee8f8304a20c14ca0892e8123014c7ee83171f0603dc0798fe71c621ec404840f7805a014c7ee849101d60c5c7c182510f0e1f3c00b82ed1c6103ae02983171f06001c3c380c11e8609f47d984151d723f1408482eb0f9d03060338fdd04a208c436782db09760a7c7e7891f20fa4b6c4d0848906c21bcc3528fe480a70c5c7c18251000e1c1caac8281327e371c7a18fcf00a600b47f387af0f863f8c7ea9737091a1b8205ecfe30f5e3f9a057cfcf012302a47f14017860a548c9ad4007806215bc7f38fd5002e3c7c0488dc7005602bc05e809902fe03047c18ef104d202dc3d7800701cf03bc75c40079fc61e1c71880510a2e01cc46588d1210e236c4cf89311782001c33d83051e860f8c070c2dd1f89030610080bd802e0572057c0171e3e02446e3802b0ade3f540188fe7099e1e1c01480af1c2612b47d183170f8a3f7424982710d522acc2228f4300d60b7c2348e30815f076400b8f1f0122371c015856f1faa3f9c2678787017a3e0c77880af04d203bc7188051016e1ebc7f185550a2e001c46f88e311b6243c45d88cf131624b45e080730a9a0c147a183950012060c1438af8816f00ac7ea87871fba1f3c24986a9156602da05ec0911b8e005c78f856f1faa00c47f387b3062e03c43e28fe30aaa38c47ee851704e22f7c0048af8815f15bc93c40918122025e0868eb88123005c026c8b70959005e00b8031099e02446e3804d20da3f3cb748cfb01323f740bf8e8b04ee0b8a026c0911b8e005c2b78fd500623f9c2678251062e3e0c026809902fe02bc04b8fcf091a3a2c03d8fdd11961ebc14090871fc65cdc7a140978ade083c18b80c5018626bc5108707094241cc04b8149215d013618b809100623f9c2b78d6f1ae237ccb7487e910aa19c4a09804d0d8e4b6c3e78a21015a623c31f91f101a61474014871c8123005c01880bd0122026205ec03f0ade22dc16040af82fe15bc26792db0c2e1ca47e796e91b8e0944745812a813308b4014c41300523f9c186808f085a0264438839d015e02f47098df3095a17a47e28f831fc60bfc0c385e12ab23d0c6e38235123624744a888d107ce12a41db84890b260aaa05ec0bd1fce023c216830d015e640205ecfe7015e0264047842d014e0924c2040af813221c47f3808f085a3f141588fb3061a3e0c20980af1e86096c05e80c1014e0b9c96e8e31076e2ee42fb83e6818302f47f3808f085a02bc18694f6817b3f9c1588fb3011e10b47e280af1e860c347c1825b01320e744388029082637cc25682e71c622ee448d908712a224b41f38305076e4b740068059017a3f743cd8beb1faa043c84e40bd8d7617640c2822e815f02641ce80290bd20c3405780bb85c237ca057cfe7011e0c34014810905c23f547788245014717847ee40999fce023c186802910f602f404c82e11be63bc40848fd5048a0cf47ee4099817a02647f3830d1f0600a443d82ff011e10b41588fb31e86028c08480ef02023f547188dc7048a2ee47ee8917121a02bc78f82990d6253fc7f240afa7920bba051cfe70562023c05e8099015e0c347c1802910f60bfc7098df3095a0b9c39680a31c6202ec02a8bb9123a238406885130a761e147ea86d3021e15e47ee8dc70912358205ec099015e3f9c1868f83005221ec17f82b11f66023c7f181870f263f540848e13095a556407e8dc71c62027402880bd1e86201c48e88d111c212a4068848908a102f618685e109590266014887b1fce023c1868f830562133c04c8e131be612b40518fe3030e1e4c35d8fd50ad2469404c802910f63f9c1868f830562023c21684cf1c2637cc25680a31fc61e4cb028fd481473e0c17f82e705c21cb47188f43013a01545dc891d11c2034428987850da63f743cd8fd5021e371c14f906d085102667f3830d1f0600a443d808f01323f8c3c980a28133)))) (q (q (ReplayFast.packedGroup 6 0x62f4a438fcf06720d4c7f284431f4e048c45a88e712c6051c038904e806b019c12880171c62001437282650ad63d0c16480351ec100de26a8fd4806b41b4a438dd91f9e3f94736858d006e048c1b98fa680570804002c0051fc63e0c01c84ad00561e4c01a402b807212b477880051fc63e0c00b8e31000e014c0268dc7005604847ea85170052018c02a8c672caa5ee404f8c5680c700e402981211faa09442568ef1000a3f8c00b8e31000e3d0c17b81b30e2a31fc203887a80ab0b7414384d2805700e478f8053009a371c0158251095a00147f18f83002e38c47ee86a914a2124c01ac0351fa9014e01c84ad1e3e00147f18f83002e38c400380531fba09ac0908fd50a2e2f84b2a85310a5e5ee45ea85c50c1a2f6c24985431b8e333c080866c80a700e4256800500a622dc6e380351fc6005c71880071faa145c5f096552f72027c5ea4053807212b478f8f8304d2024201ccf8300723d0c029825d04be371caac8fdc80a7005c71880551f0600147f18bc1123a234447080530f26061c7ea807319f602f403140739faa0a4c01a80639b8e005c7188e13022a02745dd80292b4e033c0bf82b480a7005c71880051fc62f04843892d123a238402a8f83060a014c0318e13013a034428b8fd500e601dc05e8dc680ef3e0c00b8e31000a3f8c5e09087125a0c1403582d3099e0302039c0171c6200147f18055178224744708e13013a034428b8fd50a2601ac46880072ab2371c08a986505a6569caa84063923e254c00b8e31000a3f8c0038eb902123f5443d851710e219ea029cf83002e38c40028fe31782421c4968305000e058a01cc03900a608f400380290fad014e002800700a500e600280070072014e2f08186807309447c18007007228247ee82771b8e375c72084e0807300147c18017000e595401c80bd1b8e09dc0514039800a3f8c00b8e31000e3f5428b802918ce01ac5a1402d800e1782002c007000a3d0c01685e11fba3e0c0028f43005a3ae401c8dc704ee00a400382e105d637cc7e281091faa1e6c02984151f6609f43eb40539fba00147a18eb90072371c1708df302123f542498f830f3609dc014800701ee2f3201cc101017500b6002841b1e85001675c80171c623e0c02a8039021e371c12e9535005a00e408484ad0d76384c0878dc7004e3e0c12e86d3002e38c402a800726b601cc24487c705223ecc0c08e6d000a5fda01cc02d002e001c01c8119095a0a4c2ec40399faa00e40808dc71e3e00ac7c1825d005a1b4c00b8e3100aa001c029807680c31adc0ef4053891212348318fce80733e0c0808dc704ba00a401686d3002e38c411880cd000e0c3c6d786bb1f6600e41808fe700a60014736818103320d6c45888ab0b9e0e22002c6bb04ba005c7188055000e50fc1ac8fe51f4e08cc48b891d126a2344ca5800529924d6a029c3391f06371c12e80cd1772246c4a2839b030239b4a1f835912b900e601686bb061e00a400b8231019a001c43d8ecf0ef6207c00a8c7f05de22147f3402d802e38c47c18fdd27ce1b3c12f891f134200e46f98ef11d7204040848dc71faa147c249879b1cda00b437940399d723f7401c8dc71f06005c718810f02023f5470984ad05d201ac49d8fcf0d8e093c7d9841505ca3f1201ccf83002e38c49f3891d11c2234412f805500ce3ae401c8e13023212b404e986523262eec06784891f9e05fc0ec907d0ada026201cc0171c624f9c48f89a104be1b3c0848fd50a3e1e6c2498e6d08c61bcc78f802d8d4a50fc7f2401780c23f9c75c80f51b8e03bc7098027118a37cc7ea8f83002e3f3c2468038802f3ae407a8dc701de384c01388c51be63e0c0298017118a3ae40778df3005a231475c80ef1be612b43238e1301ea371c7ea8f83000e1e4c66780790f26009c12e88e90df201acba94017918a3ae40778df3015a03d46e384ad1faa3e0c06680070cc2018c00b86c720fa143439882e71fc61e4c43d84c70559005e7098fd51f9e142c24684db002e2c8a031ceb901ea371c0778e13004e23146f98f8300a7122401cc2df05ce3d0c7f1825d0df100b61738fe2802f01ac0148c50800f0b8c04a8dc7000e3f3c0318fd5091a00b4029803905f602a47188119002e02bc7f340179b8e014417d8fcf1faa123401687871fba12d43e7827726b60bac170877711963f147b08bd911b6028400b83e3019d02be02887870f5e3f8c28b80f926b6232c46988d111b6267c4c5893101aa081c33d854f060a028414a841501c23d82054c2fb00c6025402980e701d9018e0038fcf012a371c0758fe71fba1f243d88f831fc602a4718806181fa3ae2003c31102363f740578047012a371c029821100723e0c13b8061000e04ac3ea87cf05620bb417582e10eee0df41b98fc50a4e0f44ad08b66800f02bc003935480c302546e3811b015e014c01c80071ae23ecc092806300c204ac0ae8f1f016e3bc20aed07d26ca0a6c855412b806a02ba092c047042241b477880a70046195c22e904730ea14cc2c896b500ea0ca423f411b815e039c04a8dc701d63f9c3e28f831ade35c4029811b093e12ac01c8a231f6609ccbcb87af1fc63f54718851717c503e613982691f6636bc78f40ed8cd237ca04ac311012a02f60878eb8812b02543e788b72ab212b204ac05305c222dc6f940539e86014c6e388b7012a) (q (ReplayFast.packedGroup 6 0xc244854061803e0004028804d00721a44039871100c6018401c804d00a2000400f869100e61c44031878d10be45c42b486d50dae430442d823b00ca03ec036807905f2187440b8fbd02e653a41bd940880cb15a4954811700ca22c203cc039009a0144000801f0e22018c3c6856910b608ec036861d102e3ef4c6c865680db1e3449984b30bea17c418940638ad243043a7823b018a030c08180f100c601b41e340738612007e028800110b6217c02680390476510421a807b014a031485a801f00aa1d4403187112cde1c3c12386d30dae05440e4824d06da0f14146406390be031400f885b00aa1d44281917100c642bcb8b8083096650241b6849d0be222c4ac487eb29c64e440e44055847604a402a4063847602140a4805583260db200fc01f2c8a592402a82392e1e0ec40ac405180c63bc2026c74d009900e6000803900a221ec3a6821b0e823bc2028c00100e601dc01c80790caa544424a860500a20adc42f883680a35444326807300ee0cec1da808928823bc421a80c510be216c85a805130861d441a083710519022603b951113c501e6000878700f10006c5194d51bde1d34083945b000101eea2084fd1de101e603b807a80e701dc03c83db00e601ee01c88b080e701cc03cc07700721954226407387b601ca03bc3a902a61d3413c8073800237ba01cd1bd007101460c98129068100e619d805128823bc441a80a5018a195c01c87470e9e140c21a8651216a13f4bc4807308065a941e884d1038a0ccc33e85230da653cc32d83b5010a1382039cef1106a37f46f7885f22f21a5201cc05128823bc421a8651106a42d419d81bf081e4d7c86a803910be6464062866f076a037cb2b40018002040ca6a406585ae4ab2031c7411f45018608684c080a31034412883505a20c240308173071e590cb41877f24ce4534b6097452f12194419d80631f460abc2918583066a0644028922f0982044c6ab81e704b21f5a028c52102fe0cec0328113033e063c6ab8fb5103a09642af848908b6014403d87d7034e026c46585411a9501962f6811680c71034412883505a20c240308173071e5e24328833b020e016c4ca81a5245a019438884e10ea2064c38b406186760ed423f838d11da05f40bb875080ab0854097404f80d60c2a009c6810d1a004a026c3111de1011e3ad96d12e2d00e626483b300122fe201ac03900ba1cd4a7a8def014e43149ec804d009e00d406390d116ca011c12980550aee308c04687d3096a1d7406c8bc3178a2f2423a8bc680ab013ca7a80391bde2d941298035009a0174030810901e60152030c1a729ea37bc05380c7008e2d943e98fdb096a1de40394055a9ea00e46f78b65014e031c023832b023900d601c8def0e4e1ad43ac87a7009e0134a7a90c5014e43440308863006a5d048e080ef28f206d201ac0391bde1c9c35a875900ba53d4862804d009e1e9c3dc8fdb014e43445b2825300c2218c41d82131afe35ec0d38063006a01545c186d726de01cea92826d00d62bda031d0c50e4e10ec1e181fd2db9018625883c30c0e0bda027c04d29ea37bc86287270426029c01c804f0d6a1b6402a84e9066600d2027cdef05be0b84a7a87d3020a089c2ba834e809b53d46f790c50e4e084c0538039009a013c16f82e10482015435f86b506561f4a02ac75909d243443f0404fa18a1c9c109804f29522d9414c948d07621d64274956722f61f82027c7b9009d0136a7a804d0f7208f4027c1050539013601c94f51bde029c39383db005a4344a54804d05c21f4c143806107010136a7a8def218a52a41ed802d087600e411b8b65291900e63a2874b29ea37bc6bf8d7b09e613f42828213218a014c02694a90d0e07140278039005a0f6a027c213014e0b8411f87d300460a1c0218532807353d46f790c509e635fc28280311af60f2c02694e10e961d1410984fd29521a1c0e1803905320ec41dc404d807253d46f78d7f1af6014c0268034807353d46f78d7f1af6014c8628213014e141427e84f30e961d140278035006e00e2029c43b0111013ea548687038a1c3a01ccd7f1bde00c46bd83cb29ea00ec01c8ebe809b53d46f790c509e6141401b84fd0a061d2c3a280c5047637bc0188d7b0796084c02781c50c8a0132027cdef0426133c34387730cca3f6c7928dc91fa23fac22a8f44809b047401ccdef042653d405380ef0282053c10240378476017422b94f51bde00c43a2874b0a0613cc27e8505014e053410981010b02094c17086650fa613a4343804f307611c419787050ce61f9201ac3db298600b6a18801b30f100ae1748f44804f18f42de4017800a009c00b8e310056001c7d1800505923d0c1678fe31e3e384c04e82571e9200da003c005006e00140168dc7061a14d4003802b1c26001400b8e31061241b47e7850b09b612345e2806b08d100b604b8004800f00140038027812e371a003c251002e38c40158e13013a00140288027006a3f7435d80071ec20b24167906d317a08ac7a18fe31f9e0034024820904c21b442218e6d1f66521c1a98fe51f4e1abc09187d925ea230438a893906460ab2003c0351fba1aec1288007005a3d0c1308fb30c4639b401c8587009a3f942c6906d1f9d01361b0852a807300d47ee86bb04a200b47a182611f66188c736820b0056384c01380171c62014404e800520da) (ReplayFast.packedGroup 6 0x11601a8a64807f054c6f7403da0da10946ec91d90fe2169400e403981620722011c023001900a6006822900471a6c000401f87da000200cc00d064e0002006c30d000200f400c800d003a4b6cc07976f10961fc41f581a906ea10e2006c03d0072006400e92db0002008cb1b942f2986007c00683a7102200fa011ca7300520ac44088022807f0174045828b0102052a01cc019003a00f41ed857114861cec014801fa5b658dc9ff9099102a212a00cc03f14e600fc01e92db00020ac46a8801f005201641988019008a2d5c24a83210b6a16e401c993902ad0116014805905621cec6679555015500e602b834b00720afc72b401f8562007c00091d92c2a180a01fc03d25b6000402e86752c6e108c31f85a503b616d4111801f02960f4201ec229074e00f4a17800d007e10e424c847a807f08a41d38047007b08a40008df3074e00f41e683c924b100f6114800110764b6c1f583d503565dbc00e905f0fe100e61838056803300fc2b8400f802e2894707400180b22d5400c82250032003c02c82b1000225cc66a8cd3174621e462140018032000402c800f113a333c669873b0051003e000803d0452006400f808f061a013401e80191132016400788a310f6007c047830d0002011401c400f801e2b0a01cc001007a012483480190452007c158830d0442087c1ac9337047a08a406685110b4653e44369173107200e4237404d9be603bcafb404581de011463f4049803200f40308228808b1cb408482f70bc2017a01ec0190562003c000807500920d9c01e91bd08d900f60008019009200a403a82b1001e00f4065804480930c3477884ad18fe1cbc34980a719be132c066808f0562010c8688e4103ee61cc06980870c7e4c2a022c53306ce102401fc73b182100f600c830d0002007ca6d808f03ee28fc02c81e280330c34000801900775fc4014401980020c3428c8a7318fe1a0c20084410202088a007c001067200a40078223003224f41a6401988f63e2453982bd18fe00ecace8f24801f0ce419d830d0562023c0078ef1095a132c66f8075068e0d0c0538c7f21a21704c2e8693010e04242cd85a8801f0ac4186802906724b6c007822f287a1a1401e9633066e3d9c00c8df32f92031c1b28f2f003900f619c800f045e1a0ca1e802318fe5f2409b82b31eaa0cfc7a840239aa2015c09b833f057e380a007c339001a003c02280491be635441568693066e37d415f88b88003000419c8023061a0ac4034802b00aa00f496d93c3285e018c3de87b7007e16c438d8059165100ae1a3801b0685008e000833900464314b13800d285e0752011c00106720c3423d4001861a008c000805d009a00ac862962729ea003436093ff285e08aca7082e50ade1f4a015c04d004601748938def1a2213f416a80ef04463e247198fe11fb609fc015404d8046000482d8051224e37bc68882d505020132028c023218a53d4aac82228057104c015402380020174186808f003e008c01e83db0f5201440318b13113a390406b8af116be16ac5aa919503e5018e3608069003e0ac40319627001a49641154063819600f444e801f061a23c41d7859519a901468629900807b00f402e80510a06141445490990e46101400f88930692582a028c03d00a2426439186c12fea30bc202801f061a017445488932c16171c31f827b09ea236422482a10f36050a028cccf01962d6a01ec06905620c3401e80510d825fd40ed805d06d64b6c21180dc80a301442ad403d8d825fd4202808f01de007c18682f48047054c03482b1061a000402e8727218a589c011863f09f213fca65844b29e200f400d8533263900f600e83690ae24b1c01e4023ac4e02c418690c52ada251c835872700d20ac431080231186076c1b4812702c1008e158889d051e0b2a000c05d0c86008c186885b00aa0004862962720d6251cab690c280c3007c158925880ab08a4028c2b1008f01a400f925880470174321830d131a008ca38847b001a589a011c05d0e9e190c186898d0452115c8de887b004613f4023404d81de0bca023c22302223f6c14984308047115c8de887b00ba1d3c321830d131a083c011822904820fec21c82d5224e0b940238aa10359011e186805d0c8626341148293044500e62e896388047190c2e78023100221a2011c5cf0a46482a00fc42d011d000603b800080230ac40348a96800301443a7804d0072000442f885b003e018427e8503018a030c02a804722e212d404980830022008a023c039009a01443a7800110be216c0308055008e13f400f80651d6a105c3a880e300c5015611d858500aa0f1a032c0c3018a140c27e823b020e03bc080843503420f1c02a806503e2079403681e7090e01ac38d8b2a80db13f408f801102f101964588205242e0722023c06101860314028850309e613f4000885b10be1d3c02680390476190ca88913b008e041c0fc8435078e01540e497172e4d011e008866d26920154011804728120db403281c906e21772032ced70fd50186030801f0a425104026830909c1018e0f389e880c3510400f80510002216c42f8747007215a48b880612a224aa42f88011021a12e423e868e80c30144000885f22e200e403180110aca0182031c001009a22c4028885b0e9e00e499b839680c30814260401f80a2007c030830929c5018600f805100c2))) (q (q (ReplayFast.packedGroup 6 0xae000800500d631d43ae8007190600cc62f83bb0a72007c02183110055010e000853913d211e4acc4033800200140358c750eba001c641803313d222c423c8541171e00fe3d08c810e6a20ec905403380020014035800718ea105c18887730ade00cc00f853d1efd00ce000831107fe48bc3c5823724421d2c90e88ad0ea20cc4a34402b8aea3dfa00ec5771efd005600099170dbd001e000800500d6105c003991700664a5c4178b9111de27a463481b10e76005c3ab81db0c7615b4a888ac502ca005429f801f0be200746a7802b08b20a8403390a50d5a5c742be402b8eae454c2038651334e45bc854878b0e4e0a3200ed2a922a60434184890b08b100562b691531efe3ad408683091b86003c485807108b2007a003c001000a454c03584170dbe31d45c881b1000e486c3bb88ef21ae175440f936f18d2005462f96f10e7e14e405f8480802b0c4439581e10ade1f3c7bf87010a7a007a003c001000a01ac63a86df1082105c4f496a52d8247b43ae8c690a82274cacc87a118be1cd43668643205209bc06d857c800b000458f921115e2001420b801516c200fc1f183ff003a2d7c0158a890086003c02780070832007c3ae855913f5010e1ff83091ef5001e02780068057000431e83ff0f3a492438884e11f8500760008849005500565788001163e001494b8417006627a45af873b002e1d5c00e8015076500f6000806b24222bc4002830113d24a5c01e4005800201ac0028b6110822d540ec8a1900860ecc41296e12d4a5b048f689e90eba1dec5a2854113a6011c024800f06061e8c67984b70afa036c2ce404980024b94184820506023a6a023c3910bb6068c0b98c1e808701ac0028b61002b000420388252dc25a94b469143002a0b3c0b18e9a800b01ac5aa8295000201ac5aa8871141a22c445680050766010c2ed400580d628641ff968d22860c9c00782a923b200143cc8a8902e63b32021c001115a01ac50c804307661e740d1404394321daa01fc06b007b000c5b0401d80d6007419c95111512516c4ee8897169e056c4088b5f027e05b4738401d800254442ed8351067201ac544856d006227a431d81f915e2059400e88970cce605c5af81892206100c2be88230fce05a200ec00100d6475487d818931ba2d3a00dc001005a2c7c000803f005a32040008043003604d401e802d003a2b144f48637036e01063e589f52f6500f6020803c803700f42f5804703f2103c0bd801a808f00f40fc81d680875a5c01e4041881e05ec2f981f502de006e00d990e807b000401e403f80024d7c01ec02d0dbd006e32881ed003607a201dc00f2f5e0eca01bc895106a46ec19d820c803b00b4000801d2422309c586800926be05d200ed21100020074c8e8174803b000400480370caa2124420801c806f2c34016c001323a00b442496ec805b00040358037082e2d7c0168b54806f000432a806b003e105c5af883524d627a476d89b112be4e4422f875d0ef61dfc5a2847316761a3c1d998a5001e4b942ed96da805b612431e889702aa16f2015c8ab1f9100a69a783e50725008e0838040800b0e6417e8004803f000414b401d800243548f3934680371864294401980fe22aa008c6351179003e0008130801b1224267867e800f01c407f400587c617f420f4001800209e400f4001800a09e4000801100360064b4883d123b200a400393ff0a1e008c836400784f20004002801100360064b4891d9001a15bc284869b20d9001613c80110036003400c802900ba00ac836802d063200ec15884eb1aa2001c91886bb0b020c64007800509be0afc7be400f9c2209d46fb4007805a0c6400d803b056209e40008011001a00ac00c83d100521f9c362943f0456559400793e310860f540d7801d000e0b7c25787c3091d007600e82791c82138c02c8483006d003e01580110d8a08ac13c80010036006400691d9225652c2003c2790022006c00c800107a200b418c803b00561b14ab2867109d60ac4023805d05ee03f4007800709ba21ba016c02d061a00ee015805d04f2004400d80190002011c21c9487007900b600882790002006c0148421001900ae00d82790046004200dc011003600ac186827900020fb40238109005a00ec20083530d8e47641e896910a0e4f2201dc02d0022006c186827900020fb40238101041e26640e582290842004400d830d04f200041f68047005a00ac08480b30f9d00b600d830d04f200041f680470202004484e8f0880570c3413c800107da011c080820f1a224fac0e593c2803709e4000801119f61a6c187401184f20c3400f80010056006c016801123c100de0af8aa2805b0004015801b107634f472084ad23e25c5c01684390ed20d5c433402d856201d41b3401b808e0004015801b1de212b40538109005a00dc15880750a664764b4882cb21a21f9c283951b09ad00de00d803a805b011c00d84ad02123bc40158a65014e000472082b100ea4764b48836700864344283951b29ce0514454401b800200ac016801b29c200da00dc2b100ea14cc00d82ca805b00fc01588c3005a0ac403a8368805b00fc461805d000200ac11d8d7b29ea1414029804b06d900ae00083ed0dce000401680471c820ac403a91d92d2200ac1a18347095a056c2cd926922f900b66f78a651af635fca7a802d00a60172023c08f0879) (ReplayFast.packedGroup 6 0x2d142a0865f1362257c1f4871f007500be000802b001200745788b1f000a06245b0973311620f844b081e51f9100ae0008025001200745788b1f000a0624188926b1d362d841f0896103ca3dea012c001001200745788b1f000a0bec17e800f01ca102c4b092f92cae070496e401d8002002400a8a89163e00140c481d9059a0ee4180801d13d100560008009163e00140098189004a15f431285df32322bc400a83df106a5d6cb6292e502c500960008b1f000a06248d7869d0992016c5b083e1004a2bc42058f751e2e0eac10c800e804b000458f8295083a0e440d182fb2a9d0026000800500260624035862b00122e449e28c83005600bc80780250afa00dc4f4402f800200ac03580050312004c0048b910c564f146418835036e105c4d390ed2de20034206984100b61dec3bf857d0d1e09ba015c00100d600140c4801300122e4431593c5190620d40db8417158a0ee42f38bbf21de22549cd8bfb0afa04cc14493370c8247c42d286bf0d31009600084170746403c76d800d0afa61f400f401d8002225400980050312105c00e806b002a2d84578857d278a4794313800d077e007c29e98391689007600085ca802b01ac5b08b7315e1004e00089c8801b00042664007b2fe2b12002c00100261954002803d000e27a40068b1f0042000400289e90016000400289e9001a0ffc01e8b1f05f600bc0128a950709004e0008005007a001c4f4800d17f62c7c36f8c75172218ac00988b110825b0463485410cba269c87682ff253e003c09d92e51589004e0008417000a00f400389e90dbe000417f800f0f3a0ee2006d68d00170bfc00740078002001401e8417000e1b7c006800b062a0a9c0a783b880170004002803d000e1b7c63a800d163e002c47782fb082e2fec36583b90afa1e7402285ef10ed002e000800d000a00f400386df05f60114009826f28e215f400583b880270004002803d001a44a462f8b1f082e001c63a80bf05f60114a0f8315266e58ec9e481b5008e377c07e8e1c801b0004002803d000e1b7c0068013266e3b541378c6e80270004002803d163e00340098c5f017e001c36f8b9118ea105c1ff801518de177c1379791064e0c5409e91d905522b143cc824b148900560008005007a2c7c006801318be02fc41d80070dbe2e4463a82fb082e3b1cb1d81b5008e0324a95882d02662b142d0869d0016217c25682c7018d004e0008005007a20ec00386df172231d458f841724121f9c00a857d077e3b1c404801f03c22fec2f2939b0276004c56240158002001401e86df18ea2c7c20b826f14961ccc562400d80025b8c003c001000a00f40188c5f05f60054003883b0c7a48944358035003e26b4ce1800d18dd001e0008005007a645c5c88b1f000e23ba00ac001000a00f458f88a111de001cc8b8b90800f000494b80310ee10016000800500d6001c021803f003a0c440188c5f002a15dc5c88f95114200ac477401d8002001c4f4803f00860074002806b1906012462f97bd0ada31a43af8fd680930004002863500d6001c4f4803f0caa010c00e8c83017e1cf424a8bfb009222ac0258c69097e55cc4bd9428809748d41fe4049809259c4a5540499d4e3b4c0858dde807f0004021800500d6001c02488b1007e317c0258ea71da6042cb7a403f8002001c02488b113d200140358c750086007464197bd18d21d7c01f404bad6602fca5540498002001403586df172206c463a8043003a001c64183110092013c62f804b0099013e188856f1efd01360008f930ac615d463483bb003d012e0008311009618ac324806b10e619744d2804d18d2577c2b184bd1aa62392026d8451aa6042405f8cee80970ffc7c58109017e37e2024c001062206c4315806b1d3e3a9468a856f0ac615d462f8c69003e179432c89a5308a0ffc4398e9c80870004002806b003a010c63a804718be1b7c5c897bd18d215044f4831100922b14102882d0a2e3a92024c00100860014035801d18ea011c62f97bd18d214f400f930f0dbe105cc3e8c6f029e09ba023c0010a6a14e42a180488087000400e800500d6010c0238c5f009627a491288a1003e14dc4d98c688097000429a853b0a8a01266349373003d011e00080430caa00740038005082e00c44f4800100d65ef463484950a7e011c5fd40438002001c002806b0086317c01889e9115600ca021c001000a01ac00388ef322e2e44015c001036201ac6748c82803b00ac025804306220072021c001009600140358049172206c40218c5f017e18d401586550eba001c4f49599092a27545fd90ed2cf202cc0e78c81074a04cc562973f31e231ba025c001000a01ac0248b910362010c62f802b0caa001c641804b13d214ec2a2849518d2007c5fd957b07fe1fda025c0010c6a192403583110ef231a425f8537003e4894477882b2de23534a054049b22e00aa021c0010056010c002806b0caa001c24a8bfb07fe450c16795a880870004003802b006200144f48033115601ac32a849517f6105c0218c690a7e011e00f83ff031648bc3c5404390761df43c0868e8067000429a863b00d640ac335801f0b8a14fc8288c68805700043ae800500d6001c6418c75005631a43bc89e9116200cc62f803f0a92465c00f403f800201ac0198c5f0c5619744d389ab222a275c3cf803e8067151cacc94fb0745)) (q (ReplayFast.packedGroup 5 0xc00492d90002002400188ef002a5a5c4f4801f2d720034bf480130a7e3ad200ac001000a06240038b1f036e000c004855d2da65bdc95480130afa27a4006857b1301004600d841103f203942b981ea800f000c004806b000e00445788611082207e4a31401180d6000c004800715e243c40164007800200544f4801111de01ac0038a89000a06241ef816508c1005600496970005001e00080030012001cb4b89e88023000c9338008800f00043c380090be6000ca8881ff001a46cc47787390eae005a001c0010012001c31e800313d200440358b61002a2a242f9951103fe4924336800d003e1584a228013001e1384181807c802b00040028189002201ac5b0800313d2002400a8013337e2804483915d0de900560008011000a06240358b6107c2000c4f480092ae22bc496a915c8023000400189e90012001c32a800503122c7c64181b7004219244198015158a0064009957117220f9494795b3120624242d98a03320a1d74bde83fd001a12f4008401980020ef44fb4015800218f4a8881ff235e00343ba96d10afa15842bd806f002700040dc40038002001c0049225003e00c400688a1062215dc87d896b136615f405c8cc1000631a2003c009323a00040098b1f190623bc0048b91003227a44558007001a00cc2b68fda800f00046bc800503122c7c0db8009130200540038c688033000400281890026320c5c883e5163e23bc00a8ac500020024018800d163e18dc0028189036e20c42bb81ff2da21834aef8c69063e27b4aec4015800200140c483e50012614c49f857c80270004477800900d62d8400a801315e2006400189e880330004002818900d62d840048019001a54442b684a71fb6455c3c98028803300040028189037a35e40358009130222fc5a2997f1511005600080188027000403580050312256c5b04009803a01ac0048af132320052004c001001223bc0028189003a01ac00a80130c521d9c9e28b6125ca0bf4007401d80021b7c0028009163e0074121813303122e44477801324e2320c00a862902e6597c206861b024e3f241d2920511660c6caef8591315a31a400f970712990076000800503121b7c5c8800911de004c58f92711906182c00a88310c52105c1ee81732cbe049c1d2920507de0c6c05a857d0bbe403cbdb89a5134e252487683c10572074a00ac001002600244778629000a062400a8b1f0dbe182c56282050bce3afcc1097b71166269c18890ed1d360afc0e94015800200244778013000a06240358a892fb62694833915d15e25bb42058b61115a05aa004c0010026002458f80151512193c00e8af1004a00ac4f4802f08be) (ReplayFast.packedGroup 4 0xc2068001000e0024001801117222c7c0028189082e003c4778637001603240068ac5262a261c833813d309e15f2006c0010006002400b889b13d2002c07480130192001420b800f11de0624a8881ff001a0054ab78283003d005e000800b01d2004c0648007163e105c0048003001e23bc31b8011172211ac00b8ac51a7654440ff897710ea00342a981d7003e1d7423a857c802f00040038b1f0012261c099813d027615f45fd85eb0c72126a005c001082e0024001800b001f612401388970d7a11aa005c0010012000c00d8013000e005c0ff8ac500222e444778019006215b44f4801d1fb6003c41f887f00464b9c00595a8801f000400b80090006006c00980190ada00140038b1f00222e440ff8ac511de00747ed86671ace35a401889e90c76192c32681892d061dfc4418021309e0b0c09c897f003e3f4c25e86ed0c42003c09680392cad00860008009006227a40038b1f11de18dc0028189036e01042be401d8002002401889e9000e2c7c31b864b000a06240db853f003e0b0c2be857b249a04f447a89870a2a25fa00dc7830ac20ff4298861b0c0100660008005031223bc4188007163e06dcb86800c802f00040038009000600140c48b1f036e4b64477969713d2005c2b68561001a004c68c8980802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43993 : (runProg 6 (evenMask 217) (s43993,get4 s43993 0) p43993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2979,Z7837,(R u1 Z3 1)⟩,⟨Z822,Z3885,Z822,Z822⟩,⟨(R u91 Z1610 91),(R (R Z5622 u60 60) u124 124),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2309 45),Z6982,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3241,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1019,(R Z4910 u78 78),Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R (R Z5786 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z390 72),Z3460,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u22 Z1216 22),(R Z5117 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1987,(R (R Z6136 u30 30) u94 94),Z1987,Z1987⟩,⟨Z2666,Z7429,Z2666,Z2666⟩⟩,⟨⟨Z579,Z3684,Z579,Z579⟩,⟨(R u91 Z1397 91),Z5258,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6664,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2832 87),(R (R Z7655 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 (R u91 Z3041 91) 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4229,Z924,Z924⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5712,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),(R (R Z7044 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3304,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1041,Z4945,Z1041,Z1041⟩,⟨Z1867,(R (R Z5815 u60 60) u124 124),Z1867,Z1867⟩,⟨Z2522,(R Z7338 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z406,Z3517,Z406,Z406⟩,⟨(R Z1278 u27 27),(R Z5155 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2021,(R Z6266 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z611,Z3741,Z611,Z611⟩,⟨(R u91 Z1440 91),Z5301,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2204,(R (R Z6784 u30 30) u94 94),Z2204,Z2204⟩,⟨(R Z2864 u64 64),(R (R Z7688 u30 30) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3147 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z969 87),(R (R Z4542 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1677 u94 94),Z5743,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 Z2361 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3325,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u22 Z1114 22),Z5015,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 Z1905 45),(R (R Z5851 u60 60) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2555 113),(R Z7370 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z477,Z3582,Z477,Z477⟩,⟨Z1315,(R Z5173 u78 78),Z1315,Z1315⟩,⟨Z2057,(R (R Z6414 u30 30) u94 94),Z2057,Z2057⟩,⟨Z2755,(R (R Z7534 u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u109 Z659 109),Z3795,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1491 u30 30),Z5372,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2226 107),(R (R Z6849 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,(R (R Z7770 u30 30) u94 94),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3198,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,(R (R Z4683 u60 60) u124 124),Z997,Z997⟩,⟨Z1774,Z5766,Z1774,Z1774⟩,⟨Z2477,(R (R Z7248 u30 30) u94 94),Z2477,Z2477⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3388,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1187 87),(R (R Z5055 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1964,Z5984,Z1964,Z1964⟩,⟨(R u113 Z2617 113),Z7399,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z3620,Z512,Z512⟩,⟨Z1348,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1348,Z1348⟩,⟨(R u72 Z2084 72),(R (R Z6573 u30 30) u94 94),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2804,(R (R Z7601 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z749 u16 16),Z3847,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,Z5399,Z1576,Z1576⟩,⟨(R u43 Z2244 43),Z6933,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2991,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4111 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1614,(R (R Z5635 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u109 Z2313 109),Z6999,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3252,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1026,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1026,Z1026⟩,⟨Z1837,Z5792,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z7303 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z394 72),Z3467,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5125 u78 78),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z1991,(R (R Z6198 u30 30) u94 94),Z1991,Z1991⟩,⟨(R Z2675 u124 124),Z7434,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z3694,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1409 91),Z5267,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2169,Z6719,Z2169,Z2169⟩,⟨Z2841,(R (R (R Z7659 u30 30) u64 64) u94 94),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u86 86),(R (R Z4243 u60 60) u124 124),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1659,Z5716,Z1659,Z1659⟩,⟨(R u45 Z2332 45),(R (R Z7098 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3311 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1083 87),Z4982,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1876,Z5828,Z1876,Z1876⟩,⟨(R u49 Z2526 49),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3531,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1283 91),(R Z5160 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2041,(R Z6286 u16 16),Z2041,Z2041⟩,⟨(R u113 Z2718 113),Z7470,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z615,Z3760,Z615,Z615⟩,⟨(R u91 Z1445 91),Z5308,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2211 43),Z6794,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2868,(R (R Z7703 u30 30) u94 94),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4580 u60 60) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5747 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7206 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z300,Z3339,Z300,Z300⟩,⟨(R u87 Z1175 87),Z5024,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1930 109),Z5858,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),(R Z7379 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z3589,Z488,Z488⟩,⟨Z1322,(R Z5177 u78 78),Z1322,Z1322⟩,⟨Z2066,(R Z6448 u64 64),Z2066,Z2066⟩,⟨Z2771,(R (R Z7569 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z665 u78 78),Z3811,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1506,Z5376,Z1506,Z1506⟩,⟨(R u107 Z2230 107),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2886,Z2886⟩⟩⟩,⟨⟨⟨Z149,(R Z3207 u94 94),Z149,Z149⟩,⟨Z1001,(R (R Z4699 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1778,(R (R Z5771 u60 60) u124 124),Z1778,Z1778⟩,⟨Z2481,(R (R Z7259 u30 30) u94 94),Z2481,Z2481⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3413,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u87 Z1191 87),(R Z5066 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1970,Z6033,Z1970,Z1970⟩,⟨Z2641,Z7406,Z2641,Z2641⟩⟩,⟨⟨(R u43 Z525 43),Z3637,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1355 u94 94),Z5198,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u72 Z2088 72),(R (R Z6578 u30 30) u94 94),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2812 u23 23),Z7633,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z773,Z3866,Z773,Z773⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5405 u60 60) u124 124),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u43 Z2251 43),Z6942,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2952,(R (R Z7794 u30 30) u94 94),Z2952,Z2952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2995 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4140 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1618 87),Z5645,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2317 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3262,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1030,Z4931,Z1030,Z1030⟩,⟨Z1853,Z5798,Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3495,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5143 u78 78),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z1995,(R Z6236 u16 16),Z1995,Z1995⟩,⟨(R Z2679 u124 124),Z7449,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨Z1413,(R (R Z5274 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2177,(R Z6764 u16 16),Z2177,Z2177⟩,⟨Z2847,Z7674,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3115 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R (R Z4303 u60 60) u124 124),Z936,Z936⟩,⟨Z1669,(R (R Z5722 u60 60) u124 124),Z1669,Z1669⟩,⟨(R u45 Z2336 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3315 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1098 22),Z4989,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1884,(R (R Z5835 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2531 49),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3550,Z455,Z455⟩,⟨(R u91 Z1292 91),(R Z5164 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2047,Z6312,Z2047,Z2047⟩,⟨(R u113 Z2726 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3764,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1453,Z5344,Z1453,Z1453⟩,⟨(R u43 Z2216 43),(R Z6805 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2874,(R (R Z7736 u30 30) u94 94),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3181 u30 30) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z4624,Z989,Z989⟩,⟨Z1754,Z5753,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7225,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3357,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1179 87),Z5042,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1946,Z5864,Z1946,Z1946⟩,⟨(R u49 Z2588 49),(R Z7386 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,Z3610,Z500,Z500⟩,⟨(R Z1333 u30 30),(R Z5182 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2076,(R (R Z6460 u30 30) u94 94),Z2076,Z2076⟩,⟨Z2781,(R (R Z7579 u30 30) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3825,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),Z5381,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2236 107),Z6906,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z1005,(R (R Z4724 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1782,Z5778,Z1782,Z1782⟩,⟨Z2485,(R (R Z7263 u30 30) u94 94),Z2485,Z2485⟩⟩,⟨⟨(R u72 Z382 72),Z3434,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u87 Z1196 87),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1976,Z6054,Z1976,Z1976⟩,⟨(R Z2650 u60 60),(R (R Z7414 u30 30) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z3653,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1387 91),(R (R Z5205 u60 60) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2092,(R (R Z6588 u30 30) u94 94),Z2092,Z2092⟩,⟨Z2819,(R (R Z7643 u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z808 72),Z3875,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1602,(R (R Z5416 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u107 Z2273 107),Z6959,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2964,Z7805,Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2999,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z894 22),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5650 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3294,Z191,Z191⟩,⟨Z1036,Z4939,Z1036,Z1036⟩,⟨Z1862,Z5807,Z1862,Z1862⟩,⟨(R u113 Z2518 113),(R Z7333 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z402 72),Z3501,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1247 72),(R Z5150 u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2012,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2012,Z2012⟩,⟨(R u49 Z2687 49),(R (R Z7454 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z605,Z3722,Z605,Z605⟩,⟨Z1430,(R (R Z5295 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2200,(R Z6776 u16 16),Z2200,Z2200⟩,⟨Z2856,Z7679,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3139 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u27 27),(R (R Z4458 u60 60) u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1673 u94 94),(R (R Z5735 u60 60) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 Z2356 109),(R Z7180 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u22 Z255 22),Z3321,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1105 22),(R (R Z5009 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1888,Z5843,Z1888,Z1888⟩,⟨(R u113 Z2551 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z470,Z3560,Z470,Z470⟩,⟨Z1307,(R Z5168 u78 78),Z1307,Z1307⟩,⟨Z2051,(R Z6348 u64 64),Z2051,Z2051⟩,⟨Z2748,(R Z7511 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u45 Z631 45),Z3773,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1477,Z5363,Z1477,Z1477⟩,⟨(R u43 Z2222 43),Z6824,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z7754,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3185,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z4677,Z993,Z993⟩,⟨Z1769,(R (R Z5758 u60 60) u124 124),Z1769,Z1769⟩,⟨(R Z2457 u16 16),Z7234,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u72 Z328 72),Z3375,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u87 Z1183 87),Z5050,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1955,(R (R Z5869 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2605 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3616,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨Z2080,(R (R Z6533 u30 30) u94 94),Z2080,Z2080⟩,⟨(R Z2785 u86 86),(R (R Z7597 u30 30) u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨(R Z1517 u94 94),Z5389,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),Z6915,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2902 49),(R (R Z7785 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z165,(R Z3235 u64 64),Z165,Z165⟩,⟨Z1009,(R (R Z4728 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u43 Z1802 43),Z5782,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2492 49),Z7288,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3454,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u87 Z1200 87),(R Z5081 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1983,(R Z6100 u64 64),Z1983,Z1983⟩,⟨(R Z2654 u60 60),(R (R Z7425 u30 30) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z556 107),Z3675,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1391 91),Z5241,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2096,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2096,Z2096⟩,⟨(R u87 Z2823 87),Z7650,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u72 Z812 72),Z3880,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u87 Z1606 87),Z5612,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2297 45),Z6974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2970 u60 60),(R Z7831 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2982,(R Z7841 u64 64),(R u1 Z4 1)⟩,⟨(R u72 Z823 72),Z3886,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1611 91),(R (R Z5629 u60 60) u124 124),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2310 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3242,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1022,(R Z4911 u78 78),Z1022,Z1022⟩,⟨(R u107 Z1828 107),(R (R Z5787 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),(R Z7300 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3462,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1219,(R Z5118 u78 78),Z1219,Z1219⟩,⟨Z1988,(R Z6168 u64 64),Z1988,Z1988⟩,⟨Z2667,Z7430,Z2667,Z2667⟩⟩,⟨⟨(R Z586 u16 16),Z3686,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1403 91),Z5262,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2833 87),(R (R Z7656 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3042 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z925,Z4231,Z925,Z925⟩,⟨Z1656,Z5713,Z1656,Z1656⟩,⟨Z2329,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3305,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z4947,Z1042,Z1042⟩,⟨Z1869,Z5818,Z1869,Z1869⟩,⟨(R u49 Z2523 49),(R Z7339 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3519,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R Z5157 u78 78),Z1279,Z1279⟩,⟨Z2032,(R Z6276 u16 16),Z2032,Z2032⟩,⟨(R u113 Z2712 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨(R u91 Z1441 91),(R (R Z5304 u60 60) u124 124),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2205,Z6788,Z2205,Z2205⟩,⟨(R Z2865 u64 64),Z7693,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3150 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),(R (R Z4543 u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5744 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3326,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R u22 Z1117 22) u30 30),Z5017,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R u109 Z1918 109),(R (R Z5854 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2556 113),(R Z7374 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3583,Z478,Z478⟩,⟨Z1316,(R Z5174 u78 78),Z1316,Z1316⟩,⟨Z2060,(R (R Z6416 u30 30) u94 94),Z2060,Z2060⟩,⟨Z2762,(R (R Z7535 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u109 Z660 109),Z3797,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,Z5373,Z1503,Z1503⟩,⟨(R u107 Z2227 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,(R (R Z7771 u30 30) u94 94),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3201,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R (R Z4684 u60 60) u124 124),Z998,Z998⟩,⟨Z1775,Z5768,Z1775,Z1775⟩,⟨Z2478,Z7255,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z333 72),Z3390,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u87 Z1188 87),Z5056,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1965,Z5992,Z1965,Z1965⟩,⟨Z2626,Z7401,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z516 43),Z3632,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1349,(R Z5192 u78 78),Z1349,Z1349⟩,⟨(R u72 Z2085 72),(R (R Z6574 u30 30) u94 94),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2809 u23 23),(R (R Z7603 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z752,Z3852,Z752,Z752⟩,⟨Z1582,(R (R Z5400 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u43 Z2246 43),Z6934,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2937 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2992,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4112 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5638,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2314 109),(R (R Z7001 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3258,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1027,(R Z4920 u78 78),Z1027,Z1027⟩,⟨Z1849,(R (R Z5793 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R Z7305 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3488,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u87 Z1234 87),(R Z5126 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1992,(R (R Z6200 u30 30) u94 94),Z1992,Z1992⟩,⟨(R Z2676 u124 124),(R (R Z7435 u30 30) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z3696,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1410 91),Z5270,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2171,(R (R Z6722 u30 30) u94 94),Z2171,Z2171⟩,⟨Z2843,Z7661,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3108 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z932 u86 86),(R (R Z4244 u60 60) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1660,Z5718,Z1660,Z1660⟩,⟨(R u45 Z2333 45),(R (R Z7109 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3312 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1088,Z4983,Z1088,Z1088⟩,⟨Z1877,(R (R Z5829 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u49 Z2528 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3533,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1284 91),(R Z5161 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2043,(R (R Z6292 u16 16) u64 64),Z2043,Z2043⟩,⟨(R u113 Z2719 113),Z7474,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z616,Z3761,Z616,Z616⟩,⟨(R u91 Z1447 91),(R (R Z5310 u60 60) u124 124),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u43 Z2212 43),Z6796,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3163,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4592,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1731,Z5748,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7216,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u87 Z1176 87),(R (R Z5026 u60 60) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1931 109),(R (R Z5860 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2577 49),(R Z7380 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z489,Z3591,Z489,Z489⟩,⟨Z1323,(R Z5178 u78 78),Z1323,Z1323⟩,⟨(R Z2072 u8 8),Z6456,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2772,Z7570,Z2772,Z2772⟩⟩,⟨⟨Z676,Z3818,Z676,Z676⟩,⟨Z1507,Z5377,Z1507,Z1507⟩,⟨(R u107 Z2232 107),(R Z6882 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2887,(R (R Z7776 u30 30) u94 94),Z2887,Z2887⟩⟩⟩,⟨⟨⟨Z150,(R Z3208 u94 94),Z150,Z150⟩,⟨Z1002,(R (R Z4700 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1779,Z5772,Z1779,Z1779⟩,⟨Z2482,(R (R Z7260 u30 30) u94 94),Z2482,Z2482⟩⟩,⟨⟨(R u87 Z346 87),Z3418,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),(R Z5067 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1972,Z6044,Z1972,Z1972⟩,⟨Z2644,Z7407,Z2644,Z2644⟩⟩,⟨⟨(R u43 Z530 43),Z3639,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1356 u94 94),Z5199,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2089,(R (R Z6580 u30 30) u94 94),Z2089,Z2089⟩,⟨Z2815,(R (R Z7634 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z774,Z3868,Z774,Z774⟩,⟨(R u91 Z1599 91),(R (R Z5409 u60 60) u124 124),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2269 107),Z6947,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2953,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2996 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4170 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,Z5646,Z1625,Z1625⟩,⟨(R u109 Z2320 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3263,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1031,(R (R Z4934 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1856,Z5803,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z7317 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z399 72),Z3496,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u72 Z1244 72),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1996,(R Z6244 u16 16),Z1996,Z1996⟩,⟨(R Z2680 u124 124),Z7451,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z602,Z3712,Z602,Z602⟩,⟨Z1424,(R (R Z5282 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2178,(R Z6767 u16 16),Z2178,Z2178⟩,⟨Z2850,Z7675,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3121 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4304 u60 60) u124 124),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1670,(R (R Z5729 u60 60) u124 124),Z1670,Z1670⟩,⟨(R u45 Z2337 45),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3316 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1099 22),Z4990,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1885,(R (R Z5836 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2532 49),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3553,Z459,Z459⟩,⟨(R u91 Z1293 91),(R Z5165 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2048,(R (R Z6314 u30 30) u94 94),Z2048,Z2048⟩,⟨Z2731,Z7506,Z2731,Z2731⟩⟩,⟨⟨(R u45 Z625 45),Z3765,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1456,Z5347,Z1456,Z1456⟩,⟨(R u43 Z2217 43),(R (R Z6809 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2875,(R (R Z7737 u30 30) u94 94),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3182 u30 30) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R Z4640 u60 60) u124 124),Z990,Z990⟩,⟨Z1755,Z5754,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7227,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3359,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1180 87),(R (R Z5044 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1947,(R (R Z5866 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u113 Z2602 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,⟨Z1335,(R Z5183 u78 78),Z1335,Z1335⟩,⟨Z2077,Z6469,Z2077,Z2077⟩,⟨(R Z2782 u86 86),Z7586,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z3826,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1514 u94 94),Z5385,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2237 107),Z6907,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,(R (R Z7782 u30 30) u94 94),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3226,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1006,(R (R Z4725 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1784,Z5779,Z1784,Z1784⟩,⟨Z2486,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2486,Z2486⟩⟩,⟨⟨(R u72 Z383 72),Z3439,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u87 Z1197 87),(R Z5078 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1979,Z6056,Z1979,Z1979⟩,⟨Z2651,Z7415,Z2651,Z2651⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3654,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1388 91),Z5207,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u72 Z2093 72),(R (R Z6592 u30 30) u94 94),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u87 Z2820 87),Z7646,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z809,Z3876,Z809,Z809⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5605 u60 60) u124 124),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u107 Z2275 107),(R (R Z6962 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2965,(R Z7807 u64 64),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u43 Z3016 43),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z895 22),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5651 u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),Z7017,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z194,Z3298,Z194,Z194⟩,⟨Z1037,Z4942,Z1037,Z1037⟩,⟨Z1863,(R (R Z5808 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2519 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z403 72),Z3503,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1254,(R Z5151 u78 78),Z1254,Z1254⟩,⟨Z2017,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2017,Z2017⟩,⟨(R u49 Z2688 49),(R (R Z7455 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z608,Z3733,Z608,Z608⟩,⟨(R Z1434 u27 27),Z5298,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨Z2201,(R (R Z6778 u16 16) u64 64),Z2201,Z2201⟩,⟨Z2859,(R Z7681 u64 64),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3141 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z4459 u60 60) u124 124),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R Z1674 u94 94),Z5736,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 Z2357 109),(R Z7182 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u22 Z257 22),Z3322,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u22 Z1107 22),Z5012,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1889,(R (R Z5844 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2552 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z471,Z3566,Z471,Z471⟩,⟨Z1309,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1309,Z1309⟩,⟨Z2052,(R (R Z6368 u30 30) u94 94),Z2052,Z2052⟩,⟨(R u22 Z2749 22),(R (R Z7522 u30 30) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u45 Z633 45),Z3774,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1480,Z5366,Z1480,Z1480⟩,⟨(R u43 Z2223 43),(R Z6828 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,Z7755,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3186,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z994,Z4679,Z994,Z994⟩,⟨Z1770,Z5761,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z7236,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3382,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1184 87),(R (R Z5051 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1956,(R (R Z5870 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2613 113),(R Z7392 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3617,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1342,Z1342⟩,⟨Z2081,(R (R Z6536 u30 30) u94 94),Z2081,Z2081⟩,⟨(R Z2786 u86 86),(R (R Z7598 u30 30) u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R Z746 u16 16),Z3831,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1518,Z5393,Z1518,Z1518⟩,⟨(R u107 Z2241 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3236 u64 64),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1016,Z4732,Z1016,Z1016⟩,⟨(R u107 Z1815 107),(R (R Z5783 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),(R Z7293 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z387 72),Z3455,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1201,(R Z5083 u78 78),Z1201,Z1201⟩,⟨Z1984,Z6112,Z1984,Z1984⟩,⟨Z2660,Z7426,Z2660,Z2660⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z3677,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1392 91),(R (R Z5244 u60 60) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2828 87),(R (R Z7652 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z813,Z3881,Z813,Z813⟩,⟨(R u87 Z1607 87),(R (R Z5614 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2299 45),Z6977,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2971,Z7833,Z2971,Z2971⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2989,Z7843,(R u1 Z5 1)⟩,⟨(R Z826 u78 78),(R (R Z4109 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1612 87),Z5631,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2311 45),Z6990,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z176,Z3246,Z176,Z176⟩,⟨Z1023,(R Z4912 u78 78),Z1023,Z1023⟩,⟨(R u107 Z1830 107),Z5789,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),(R Z7301 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3463,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5122 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1989,(R Z6170 u16 16),Z1989,Z1989⟩,⟨Z2670,Z7431,Z2670,Z2670⟩⟩,⟨⟨(R Z587 u16 16),Z3690,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1407 91),(R (R Z5265 u60 60) u124 124),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2834,(R (R Z7657 u30 30) u94 94),Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z35,(R u107 (R u91 Z3044 91) 107),Z35,Z35⟩,⟨Z929,(R (R Z4241 u60 60) u124 124),Z929,Z929⟩,⟨Z1657,(R (R Z5714 u60 60) u124 124),Z1657,Z1657⟩,⟨(R u45 Z2330 45),(R (R Z7073 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3306,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1068 u23 23),(R (R Z4949 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1874,Z5819,Z1874,Z1874⟩,⟨(R u49 Z2524 49),(R Z7340 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z429,Z3521,Z429,Z429⟩,⟨(R Z1280 u27 27),(R Z5158 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2035,(R Z6280 u16 16),Z2035,Z2035⟩,⟨(R u113 Z2713 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z613,Z3758,Z613,Z613⟩,⟨(R u91 Z1442 91),Z5306,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2206,Z6789,Z2206,Z2206⟩,⟨(R Z2866 u64 64),(R (R Z7697 u30 30) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3151 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),(R (R Z4544 u60 60) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5745,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7195,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3328,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z5018 u60 60) u124 124),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R u109 Z1924 109),Z5856,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2557 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z480,Z3585,Z480,Z480⟩,⟨Z1317,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2061,Z6428,Z2061,Z2061⟩,⟨Z2763,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u109 Z663 109),Z3799,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1504,Z5374,Z1504,Z1504⟩,⟨(R u107 Z2228 107),(R (R Z6851 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,(R (R Z7772 u30 30) u94 94),Z2884,Z2884⟩⟩⟩,⟨⟨⟨Z139,Z3205,Z139,Z139⟩,⟨Z999,(R (R Z4697 u60 60) u124 124),Z999,Z999⟩,⟨Z1776,Z5769,Z1776,Z1776⟩,⟨Z2479,(R (R Z7257 u30 30) u94 94),Z2479,Z2479⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3401,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 Z1189 87),(R Z5060 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1967,(R (R Z5996 u30 30) u94 94),Z1967,Z1967⟩,⟨Z2628,(R (R Z7402 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z519 43),Z3633,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1353,Z5195,Z1353,Z1353⟩,⟨Z2086,(R (R Z6576 u30 30) u94 94),Z2086,Z2086⟩,⟨(R Z2810 u23 23),(R (R (R Z7604 u30 30) u64 64) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z753,Z3854,Z753,Z753⟩,⟨Z1588,Z5402,Z1588,Z1588⟩,⟨(R u43 Z2247 43),(R (R Z6937 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R (R Z7792 u30 30) u94 94),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2993 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4124 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z5640 u60 60) u124 124),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2315 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3260,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1028,Z4924,Z1028,Z1028⟩,⟨Z1850,Z5796,Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z396 72),Z3489,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5138 u78 78),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z1993,(R Z6232 u64 64),Z1993,Z1993⟩,⟨Z2677,(R (R Z7444 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z596,Z3707,Z596,Z596⟩,⟨(R u91 Z1411 91),Z5271,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2175,Z6726,Z2175,Z2175⟩,⟨Z2844,Z7663,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z3111 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,Z4274,Z933,Z933⟩,⟨Z1661,Z5720,Z1661,Z1661⟩,⟨(R u45 Z2334 45),(R (R Z7139 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3313 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1093 u86 86),Z4986,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1879,Z5830,Z1879,Z1879⟩,⟨(R u49 Z2529 49),(R Z7357 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3545,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1286,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1286,Z1286⟩,⟨Z2044,Z6300,Z2044,Z2044⟩,⟨(R u113 Z2720 113),Z7475,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z617,Z3762,Z617,Z617⟩,⟨Z1450,(R (R Z5311 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u43 Z2213 43),(R (R Z6797 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,(R (R Z7733 u30 30) u94 94),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3179 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z981 87),Z4596,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1742,(R (R Z5750 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7217,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z318,Z3352,Z318,Z318⟩,⟨(R u87 Z1177 87),(R (R Z5033 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1939,(R (R Z5861 u60 60) u124 124),Z1939,Z1939⟩,⟨(R u49 Z2578 49),(R Z7383 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z495,Z3595,Z495,Z495⟩,⟨Z1327,(R Z5179 u78 78),Z1327,Z1327⟩,⟨(R Z2073 u8 8),(R (R Z6457 u30 30) u94 94),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2774,Z7574,Z2774,Z2774⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z3823,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1509,Z5378,Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,(R (R Z7777 u30 30) u94 94),Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z155,(R Z3209 u94 94),Z155,Z155⟩,⟨Z1003,(R (R Z4712 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1780,Z5773,Z1780,Z1780⟩,⟨Z2483,(R (R Z7261 u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨(R u72 Z380 72),Z3432,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u87 Z1193 87),(R Z5068 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1973,Z6052,Z1973,Z1973⟩,⟨Z2647,(R Z7410 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u107 Z542 107),Z3641,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1358 u94 94),Z5201,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u72 Z2090 72),(R (R Z6584 u30 30) u94 94),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u87 Z2817 87),Z7641,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z775,Z3873,Z775,Z775⟩,⟨(R u87 Z1600 87),(R (R Z5412 u60 60) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2270 107),(R (R Z6950 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2956,(R (R (R Z7796 u30 30) u64 64) u94 94),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2997,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4172 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1630,(R (R Z5647 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u109 Z2321 109),(R (R Z7006 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3292,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨Z1858,(R (R Z5804 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z400 72),Z3498,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1245,(R Z5148 u78 78),Z1245,Z1245⟩,⟨Z2000,(R Z6245 u16 16),Z2000,Z2000⟩,⟨Z2681,(R Z7452 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z603,Z3713,Z603,Z603⟩,⟨Z1425,(R (R Z5289 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2180,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2180,Z2180⟩,⟨Z2852,(R Z7677 u64 64),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3134 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4452,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1671,Z5733,Z1671,Z1671⟩,⟨(R u45 Z2338 45),(R Z7173 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3317,Z244,Z244⟩,⟨(R u22 Z1101 22),Z5002,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1886,Z5839,Z1886,Z1886⟩,⟨(R u113 Z2549 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z460,Z3555,Z460,Z460⟩,⟨(R u91 Z1296 91),(R Z5166 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2049,(R (R Z6316 u30 30) u94 94),Z2049,Z2049⟩,⟨Z2734,Z7507,Z2734,Z2734⟩⟩,⟨⟨(R u45 Z627 45),Z3767,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1465 u124 124),Z5348,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u43 Z2218 43),Z6819,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2876,(R (R Z7739 u30 30) u94 94),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3183 u30 30),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R (R Z4662 u60 60) u124 124),Z991,Z991⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨Z2435,Z7228,Z2435,Z2435⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3372,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1181 87),Z5045,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1950,(R (R Z5867 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2603 113),(R Z7388 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z3614,Z505,Z505⟩,⟨Z1336,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1336,Z1336⟩,⟨Z2078,Z6476,Z2078,Z2078⟩,⟨(R Z2783 u86 86),(R (R Z7588 u30 30) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z696 u30 30),Z3827,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1515 u94 94),Z5386,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6908 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,(R (R Z7783 u30 30) u94 94),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3232 u64 64),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1007,(R (R Z4726 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u43 Z1789 43),(R (R Z5780 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),Z7272,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z384 72),Z3451,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u87 Z1198 87),(R Z5079 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1981,(R (R Z6066 u30 30) u94 94),Z1981,Z1981⟩,⟨(R Z2652 u60 60),Z7419,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z551 107),Z3671,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1389 91),Z5239,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u72 Z2094 72),(R (R Z6594 u30 30) u94 94),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2821,Z7647,Z2821,Z2821⟩⟩,⟨⟨Z810,Z3878,Z810,Z810⟩,⟨(R u91 Z1604 91),Z5606,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u107 Z2277 107),Z6967,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2968 u60 60),(R Z7816 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3021 u27 27) u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R (R (R Z4180 u60 60) u78 78) u124 124),Z907,Z907⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5652,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2326 109),(R Z7026 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3299,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,Z4943,Z1038,Z1038⟩,⟨Z1864,(R (R Z5811 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2520 113),(R Z7335 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u72 Z404 72),Z3505,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R Z1275 u27 27),(R Z5153 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2018,(R (R (R Z6259 u16 16) u30 30) u94 94),Z2018,Z2018⟩,⟨(R u49 Z2694 49),(R (R Z7456 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,⟨(R (R Z1435 u27 27) u60 60),Z5299,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨Z2202,Z6779,Z2202,Z2202⟩,⟨(R Z2861 u64 64),Z7682,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3143 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z4460 u60 60) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R Z1675 u94 94),Z5738,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u109 Z2358 109),(R Z7183 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u22 Z264 22),Z3323,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1108 22),Z5013,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1890,(R (R Z5847 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2553 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3569,Z472,Z472⟩,⟨Z1310,(R Z5170 u78 78),Z1310,Z1310⟩,⟨Z2054,(R Z6400 u64 64),Z2054,Z2054⟩,⟨(R u22 Z2750 22),Z7526,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u45 Z634 45),Z3793,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),(R (R Z5370 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2224 43),(R (R Z6839 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,Z7759,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3189,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z4681 u60 60) u124 124),Z995,Z995⟩,⟨Z1771,Z5764,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7237 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z330 72),Z3384,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u87 Z1185 87),Z5052,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1959,(R (R Z5872 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2614 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3618,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1343,(R Z5188 u78 78),Z1343,Z1343⟩,⟨(R u72 Z2082 72),Z6552,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2787,(R (R Z7599 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),Z3842,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (R Z5394 u60 60) u124 124),Z1572,Z1572⟩,⟨Z2242,(R Z6928 u16 16),Z2242,Z2242⟩,⟨(R u113 Z2924 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3238,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1017,(R Z4904 u78 78),Z1017,Z1017⟩,⟨(R u107 Z1818 107),Z5784,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2496 49),(R Z7295 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z388 72),Z3456,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u22 Z1212 22),(R Z5084 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1985,Z6120,Z1985,Z1985⟩,⟨Z2661,Z7427,Z2661,Z2661⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z3680,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1394 91),Z5245,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2829 87),(R (R Z7653 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u72 Z820 72),Z3882,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1608,Z5618,Z1608,Z1608⟩,⟨(R u45 Z2300 45),Z6978,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2972 u60 60),Z7834,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2990,(R Z7847 u64 64),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4110 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1613 87),Z5633,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2312 45),(R (R Z6992 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z177,Z3248,Z177,Z177⟩,⟨Z1024,(R Z4913 u78 78),Z1024,Z1024⟩,⟨Z1833,Z5791,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z7302 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z393 72),Z3465,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u87 Z1232 87),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1990,(R Z6172 u16 16),Z1990,Z1990⟩,⟨Z2673,(R Z7433 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z588 u16 16),Z3691,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1408 91),Z5266,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2155,Z6717,Z2155,Z2155⟩,⟨Z2840,(R (R Z7658 u30 30) u94 94),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 (R u91 Z3045 91) 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u86 86),(R (R Z4242 u60 60) u124 124),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1658,Z5715,Z1658,Z1658⟩,⟨(R u45 Z2331 45),Z7078,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3310,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1082 87),Z4981,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,(R (R Z5825 u60 60) u124 124),Z1875,Z1875⟩,⟨(R u49 Z2525 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3524,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1281 91),(R Z5159 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2038,(R Z6284 u16 16),Z2038,Z2038⟩,⟨(R u113 Z2714 113),Z7464,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z614,Z3759,Z614,Z614⟩,⟨(R u91 Z1444 91),(R (R Z5307 u60 60) u124 124),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u43 Z2210 43),(R Z6792 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,(R (R Z7701 u30 30) u94 94),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3153,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R (R Z4578 u60 60) u124 124),Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5746,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7198,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3337,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R u22 Z1121 22) u30 30),Z5019,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u109 Z1925 109),(R (R Z5857 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2558 113),(R Z7377 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z483,Z3586,Z483,Z483⟩,⟨Z1321,(R Z5176 u78 78),Z1321,Z1321⟩,⟨Z2063,Z6440,Z2063,Z2063⟩,⟨Z2768,Z7552,Z2768,Z2768⟩⟩,⟨⟨(R u109 Z664 109),Z3800,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1505,Z5375,Z1505,Z1505⟩,⟨(R u107 Z2229 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,(R (R Z7774 u30 30) u94 94),Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z141,(R Z3206 u94 94),Z141,Z141⟩,⟨Z1000,(R (R Z4698 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1777,Z5770,Z1777,Z1777⟩,⟨Z2480,(R (R Z7258 u30 30) u94 94),Z2480,Z2480⟩⟩,⟨⟨(R u72 Z335 72),Z3412,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u87 Z1190 87),(R Z5063 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨Z2635,Z7405,Z2635,Z2635⟩⟩,⟨⟨(R u43 Z521 43),Z3635,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1354 u94 94),Z5197,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2087,(R (R Z6577 u30 30) u94 94),Z2087,Z2087⟩,⟨(R Z2811 u23 23),Z7608,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z772,Z3861,Z772,Z772⟩,⟨(R (R Z1594 u23 23) u27 27),Z5403,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u43 Z2249 43),Z6939,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2946,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2994 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4126 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u91 Z1617 91),(R (R Z5644 u60 60) u124 124),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2316 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z183,Z3261,Z183,Z183⟩,⟨Z1029,Z4927,Z1029,Z1029⟩,⟨Z1852,Z5797,Z1852,Z1852⟩,⟨(R u113 Z2513 113),(R Z7308 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z397 72),Z3491,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u87 Z1236 87),(R Z5142 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1994,(R Z6234 u16 16),Z1994,Z1994⟩,⟨(R Z2678 u124 124),Z7448,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z597,Z3708,Z597,Z597⟩,⟨(R u91 Z1412 91),Z5273,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2176,(R (R Z6755 u30 30) u94 94),Z2176,Z2176⟩,⟨Z2846,Z7673,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3113 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z934 u86 86),(R (R Z4301 u60 60) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1668,Z5721,Z1668,Z1668⟩,⟨(R u45 Z2335 45),(R (R Z7140 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1096 22),(R (R Z4988 u60 60) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1880,(R (R Z5832 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2530 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3547,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,(R Z5163 u78 78),Z1287,Z1287⟩,⟨Z2046,Z6304,Z2046,Z2046⟩,⟨(R u113 Z2725 113),Z7502,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨Z1451,Z5312,Z1451,Z1451⟩,⟨(R u43 Z2214 43),Z6801,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2871,(R (R Z7735 u30 30) u94 94),Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3180 u30 30) u64 64),Z87,Z87⟩,⟨(R u91 Z982 91),(R (R Z4612 u60 60) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1748,(R (R Z5751 u60 60) u124 124),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7218 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3353,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1178 87),(R (R Z5039 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1943,(R (R Z5863 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2579 49),(R Z7384 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z499,Z3609,Z499,Z499⟩,⟨(R Z1330 u30 30),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2074 u8 8),(R (R Z6458 u30 30) u94 94),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2777,Z7578,Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),Z3824,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1510,(R (R Z5379 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2235 107),Z6902,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R (R Z7778 u30 30) u94 94),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z156,(R Z3210 u94 94),Z156,Z156⟩,⟨Z1004,(R (R Z4722 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1781,(R (R Z5776 u60 60) u124 124),Z1781,Z1781⟩,⟨Z2484,(R (R Z7262 u30 30) u94 94),Z2484,Z2484⟩⟩,⟨⟨(R u72 Z381 72),Z3433,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u87 Z1195 87),(R Z5069 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1975,Z6053,Z1975,Z1975⟩,⟨(R Z2649 u60 60),Z7411,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z3652,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1359 u94 94),Z5203,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u72 Z2091 72),(R (R Z6586 u30 30) u94 94),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2818,(R Z7642 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z776,Z3874,Z776,Z776⟩,⟨Z1601,(R (R Z5415 u60 60) u124 124),Z1601,Z1601⟩,⟨(R u107 Z2272 107),Z6954,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2963,Z7803,Z2963,Z2963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2998 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R (R Z4177 u60 60) u78 78) u124 124),Z883,Z883⟩,⟨(R (R Z1646 u16 16) u30 30),Z5648,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2323 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z187,Z3293,Z187,Z187⟩,⟨Z1033,Z4936,Z1033,Z1033⟩,⟨Z1859,Z5805,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z7328 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z401 72),Z3500,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u72 Z1246 72),(R Z5149 u78 78),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2006,(R Z6248 u16 16),Z2006,Z2006⟩,⟨(R u49 Z2682 49),(R (R Z7453 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z604,Z3716,Z604,Z604⟩,⟨Z1427,Z5290,Z1427,Z1427⟩,⟨Z2197,(R Z6774 u16 16),Z2197,Z2197⟩,⟨Z2853,Z7678,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3137 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u23 23),(R (R Z4457 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1672 u94 94),Z5734,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 Z2339 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3319,Z247,Z247⟩,⟨(R u22 Z1102 22),Z5006,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1887,(R (R Z5840 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u113 Z2550 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z466,Z3559,Z466,Z466⟩,⟨Z1305,(R Z5167 u78 78),Z1305,Z1305⟩,⟨Z2050,Z6332,Z2050,Z2050⟩,⟨(R u22 Z2743 22),Z7508,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u45 Z628 45),Z3769,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1466,(R (R Z5349 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2221 43),(R (R Z6820 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2877,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3184 u30 30) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z4664 u60 60) u124 124),Z992,Z992⟩,⟨Z1768,Z5757,Z1768,Z1768⟩,⟨(R Z2456 u64 64),(R (R Z7229 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z326 u23 23),Z3373,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1182 87),(R (R Z5048 u60 60) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1953,Z5868,Z1953,Z1953⟩,⟨(R u113 Z2604 113),(R Z7389 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3615,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1337,(R Z5185 u78 78),Z1337,Z1337⟩,⟨(R u72 Z2079 72),(R Z6532 u64 64),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R Z2784 u86 86),Z7595,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z3829,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1516 u94 94),(R (R Z5387 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2239 107),Z6910,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,(R (R Z7784 u30 30) u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3234 u64 64),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1008,(R (R Z4727 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u43 Z1801 43),Z5781,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2491 49),Z7280,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3452,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u87 Z1199 87),(R Z5080 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1982,(R (R Z6068 u30 30) u94 94),Z1982,Z1982⟩,⟨(R Z2653 u60 60),Z7424,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z3672,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1390 91),Z5240,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u72 Z2095 72),(R (R Z6596 u30 30) u94 94),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u87 Z2822 87),Z7648,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u72 Z811 72),Z3879,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1605 91),Z5611,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R Z2294 u124 124),(R (R Z6973 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z2969 u60 60),(R Z7822 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u107 Z3037 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,(R Z4184 u78 78),Z923,Z923⟩,⟨(R (R Z1650 u16 16) u64 64),Z5710,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2327 109),Z7032,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3300,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1040,Z4944,Z1040,Z1040⟩,⟨Z1866,(R (R Z5814 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R Z7337 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z405 72),Z3506,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R Z1276 u27 27),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2020,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2020,Z2020⟩,⟨(R u49 Z2700 49),(R (R Z7457 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5300 u60 60) u124 124),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2203,Z6781,Z2203,Z2203⟩,⟨(R Z2862 u64 64),(R Z7686 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3145 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z968 87),(R (R Z4541 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1676,(R (R Z5740 u60 60) u124 124),Z1676,Z1676⟩,⟨(R u109 Z2360 109),(R Z7185 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u22 Z267 22),Z3324,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1111 22),Z5014,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u45 Z1892 45),(R (R Z5850 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3581,Z475,Z475⟩,⟨Z1311,(R Z5171 u78 78),Z1311,Z1311⟩,⟨Z2055,Z6404,Z2055,Z2055⟩,⟨(R u22 Z2754 22),(R (R Z7533 u30 30) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u109 Z657 109),Z3794,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1490 u30 30),Z5371,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2225 43),Z6843,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2881,Z7761,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3195,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,(R (R Z4682 u60 60) u124 124),Z996,Z996⟩,⟨Z1772,(R (R Z5765 u60 60) u124 124),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7239 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z331 72),Z3385,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 Z1186 87),(R (R Z5054 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1962,Z5972,Z1962,Z1962⟩,⟨(R u113 Z2616 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3619,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1347,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1347,Z1347⟩,⟨Z2083,(R (R Z6572 u30 30) u94 94),Z2083,Z2083⟩,⟨Z2795,(R (R Z7600 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R Z748 u16 16),Z3843,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,Z5398,Z1575,Z1575⟩,⟨(R u43 Z2243 43),(R (R Z6931 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3239,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1018,(R Z4905 u78 78),Z1018,Z1018⟩,⟨(R u107 Z1819 107),Z5785,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),(R Z7297 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3458,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u22 Z1214 22),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1986,Z6124,Z1986,Z1986⟩,⟨Z2664,Z7428,Z2664,Z2664⟩⟩,⟨⟨Z565,Z3682,Z565,Z565⟩,⟨(R u91 Z1395 91),Z5246,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2831 87),(R (R Z7654 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z821 72),Z3884,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5620,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2301 45),(R Z6981 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,(R Z7836 u64 64),Z2978,Z2978⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43993 ok43993)
