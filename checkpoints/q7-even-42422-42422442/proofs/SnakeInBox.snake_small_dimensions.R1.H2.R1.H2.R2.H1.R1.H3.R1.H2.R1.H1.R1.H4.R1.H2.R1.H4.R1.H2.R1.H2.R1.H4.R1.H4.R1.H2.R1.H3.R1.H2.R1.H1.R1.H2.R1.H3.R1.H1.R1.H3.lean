import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086752784) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 112160789856286) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 747685508469276684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726059)) (node (node (lf 10268778629) (lf 123158389325888) (lf 10268778629) (lf 10268778629)) (node (lf 99517816152213) (lf 9150422829054728552500) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 8560136005003482988558) (lf 1745107) (lf 1745107)) (lf 7986896951)) (node (node (lf 46732801155093) (lf 15033171984) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 1117005965339246656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 679963) (lf 936856485370658884) (lf 679963) (lf 679963)) (lf 3244301)) (node (node (lf 10551960982613777399822) (lf 98960341893148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 1044951123436044330) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 7674728343549600366652) (lf 1876069) (lf 1876069)) (lf 3408201))) (node (node (node (lf 1335435) (lf 10939105308) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 918833285130780716) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132620) (lf 8781388846397831544844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438094895)) (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (node (lf 3691307031) (lf 123157382692916) (lf 3691307031) (lf 3691307031)) (node (lf 9003002018649834406036) (lf 9002749779680795328532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121131113)) (node (node (lf 954862087250813060) (lf 927825091356901400) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11658630518499585720348) (lf 9372062992111659581512) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 2056347) (lf 6936777502612443775012) (lf 2056347) (lf 2056347)) (lf 3440925)) (node (node (lf 15033704606) (lf 116553870213148) (lf 15033704606) (lf 15033704606)) (node (lf 8412670170696942895236) (lf 7674512142180183867400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933) (lf 3539285))) (node (node (node (lf 9463472261) (lf 954870333990141982) (lf 9463472261) (lf 9463472261)) (node (lf 133603213615283) (lf 15033172012) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532684431) (lf 8781496932788888633356) (lf 131405532684431) (lf 131405532684431)) (lf 1908945)) (node (node (lf 25840603766799) (lf 10603446288) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362526745) (lf 112162400469046) (lf 4362526745) (lf 4362526745)) (node (lf 1728711) (lf 1044925284241702948) (lf 1728711) (lf 1728711)) (lf 2089087)) (node (node (lf 1677910037) (lf 102264782405656) (lf 1677910037) (lf 1677910037)) (node (lf 35738356146207) (lf 9150593983432754987092) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843423) (lf 6936741474914936373286) (lf 1843423) (lf 1843423)) (lf 3162407)) (node (node (lf 15369412773) (lf 16643981340) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 6936723444023752441864) (lf 57730333745221) (lf 57730333745221)) (lf 16040911047) (lf 3178857))) (node (node (node (lf 9597689991) (lf 878304194132918326) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 139646432968750) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 747685508603494414) (lf 53331750363153) (lf 53331750363153)) (lf 136905641320661)) (node (node (lf 1224988445433233416) (lf 1116994970222805008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94902964506261946789871642) (lf 9150512904345811009594) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973286937) (lf 936842191719497770) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 10671579283) (lf 136349643374616) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 90170691575844) (lf 140200551866527) (lf 140200551866527)) (node (lf 942187) (lf 9002857878166480322602) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 1908901) (lf 98966650126366) (lf 1908901) (lf 1908901)) (node (lf 8560262142083443769480) (lf 8560145008904202862600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638241481) (lf 3309941)))) (node (node (node (node (lf 155659) (lf 107212584484888) (lf 155659) (lf 155659)) (node (lf 33538124898317) (lf 113260301500446) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871693) (lf 882793497290637324) (lf 130305886871693) (lf 130305886871693)) (lf 16846250155)) (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 134702859460773) (lf 954862082686713908) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8707800029585975410702) (lf 1744981) (lf 1744981)) (lf 17114800375)) (node (node (lf 83418980840616371454885892) (lf 83567178907672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 14227767360) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1044949473497514064) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408145)) (node (node (lf 88521357582479) (lf 12080021532) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 950367286131720252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8560226102284798001212) (lf 7047258149) (lf 7047258149)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 13086752796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 12214255660) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523139599) (lf 7010528436916257636364) (lf 44535523139599) (lf 44535523139599)) (lf 17114718443)) (node (node (lf 42334217707533) (lf 17047249022) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 7379535399074901999670) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 7010609506107596963860) (lf 729111) (lf 729111)) (lf 136905708437720)) (node (node (lf 3691192343) (lf 810731500105793560) (lf 3691192343) (lf 3691192343)) (node (lf 12685099188) (lf 9150593979034708475980) (lf 12685099188) (lf 12685099188)) (node (lf 6510321693) (lf 7231970443788607258660) (lf 6510321693) (lf 6510321693)) (lf 3359007)) (node (node (lf 352291) (lf 139646432968732) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 801728703729385480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15369543845) (lf 3539287))) (node (node (node (lf 10000375941) (lf 1144003926154002462) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273753084066) (lf 12080021550) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125265038) (lf 8707718963693170966540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 81604190059559036492267526) (lf 136347495284752) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8120705077) (lf 9371873831031705026614) (lf 8120705077) (lf 8120705077)) (node (lf 2023623) (lf 765703206855852070) (lf 2023623) (lf 2023623)) (lf 140204578889967)) (node (node (lf 88520954929301) (lf 954846689523925016) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576148511) (lf 136354475212896) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 7674692302657953431590) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 10847144912193109418018) (lf 86865713922078) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135164195684672269221896) (lf 7674611221371986198536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9076870068535266164902) (lf 3342697))) (node (node (node (lf 11208417415) (lf 1008906383028650038) (lf 11208417415) (lf 11208417415)) (node (lf 4094074901) (lf 1144027563506122798) (lf 4094074901) (lf 4094074901)) (node (lf 123709085573321) (lf 1062937482520002574) (lf 123709085573321) (lf 123709085573321)) (lf 136905641205941)) (node (node (lf 1225023080250834952) (lf 136347495432208) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105016045559987) (lf 136351925076026) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885013) (lf 846774597218435122) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 12550627467) (lf 10603446300) (lf 12550627467) (lf 12550627467)) (node (lf 1144019321196298398) (lf 116009886548010) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925349) (lf 8707800044979138199594) (lf 1925349) (lf 1925349)) (lf 3195197)) (node (node (lf 25841543503883) (lf 100066161770526) (lf 25841543503883) (lf 25841543503883)) (node (lf 13893214411) (lf 8707800026287440527368) (lf 13893214411) (lf 13893214411)) (lf 16712016073) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 900827138058944536) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 136350046027806) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323533) (lf 1098966279404814348) (lf 130306155323533) (lf 130306155323533)) (lf 1639370194860933196)) (node (node (lf 9597722763) (lf 14228414548) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319574692) (lf 9150503893848021368884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762089264516544363790356) (lf 801728704534691860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 99516071190661) (lf 6641539518842936737816) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064504349) (lf 17046683712) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056413) (lf 1099008062188847212) (lf 2056413) (lf 2056413)) (lf 3358995)) (node (node (lf 8191075032088930599054) (lf 1144014369366392860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 720652915320127496) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8781695117560772362300) (lf 7852564549) (lf 7852564549)) (lf 3408207))) (node (node (node (lf 2483101701) (lf 1335324) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 139646432968748) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 8781415867995595816972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718415)) (node (node (lf 81000834017453136196747268) (lf 98959536390160) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107989974220161190) (lf 102266795671606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 581655) (lf 9002947938064399990804) (lf 581655) (lf 581655)) (lf 2056315)) (node (node (lf 12282175639) (lf 8264952076524132401176) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 8781496945983028166692) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 1400995) (lf 1117004865827602460) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 1044923083607834632) (lf 15503843527) (lf 15503843527)) (lf 7047274535) (lf 3375457))) (node (node (node (lf 13221666949) (lf 1335340) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 12214255662) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 8560226075896518934540) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 113259295359110) (lf 12080021520) (lf 113259295359110) (lf 113259295359110)) (node (lf 1405189058061565976) (lf 136351656640566) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 6510288981) (lf 936839992696242214) (lf 6510288981) (lf 6510288981)) (lf 1148555360443547838)) (node (node (lf 7969714099905612644488) (lf 8265042148516679974936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705567) (lf 116009886015530) (lf 69823216705567) (lf 69823216705567)) (node (lf 8302034753247350751392) (lf 6936777505910978658346) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522863)) (node (node (lf 12282290311) (lf 837756396002197534) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 7010609499510527197192) (lf 128107132035269) (lf 128107132035269)) (lf 13282196222757368004680) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 1144021519950659638) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852171285) (lf 16643981358) (lf 7852171285) (lf 7852171285)) (node (lf 14027432137) (lf 6936723447322287325198) (lf 14027432137) (lf 14027432137)) (lf 1117027414004498612)) (node (node (lf 10134659219) (lf 13422362640) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 1008916274136809536) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 1062947379332612146) (lf 15101272217) (lf 15101272217)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 102258474074140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592317) (lf 950352991003951142) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 8707709977384637136946) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 90068884478223274941366282) (lf 9371783745845017919518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197963) (lf 6051171644292049518604) (lf 13893197963) (lf 13893197963)) (lf 1925227) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 4295344172) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 7231862344203410636812) (lf 130306960629901) (lf 130306960629901)) (lf 15906726093)) (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 113261777895476) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 1044923084413141012) (lf 134705007206549) (lf 134705007206549)) (lf 9372063017957968363702)) (node (node (lf 810731505810817156) (lf 10200907800) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738221912093) (lf 116561655005256) (lf 35738221912093) (lf 35738221912093)) (node (lf 2056403) (lf 7231889378995314442276) (lf 2056403) (lf 2056403)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 1144016568389681180) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311429) (lf 720654014831771656) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 7674728344649111994430) (lf 16443580645) (lf 16443580645)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 878301993499017246) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 13690830892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858267791) (lf 7231970430594467725324) (lf 114912858267791) (lf 114912858267791)) (lf 1958121)) (node (node (lf 13691363466) (lf 136347495137296) (lf 13691363466) (lf 13691363466)) (node (lf 9076653868811560468630) (lf 12214337590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 846766900637040676) (lf 1827033) (lf 1827033)) (lf 17114816699)) (node (node (lf 12282224791) (lf 100065759117336) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 123159127523406) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 8707800041680603316260) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 10773348927599370608674) (lf 14227767324) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729259987013) (lf 6936714436824497684488) (lf 57729259987013) (lf 57729259987013)) (lf 6912794663) (lf 3514795))) (node (node (node (lf 1543577607) (lf 1597486) (lf 1543577607) (lf 1543577607)) (node (lf 7852171315) (lf 1144016568389681198) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412305) (lf 9003074034455920082956) (lf 53331750412305) (lf 53331750412305)) (lf 13724918087124272316468)) (node (node (lf 9346855575561) (lf 1008906378532012048) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638710399027) (lf 9150485882748046737466) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 801734202898137130) (lf 6510288969) (lf 6510288969)) (lf 8523817057)) (node (node (lf 972865490711117960) (lf 113259898847256) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216607263) (lf 87970326142988) (lf 69823216607263) (lf 69823216607263)) (node (lf 843877) (lf 7674692304856976687146) (lf 843877) (lf 843877)) (lf 3326259)) (node (node (lf 1368201) (lf 10603577374) (lf 1368201) (lf 1368201)) (node (lf 8560262142083443769540) (lf 8707709954294892953608) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908967) (lf 3482023))) (node (node (node (lf 9740205143286557491204) (lf 109964249595968) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987297813) (lf 7822239241346715402292) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 6936777490517815869454) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 1220629) (lf 1117005965339246608) (lf 1220629) (lf 1220629)) (node (lf 138001528610995) (lf 1117004865827602496) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 1044938478381236284) (lf 761931) (lf 761931)) (lf 3293449)) (node (node (lf 10478164998020038557708) (lf 376860) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 565315) (lf 950362886877184042) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7674701321951836094524) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 102266058326154) (lf 10603724830) (lf 102266058326154) (lf 102266058326154)) (node (lf 59928820162629) (lf 720657313635139596) (lf 59928820162629) (lf 59928820162629)) (lf 7181262891) (lf 10938974224))))) (node (node (node (node (node (lf 155653) (lf 1335312) (lf 155653) (lf 155653)) (node (lf 33538124898341) (lf 9371864810638310735902) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344237589254090412032012) (lf 765699906978791436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846282987)) (node (node (lf 110511187370117) (lf 136352529055808) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702322573477) (lf 102266661453876) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728707) (lf 8707709957593427836942) (lf 1728707) (lf 1728707)) (lf 8523800679)) (node (node (lf 46731190509573) (lf 16643981328) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150619963546) (lf 13825065024) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 1044942876427747396) (lf 1007691) (lf 1007691)) (lf 3293453)) (node (node (lf 10551960982613777367054) (lf 918833285130780700) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 1062965521945559082) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8560172059089269456956) (lf 7315726437) (lf 7315726437)) (lf 3424585))) (node (node (node (lf 1597579) (lf 100066497314844) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 12080021548) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 9002749775282748817420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503584176538450182222)) (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 136351522422836) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 6936741465019331723284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 991337)) (node (node (lf 1237015) (lf 1116976278525034520) (lf 1237015) (lf 1237015)) (node (lf 11658630518499183001628) (lf 139651399532616) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 9224371956932425629850) (lf 8781451909986754379812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693)) (node (node (lf 15033704600) (lf 123151745286172) (lf 15033704600) (lf 15033704600)) (node (lf 8412670172895966150788) (lf 738678308946083848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1008913529518686238) (lf 10000343173) (lf 10000343173)) (node (lf 102816619585683) (lf 16643981356) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 9002857861673805905932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 130857723298000)) (node (node (lf 43432789811215) (lf 1144001175226662928) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705079) (lf 9371864823832450269238) (lf 8120705079) (lf 8120705079)) (node (lf 2023635) (lf 1062939682751217700) (lf 2023635) (lf 2023635)) (lf 8523833455)) (node (node (lf 1677893641) (lf 900803493190172696) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956079) (lf 123159530176596) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 6936777503711955402790) (lf 1827023) (lf 1827023)) (lf 3211559)) (node (node (lf 1026919682161262724) (lf 1144050653250650140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 7674593206973476683784) (lf 57729259970569) (lf 57729259970569)) (lf 16040911015) (lf 3211625))) (node (node (node (lf 13355786375) (lf 900827140072210486) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 13690830894) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 765699907113009166) (lf 114912858317001) (lf 114912858317001)) (lf 136905641320629)) (node (node (lf 10035389073414974177288) (lf 112155286831120) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558541550665770) (lf 113262180548666) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901657) (lf 1044928582776586282) (lf 8120901657) (lf 8120901657)) (lf 3187075)) (node (node (lf 10671579275) (lf 139648178307096) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 116009483894820) (lf 140200551833759) (lf 140200551833759)) (node (lf 942147) (lf 8707718980185845383210) (lf 942147) (lf 942147)) (lf 3391803)) (node (node (lf 1908873) (lf 6863008537417445982238) (lf 1908873) (lf 1908873)) (node (lf 8560262142083443753096) (lf 7674728314962298044424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1908965) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878288798956634136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 9371873817837565493278) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 936836692819181580) (lf 130306155323589) (lf 130306155323589)) (lf 15772246187)) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 12080119860) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 738678309751390228) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 83418980840616371656237060) (lf 954846689523630104) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738222026805) (lf 15033172032) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827037) (lf 1098992669026058320) (lf 1827037) (lf 1827037)) (lf 3440913)) (node (node (lf 105014166282391) (lf 837769590141796380) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 1044951124644003900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 8707800054874742849596) (lf 7852630117) (lf 7852630117)) (lf 3457357))) (node (node (node (lf 1089541) (lf 109962102112284) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 102258876825644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028331806735) (lf 7674611223571009454092) (lf 61028331806735) (lf 61028331806735)) (lf 16040943823)) (node (node (lf 42334217805837) (lf 83567178874896) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 7600896327959819272246) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 8707709960891962720276) (lf 680007) (lf 680007)) (lf 1121531563521933528)) (node (node (lf 3691241495) (lf 7379508360984463310872) (lf 3691241495) (lf 3691241495)) (node (lf 1548474) (lf 123158993305676) (lf 1548474) (lf 1548474)) (node (lf 6241820749) (lf 7674692301558441803812) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 417827) (lf 927851479636181020) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 846764700003172360) (lf 13893181639) (lf 13893181639)) (lf 9003074085041038983332) (lf 3359067))) (node (node (node (lf 11074117765) (lf 1144021518340046878) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 837769590141796398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092016033906830) (lf 7674728317161321299980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 113810124955787) (lf 376848) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120606745) (lf 8265096208204882935862) (lf 8120606745) (lf 8120606745)) (node (lf 1630359) (lf 801732003874881574) (lf 1630359) (lf 1630359)) (lf 140204578889919)) (node (node (lf 88520954912905) (lf 1116976278525181976) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 9372063005305799114848) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 8560136018197622521894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179)) (node (node (lf 10847144907794593103878) (lf 918821190502809630) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 8707628889501600137224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1908841) (lf 3178861))) (node (node (node (lf 13356032135) (lf 1008913531129298998) (lf 13356032135) (lf 13356032135)) (node (lf 7852236853) (lf 14227767342) (lf 7852236853) (lf 7852236853)) (node (lf 14027448521) (lf 6272631653468280750094) (lf 14027448521) (lf 14027448521)) (lf 136905641074869)) (node (node (lf 1204243) (lf 524304) (lf 1204243) (lf 1204243)) (node (lf 105016045559979) (lf 139650460008506) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 882803394237464626) (lf 14564368537) (lf 14564368537)) (lf 3285391)) (node (node (lf 837756402512576650) (lf 3087368220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 950352990869733412) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990885) (lf 8707908131370195288106) (lf 1990885) (lf 1990885)) (lf 3162431)) (node (node (lf 58827026554891) (lf 837756396404949022) (lf 58827026554891) (lf 58827026554891)) (node (lf 15772262603) (lf 8781587002582412951560) (lf 15772262603) (lf 15772262603)) (lf 2040041) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 918841536568459288) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 6272631652368769122316) (lf 130306960629957) (lf 130306960629957)) (lf 1639370194860933164)) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 1098977826827436180) (lf 112162266251316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 846764700808478740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 117108257235077) (lf 6715326495137909162008) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064438813) (lf 112163608428616) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810587) (lf 6936723459416915230756) (lf 1810587) (lf 1810587)) (lf 3178773)) (node (node (lf 8191210140627843104918) (lf 102258876825628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 6936606350433440595976) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 9003056046445689634876) (lf 7852564517) (lf 7852564517)) (lf 3440975))) (node (node (node (lf 4630585349) (lf 548892) (lf 4630585349) (lf 4630585349)) (node (lf 63225610002451) (lf 13422362668) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644900102929432590) (lf 6936777489418304241676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040960233)) (node (node (lf 9463480452) (lf 100059182235664) (lf 9463480452) (lf 9463480452)) (node (lf 1107989974220161174) (lf 918834384642506806) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974871) (lf 747687708834709540) (lf 974871) (lf 974871)) (lf 8523833403)) (node (node (lf 10671546515) (lf 9150395792063801491480) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 116562057658446) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 9002857874867945439268) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 1466531) (lf 13690830876) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 1062937482117349384) (lf 13893165191) (lf 13893165191)) (lf 7449927751) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1597484) (lf 13221798021) (lf 13221798021)) (node (lf 4094074931) (lf 102258876825646) (lf 4094074931) (lf 4094074931)) (node (lf 44535523155985) (lf 8707800028486463782924) (lf 44535523155985) (lf 44535523155985)) (lf 2007157)) (node (node (lf 113260302033034) (lf 1144013269854748688) (lf 113260302033034) (lf 113260302033034)) (node (lf 1405189058732671000) (lf 139650191573046) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 5973385289) (lf 1044926383753330726) (lf 5973385289) (lf 5973385289)) (lf 1148555359906676926)) (node (node (lf 972865490711134356) (lf 9150485864056349065240) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638307647519) (lf 950352988990685192) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764448) (lf 7231925411090868355114) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162419)) (node (node (lf 15503646887) (lf 86865713938462) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 7231970428395444469768) (lf 114912455598217) (lf 114912455598217)) (lf 1621361843598311496) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 107214866481210) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538661720085) (lf 17046683694) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206733) (lf 6936741461720796839950) (lf 15101206733) (lf 15101206733)) (lf 1117027414004367540)) (node (node (lf 10403094675) (lf 1117004865827602448) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 13422362688) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 855787294031331388) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 4295344156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592317) (lf 950362886608748582) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 8781496953679609561138) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 90068884532266470469812234) (lf 918821190502973470) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 6936615359831718608908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976939) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 112155286683692) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 7674584201973245181964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906676941)) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 4228309043) (lf 9150539922645040398388) (lf 4228309043) (lf 4228309043)) (node (lf 134704470204565) (lf 1062937482922655764) (lf 134704470204565) (lf 134704470204565)) (lf 2039929)) (node (node (lf 954846693886673028) (lf 810731499300438040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661785629) (lf 9371900862525073948744) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728667) (lf 7674611236765148987428) (lf 1728667) (lf 1728667)) (lf 3424537)) (node (node (lf 123705863954585) (lf 109955995140124) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 6936615357632695353352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 8560172060188781084734) (lf 15638241477) (lf 15638241477)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 89620801388574) (lf 2483200005) (lf 2483200005)) (node (lf 102816619602099) (lf 1144026463994478636) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 7674692288364302270476) (lf 131405666967695) (lf 131405666967695)) (lf 1958097)) (node (node (lf 112159649513604) (lf 229392) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362526773) (lf 1144014369366474806) (lf 4362526773) (lf 4362526773)) (node (lf 1777863) (lf 855774099891798052) (lf 1777863) (lf 1777863)) (lf 16846315707)) (node (node (lf 12282159239) (lf 9371765728147973521432) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211759) (lf 136353267253326) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 8707908128071660404772) (lf 778319) (lf 778319)) (lf 3260709)) (node (node (lf 10773348923200854310916) (lf 1117015860944044060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 7231862342004387381256) (lf 44535120453641) (lf 44535120453641)) (lf 16040927463) (lf 3539297))) (node (node (node (lf 2617319431) (lf 1116999922052169780) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834789) (lf 113254932676654) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 720657313769357326) (lf 53331750395977) (lf 53331750395977)) (lf 112434528969722038816768052)) (node (node (lf 44531361898509) (lf 1116992771199516688) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638710399019) (lf 109963645616186) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 846770199171924010) (lf 8120967257) (lf 8120967257)) (lf 8523817025)) (node (node (lf 2080612379) (lf 8265096191712208519192) (lf 2080612379) (lf 2080612379)) (node (lf 96114251527134608856891422) (lf 950352989259120652) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 876645) (lf 8560136020396645777450) (lf 876645) (lf 876645)) (lf 3178809)) (node (node (lf 1908903) (lf 1144001175226794014) (lf 1908903) (lf 1908903)) (node (lf 7969930299079227113608) (lf 8781496930589865377800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835915977) (lf 3178869))) (node (node (node (lf 9740205143287027277830) (lf 112163272884288) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915996995749) (lf 8264961099116549947444) (lf 103915996995749) (lf 103915996995749)) (node (lf 696403) (lf 7010609502809062080526) (lf 696403) (lf 696403)) (lf 8523817079)) (node (node (lf 46730922074131) (lf 13825064976) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911211163) (lf 13690830912) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 1062952876890751036) (lf 761883) (lf 761883)) (lf 3326217)) (node (node (lf 1302559) (lf 139646432821276) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 950363986388828202) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 8560145037491505184828) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 128655344099490) (lf 1144001175226941470) (lf 128655344099490) (lf 128655344099490)) (node (lf 44535388872717) (lf 6936642381429482881036) (lf 44535388872717) (lf 44535388872717)) (lf 16040960235) (lf 13086457872))))) (node (node (node (node (node (lf 90119) (lf 1597456) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 8265069173412979130398) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 801728703997820940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819)) (node (node (lf 13490135177) (lf 1335360) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573461) (lf 900818886352961588) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 8781496933888400261134) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 46732801187861) (lf 1144050653250650128) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 1144027563506122816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 1062957274937262148) (lf 614427) (lf 614427)) (lf 3293455)) (node (node (lf 86441664369572064459407374) (lf 927840484519739420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 1071972721200316458) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 8707746011679214305340) (lf 7852597349) (lf 7852597349)) (lf 3457353))) (node (node (node (lf 1335443) (lf 107214597963804) (lf 1335443) (lf 1335443)) (node (lf 61027123585063) (lf 100059853537324) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898083468) (lf 6936723446222775697420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503584176538450182190)) (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642841239) (lf 139650057355316) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 6936777493816350752788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933528)) (node (node (lf 1677910035) (lf 10200924184) (lf 1677910035) (lf 1677910035)) (node (lf 12685099188) (lf 113263388508236) (lf 12685099188) (lf 12685099188)) (node (lf 6510321749) (lf 9002812838871671652388) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 303139) (lf 136347495432220) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 747685508200841224) (lf 1630279) (lf 1630279)) (lf 16443547845) (lf 3424599))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (node (lf 133603213631667) (lf 17046683692) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 7231979437793722482700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1990771)) (node (node (lf 43433863553039) (lf 360464) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120623129) (lf 9150512902146787754038) (lf 8120623129) (lf 8120623129)) (node (lf 1728663) (lf 1071946882005975076) (lf 1728663) (lf 1728663)) (lf 8523735103)) (node (node (lf 5972893717) (lf 918817891968090136) (lf 5972893717) (lf 5972893717)) (node (lf 69823350956063) (lf 136353669906516) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 7010609516003201613862) (lf 2089183) (lf 2089183)) (lf 3309863)) (node (node (lf 1368103) (lf 17046683676) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 6936741458422261956616) (lf 57729796874249) (lf 57729796874249)) (lf 16577781927) (lf 3260777))) (node (node (node (lf 11208351879) (lf 918841538581725238) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 1117005965339246638) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573325) (lf 846764700405825550) (lf 123709085573325) (lf 123709085573325)) (lf 134706483601589)) (node (node (lf 1225023080250851340) (lf 113254932676624) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 94905178124558541550665754) (lf 116560715481146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 1062942981286101034) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 12550660251) (lf 810734797835190300) (lf 12550660251) (lf 12550660251)) (node (lf 105015844192414) (lf 90170691674148) (lf 105015844192414) (lf 105015844192414)) (node (lf 106994141370981130044981282) (lf 8560172049193664806954) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)) (node (node (lf 127554490237064) (lf 819741997895434270) (lf 127554490237064) (lf 127554490237064)) (node (lf 1663051) (lf 8707745983091911983112) (lf 1663051) (lf 1663051)) (lf 136904835899593) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 89620398735384) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 116558836432926) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 1044923083876270092) (lf 114912724033677) (lf 114912724033677)) (lf 9224444023324234301610)) (node (node (lf 2885787659) (lf 13825761358) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 9150485879449511854132) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 747685509006147604) (lf 64327135043605) (lf 64327135043605)) (lf 16712130743)) (node (node (lf 99516071190675) (lf 10200776728) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026797) (lf 16643981376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 1062977066146562152) (lf 1810643) (lf 1810643)) (lf 3457297)) (node (node (lf 105014166282383) (lf 100059853537308) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943859833552900) (lf 1062965523153518652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8781587031169715273788) (lf 7315693637) (lf 7315693637)) (lf 3539277))) (node (node (node (lf 872488965) (lf 113260637044764) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 112155286831148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465414) (lf 8560054939110678544396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718439)) (node (node (lf 81000833945388945089052676) (lf 10200743952) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 9002857866071852417044) (lf 679959) (lf 679959)) (lf 136905708339416)) (node (node (lf 10268893331) (lf 7600869289869380583448) (lf 10268893331) (lf 10268893331)) (node (lf 12685099188) (lf 136353133035596) (lf 12685099188) (lf 12685099188)) (node (lf 6241820701) (lf 8560136017098110894116) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 1351843) (lf 13422362652) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 882793497022201864) (lf 15503794375) (lf 15503794375)) (lf 1892455) (lf 3391835))) (node (node (node (lf 13221601413) (lf 13086752812) (lf 13221601413) (lf 13221601413)) (node (lf 8929061900174174208146) (lf 100059853537326) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1712209) (lf 8560172032700990390284) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 113810124955783) (lf 98960341893136) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120705049) (lf 116560447045686) (lf 8120705049) (lf 8120705049)) (node (lf 2023575) (lf 846768000148668454) (lf 2023575) (lf 2023575)) (lf 140204578824383)) (node (node (lf 119307280490633) (lf 10201071640) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576082975) (lf 139653010145376) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709622460577) (lf 8707709970787567370278) (lf 123709622460577) (lf 123709622460577)) (lf 3244331)) (node (node (lf 10847144912192639614982) (lf 10603560990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 6936777487219280986120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1621361843598311524) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557072917) (lf 1117015860944044078) (lf 3557072917) (lf 3557072917)) (node (lf 15101206735) (lf 6936714440123032567822) (lf 15101206735) (lf 15101206735)) (lf 134705544077493)) (node (node (lf 3422724115) (lf 139646432968720) (lf 3422724115) (lf 3422724115)) (node (lf 138001528627387) (lf 918844280247222336) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272265) (lf 936846589766008882) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 33537050976269) (lf 360476) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796011678) (lf 950362886474530852) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876163) (lf 7010609522600271380530) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 90067113590792198824411146) (lf 9150422816960100646942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 9002947931467330224136) (lf 13758980235) (lf 13758980235)) (lf 1908937) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 954870333587488792) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 98959536537644) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793800333) (lf 6936714439023520940044) (lf 121509793800333) (lf 121509793800333)) (lf 13429720636300764741676)) (node (node (lf 11476770955) (lf 1117015863829921888) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 9371864822732938641460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 882793497827508244) (lf 134704738771141) (lf 134704738771141)) (lf 17114783927)) (node (node (lf 117110136316053) (lf 7600770210677578252312) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738221977645) (lf 7822347338732888768584) (lf 35738221977645) (lf 35738221977645)) (node (lf 2056415) (lf 6936741473815424745508) (lf 2056415) (lf 2056415)) (lf 3277077)) (node (node (lf 8191210140627843104910) (lf 1116994970222805020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 7231754255613330292744) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8781713131959281877052) (lf 6778560549) (lf 6778560549)) (lf 3457359))) (node (node (node (lf 1409392645) (lf 1597468) (lf 1409392645) (lf 1409392645)) (node (lf 92484965266054652776169490) (lf 927853678659469356) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644899552838074382) (lf 7231925394598193938444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1958125)) (node (node (lf 112159649513604) (lf 4295196688) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107986125593821334) (lf 954863182198341686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 765702107344224292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816755)) (node (node (lf 12282159251) (lf 98966247473176) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244527) (lf 9371900865823608832078) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 8707718976887310499876) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 1351717) (lf 13825064988) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1098966279136378888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927719) (lf 3440993))) (node (node (node (lf 1105927) (lf 107214597963822) (lf 1105927) (lf 1105927)) (node (lf 3557187621) (lf 1008908577555300398) (lf 3557187621) (lf 3557187621)) (node (lf 53331750412361) (lf 8707908114877520871436) (lf 53331750412361) (lf 53331750412361)) (lf 64329148440629)) (node (node (lf 113260302033030) (lf 100059853537296) (lf 113260302033030) (lf 113260302033030)) (node (lf 1405189058732654616) (lf 12482773050) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 8120901717) (lf 1062940782262845478) (lf 8120901717) (lf 8120901717)) (lf 1148553160883421374)) (node (node (lf 972861642219094152) (lf 109961363914776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672815) (lf 950373879711924232) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714698912) (lf 7010609518202224869418) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195187)) (node (node (lf 1035927981061849222) (lf 1008893184392413214) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 7674692286165279014920) (lf 128106595131529) (lf 128106595131529)) (lf 1621361843598295112) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 12483584058) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64325524299813) (lf 7379517383576880857140) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101206729) (lf 7674611224670521081870) (lf 15101206729) (lf 15101206729)) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 13690830864) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 927853678659469376) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 882808891795603516) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 113254932529180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 1004406082137194534) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 9002857882564526833714) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 90068884532267569981440010) (lf 927828389891932190) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 7674485122781442850828) (lf 1679437) (lf 1679437)) (lf 7315742763) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 89620801110044) (lf 1597575) (lf 1597575)) (node (lf 34637770743823) (lf 376876) (lf 34637770743823) (lf 34637770743823)) (node (lf 8117504253868195217548) (lf 8560027917512914272268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307833233612)) (node (node (lf 13624270987) (lf 1144037463741677664) (lf 13624270987) (lf 13624270987)) (node (lf 3691405351) (lf 116560312827956) (lf 3691405351) (lf 3691405351)) (node (lf 9003002018649834406084) (lf 6567779561946705330196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121131113)) (node (node (lf 954862087250813074) (lf 819738698689396760) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 95507501207548606221221916) (lf 123158724870216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2056395) (lf 8707628904894762926116) (lf 2056395) (lf 2056395)) (lf 3375389)) (node (node (lf 10805821592) (lf 112155286831132) (lf 10805821592) (lf 10805821592)) (node (lf 7822338331541218279556) (lf 7674485120582419595272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 8560226103384309628990) (lf 15638241445) (lf 15638241445)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 133602945179827) (lf 13825065004) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 8560136003903971360780) (lf 113813078204559) (lf 113813078204559)) (lf 1941737)) (node (node (lf 13691363460) (lf 86865713807376) (lf 13691363460) (lf 13691363460)) (node (lf 3691421721) (lf 109963377180726) (lf 3691421721) (lf 3691421721)) (node (lf 2023641) (lf 882795697656070180) (lf 2023641) (lf 2023641)) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 837753097870065688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 9372062995410194464846) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 9003056033251550101540) (lf 1040479) (lf 1040479)) (lf 3309861)) (node (node (lf 10773348927598900822020) (lf 15033171996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 7674584199774221926408) (lf 57729796874309) (lf 57729796874309)) (lf 15638257831) (lf 3162467))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (node (lf 33538661834773) (lf 136347495432238) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535388905489) (lf 6936642382528994508814) (lf 44535388905489) (lf 44535388905489)) (lf 13724904574675183108148)) (node (node (lf 44531361898505) (lf 12214255632) (lf 44531361898505) (lf 44531361898505)) (node (lf 33539064487979) (lf 9150503897146556252218) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 855777398426681386) (lf 6510288921) (lf 6510288921)) (lf 8523620417)) (node (node (lf 3959660571) (lf 116558433779736) (lf 3959660571) (lf 3959660571)) (node (lf 105015911309471) (lf 950352989393338382) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 8707709972986590625834) (lf 876647) (lf 876647)) (lf 3211577)) (node (node (lf 15637733513) (lf 6715425577628246376478) (lf 15637733513) (lf 15637733513)) (node (lf 8560226109437932765320) (lf 7231979435594699227144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16712016103) (lf 3195253))) (node (node (node (lf 9740205143287027277828) (lf 116559171977280) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103915996995733) (lf 100067638165556) (lf 103915996995733) (lf 103915996995733)) (node (lf 942163) (lf 7231970431693979353102) (lf 942163) (lf 942163)) (lf 8121147447)) (node (node (lf 29139004497941) (lf 14227767312) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 1144026463994478656) (lf 138001528610987) (lf 138001528610987)) (node (lf 778267) (lf 1071960076145508412) (lf 778267) (lf 778267)) (lf 3178765)) (node (node (lf 10551960965571011592206) (lf 819754091852234780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 950367284923760682) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8707718990081450033212) (lf 1990819) (lf 1990819)) (lf 3293511)) (node (node (lf 128654337392778) (lf 109961766567966) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928820162573) (lf 7231790286609372577804) (lf 59928820162573) (lf 59928820162573)) (lf 16846266603) (lf 107212987154448))))) (node (node (node (node (node (lf 155655) (lf 89620398440472) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 9150512888952648220702) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 846764700271607820) (lf 130305886871749) (lf 130305886871749)) (lf 16040943787)) (node (node (lf 900803497552822404) (lf 1597504) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915996881045) (lf 918833285130879028) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728659) (lf 7674701296663068655630) (lf 1728659) (lf 1728659)) (lf 16712130803)) (node (node (lf 83418980840614172431630340) (lf 17046683664) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1117009263874179136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 1098986071956291652) (lf 1007643) (lf 1007643)) (lf 3375377)) (node (node (lf 88521357615247) (lf 1116991671687872540) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943860034904130) (lf 1098994318964588586) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 8781532987974186729532) (lf 7047258181) (lf 7047258181)) (lf 3375437))) (node (node (node (lf 1597587) (lf 10939269148) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 918834384642424876) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 6936741460621285212172) (lf 1695823) (lf 1695823)) (lf 13503516619794991923246)) (node (node (lf 42333143965709) (lf 17046986878) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322675) (lf 837769590544482358) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 9002812830075578630164) (lf 729159) (lf 729159)) (lf 136905708437736)) (node (node (lf 2080579607) (lf 6715425574329711493144) (lf 2080579607) (lf 2080579607)) (node (lf 12685099188) (lf 116561923440716) (lf 12685099188) (lf 12685099188)) (node (lf 6510321741) (lf 7010609514903689986084) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 319523) (lf 524316) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 765699906710355976) (lf 5302198343) (lf 5302198343)) (lf 16443547813) (lf 3473751))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (node (lf 6863008549520194945170) (lf 98960341893166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297806) (lf 7674701295563557027852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679219)) (node (node (lf 43433863667727) (lf 4295344144) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362510361) (lf 113261912113206) (lf 4362510361) (lf 4362510361)) (node (lf 2023647) (lf 1098968479770247204) (lf 2023647) (lf 2023647)) (lf 115457101795695841518534718)) (node (node (lf 10330573011789929414664) (lf 927825091357048856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576148527) (lf 139652204838996) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 7231970444888118886438) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 10846928735012479320070) (lf 86864505962526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135754527527676485877828) (lf 7231889363602151653384) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15503777959) (lf 3309929))) (node (node (node (lf 13355835527) (lf 954870335600754742) (lf 13355835527) (lf 13355835527)) (node (lf 4094074917) (lf 13825065006) (lf 4094074917) (lf 4094074917)) (node (lf 14027448525) (lf 882793497424855054) (lf 14027448525) (lf 14027448525)) (lf 136905641205973)) (node (node (lf 1225023080250851336) (lf 123151745286160) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 94905178124558541550600218) (lf 123157785346106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 1098971778305130538) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 12550627475) (lf 86865713807388) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044470) (lf 122606553661476) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892581) (lf 9002893906963499352106) (lf 1892581) (lf 1892581)) (lf 3178813)) (node (node (lf 32438747504683) (lf 9150404802561591132190) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302231115) (lf 8560226073697495678984) (lf 5302231115) (lf 5302231115)) (lf 16712016101) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 107212584779800) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 123155906297886) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 1062937482385784844) (lf 121510062301325) (lf 121510062301325)) (lf 1941613)) (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 846776247694688404) (lf 109963242962996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974726248130400632900) (lf 765699907515662356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783987)) (node (node (lf 117108257235091) (lf 711652307095502872) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026781) (lf 1144050653250650176) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810635) (lf 1099005863165591656) (lf 1810635) (lf 1810635)) (lf 3522833)) (node (node (lf 105014031999119) (lf 12214255644) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 1071979319478042684) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 8707908141265799938108) (lf 7315693605) (lf 7315693605)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 286748) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 524332) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8707628891700623392780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040911055)) (node (node (lf 81000834017446539126980612) (lf 3087237136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855784546461073558) (lf 9150422830154240180278) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 7674728321559367811092) (lf 974919) (lf 974919)) (lf 136905574121688)) (node (node (lf 10671562903) (lf 7822230218754297856024) (lf 10671562903) (lf 10671562903)) (node (lf 1548468) (lf 9372062994310682837068) (lf 1548468) (lf 1548468)) (node (lf 6241755165) (lf 8707709969688055742500) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 1368227) (lf 1008918473160097820) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 936836692550746120) (lf 13490512007) (lf 13490512007)) (lf 7449944167) (lf 3318163))) (node (node (node (lf 11074183301) (lf 112161125400620) (lf 11074183301) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 1116992771199516718) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 9002893890470824935436) (lf 44535523156041) (lf 44535523156041)) (lf 16846315699)) (node (node (lf 86871016292486) (lf 1116991671687872528) (lf 86871016292486) (lf 86871016292486)) (node (lf 1405189058732671028) (lf 123157516910646) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 9076798002143725928598) (lf 882796797167697958) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1148555360443678942)) (node (node (lf 720660063086346376) (lf 1143997876692058136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764496) (lf 8781496947082539794470) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457327)) (node (node (lf 88859811120685952352403462) (lf 819741997224280094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 7674647250169005228040) (lf 128107132035271) (lf 128107132035271)) (lf 1621353597059760200) (lf 3244397))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (node (lf 7852171301) (lf 15033172014) (lf 7852171301) (lf 7852171301)) (node (lf 123709085556937) (lf 8707601871202370748430) (lf 123709085556937) (lf 123709085556937)) (lf 1117027414004498644)) (node (node (lf 82814444134824463330082835) (lf 1117002666804314128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916399648939) (lf 927851479636181056) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711950553) (lf 1044932980823097394) (lf 16711950553) (lf 16711950553)) (lf 3318163)) (node (node (lf 10478020865789331144716) (lf 98959536537628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1144019321196298398) (lf 1062965521542905892) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876131) (lf 8560136024794692288562) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 90068884532267570048622626) (lf 102265185058846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15772278987) (lf 720654015100207116) (lf 15772278987) (lf 15772278987)) (lf 16712016073) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 1008913529116033048) (lf 1138823) (lf 1138823)) (node (lf 34637770743847) (lf 100059182383148) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886822541) (lf 7010501415318493364236) (lf 130305886822541) (lf 130305886822541)) (lf 13429720636300764741676)) (node (node (lf 13624254603) (lf 1117015865977405536) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319459988) (lf 9150512901047276126260) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704738771093) (lf 936836693356052500) (lf 134704738771093) (lf 134704738771093)) (lf 16577781943)) (node (node (lf 117110136283269) (lf 86871619387416) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738221977629) (lf 113263120072776) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728715) (lf 7010528450110397169700) (lf 1728715) (lf 1728715)) (lf 3293461)) (node (node (lf 8191210140627843072142) (lf 12482723868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 7674476113383164837896) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 9003074060844199149628) (lf 15906709733) (lf 15906709733)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 819744752982736926) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319406406334308386) (lf 1117004865827602476) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967751) (lf 7010609501709550452748) (lf 131405666967751) (lf 131405666967751)) (lf 16040927441)) (node (node (lf 112159649513604) (lf 113254932381712) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107989974220062870) (lf 1116992771199598646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777875) (lf 801730904363253796) (lf 1777875) (lf 1777875)) (lf 17114816747)) (node (node (lf 10671546503) (lf 819738699360550936) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 9150593980134220103758) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160135106764) (lf 8560172045895129923620) (lf 123160135106764) (lf 123160135106764)) (lf 3195173)) (node (node (lf 10773132750418740527108) (lf 1117009263874179100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 6272631650169745866760) (lf 1646665) (lf 1646665)) (lf 7986798631) (lf 3473761))) (node (node (node (lf 1006706695) (lf 1335342) (lf 1006706695) (lf 1006706695)) (node (lf 3557187605) (lf 12482723886) (lf 3557187605) (lf 3557187605)) (node (lf 44535523123217) (lf 9003056020057410568204) (lf 44535523123217) (lf 44535523123217)) (lf 66528305913909)) (node (node (lf 927828394254614662) (lf 918834384642424848) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1531963) (lf 1144016568389730362) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1098969579281874982) (lf 5973385241) (lf 5973385241)) (lf 9408965512754617893054)) (node (node (lf 972865490711134344) (lf 112160387203096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216672799) (lf 1004417075240370184) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976446263456) (lf 7231970447087142141994) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227955)) (node (node (lf 1368229) (lf 1116979577059917854) (lf 1368229) (lf 1368229)) (node (lf 128107668971721) (lf 8560136001704948105224) (lf 128107668971721) (lf 128107668971721)) (lf 16712016103) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 13087752250) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325524299797) (lf 7527091336166825705524) (lf 64325524299797) (lf 64325524299797)) (node (lf 1008921229322191048) (lf 8707628892800135020558) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1117027413064843444)) (node (node (lf 7748434236364146507923) (lf 1144026463994478608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1008918473160097856) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 936852087324147772) (lf 16711884953) (lf 16711884953)) (lf 3260681)) (node (node (lf 85837127663780156267462668) (lf 123151745138716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532541) (lf 950357389318963242) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 7231979464182001549372) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 129205167022219) (lf 1116979577060065310) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710789) (lf 8707502790911056789516) (lf 59928551710789) (lf 59928551710789)) (lf 7449960491) (lf 107212584452112)))) (node (node (node (node (lf 1204363) (lf 107212987154460) (lf 1204363) (lf 1204363)) (node (lf 61027123585067) (lf 98960341893164) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707800064226900869260) (lf 8707601870102859120652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 11476885643) (lf 16643981347) (lf 11476885643) (lf 11476885643)) (node (lf 4228309031) (lf 9150593965840568942644) (lf 4228309031) (lf 4228309031)) (node (lf 8117540287063797563540) (lf 6936714443421567451156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 991349)) (node (node (lf 954862087049461892) (lf 83567179055128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11658630518499585720364) (lf 136352864600136) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1663131) (lf 8781415881189735350308) (lf 1663131) (lf 1663131)) (lf 3391773)) (node (node (lf 123156108132504) (lf 113254932676636) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412634141899923931268) (lf 720657313366704136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413) (lf 3473749))) (node (node (node (lf 4630814725) (lf 918841536971112478) (lf 4630814725) (lf 4630814725)) (node (lf 102816485367955) (lf 14227767340) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717199) (lf 8707709956493916209164) (lf 131405532717199) (lf 131405532717199)) (lf 1941713)) (node (node (lf 1171471) (lf 1116979577059786768) (lf 1171471) (lf 1171471)) (node (lf 8120623157) (lf 9150503894947532996662) (lf 8120623157) (lf 8120623157)) (node (lf 1777815) (lf 936838893184614436) (lf 1777815) (lf 1777815)) (lf 1144052310303654074)) (node (node (lf 1253401) (lf 7379535382582227583000) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 139651802185806) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 9003074047650059616292) (lf 778271) (lf 778271)) (lf 3326245)) (node (node (lf 12148056197) (lf 1144037459110920220) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 8707601867903835865096) (lf 44535120437257) (lf 44535120437257)) (lf 16577847527) (lf 3195235))) (node (node (node (lf 2617368583) (lf 13087703092) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299827) (lf 524334) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395921) (lf 738678309348737038) (lf 53331750395921) (lf 53331750395921)) (lf 13724918087123332661300)) (node (node (lf 44531361882121) (lf 1144014369366392848) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576115755) (lf 112162668904506) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 882798996190953514) (lf 8120901705) (lf 8120901705)) (lf 8120967233)) (node (node (lf 3959676955) (lf 123155503644696) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866551) (lf 950352989795991572) (lf 140200551866551) (lf 140200551866551)) (node (lf 942183) (lf 8781496949281563050026) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 1351817) (lf 9150395795362336374814) (lf 1351817) (lf 1351817)) (node (lf 8560262138234951729288) (lf 7674701293364533772296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16712016101) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 116561319460928) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702859460787) (lf 837768491032854580) (lf 134702859460787) (lf 134702859460787)) (node (lf 679955) (lf 7674692289463813898254) (lf 679955) (lf 679955)) (lf 8523800691)) (node (node (lf 46731190542357) (lf 1117015860944044048) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 1008919572671742016) (lf 138001260109995) (lf 138001260109995)) (node (lf 680011) (lf 1098981673909780540) (lf 680011) (lf 680011)) (lf 3195149)) (node (node (lf 10551960982613777399830) (lf 837768490630152220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 950373881993625642) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8781505966376422457404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375433)) (node (node (lf 1053944578863022218) (lf 9371846796239801221150) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 738678309214519308) (lf 59928551661581) (lf 59928551661581)) (lf 15906726091) (lf 107214597963792))))))
set_option maxRecDepth 524288 in
private def p24116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc45e1829f06422fb42d381a7063e2e840d6821705b600e45cb804b038607841418be7179e16c407681c90163289c11a403982da0234104831d03da28ec3b3403586422fb45e181a7063e2e842b08be905d62f5401a8bc90416035c015804b00a62e5c5f1841f02da02342c683ff144200e40588bcf0dfa03b414e82dd0dc61d4c11a40d786422fb42b082eb17aa2fa401a8bc9041617d42d38bc3034e0c7c5d081ad038607841418be7179e16c42c180ed053a0b7411a87550eae1b9c37487430e9a07240f581f2806b0c845f6856105d62f542d38bc3034e0c7c5d081ad0f9a070c0f0828317ce2f3c076829d01ae022404d8095173a2e5c02f803507c61d0c37386e50eaa002c2b1823881af2e845e780ed0b62069c5aa8b5703fa07e42bc860b0c0e0b5c17d8beb046a1d54373874303920f8c1138055173a00a407b84cb031e110c06b47cd97d206b4007804b00a607f45cb8be3083e181c1ff8215109e2faa175cbe90b4e06b414481c3001e012c0298b9717c6107c1ff8a21041a2f2417581f88ac30c845f685a71786069c18f8ba1035a15845ea828903860c9c0f0800d001e0b5c17582e917ce2f245e785b101da0a7411a87550dce1d0c6f38baf173a063406745618ac20c245e1831f174206b431e863517ce37845f586a30f9a2f2430081fd013602545ce8b9702da089c4b947cd86422fb42d38bc3034e0c7c5d081ad04122e5c02581c305062f3c076829d05ba08d416787698ea61fa43ad456186122f0c6f0863517d615845e4821b1431158631a8beb035a18040fe809b173a089c50c4321978629dc19081e117cd0c8635085850b620c842e6442586fa014c2d4839e86470df402985a907410c863508585084a2f3c18f8ba1035a1f0c37387690f9a1f7432f8659091212342b0864517c60df402985a90746070c1fa827b064218445f4432197aa0a6420b8b9702da3784190832305ae08241278bc9003e07fe30081fe94ef2f0c2128bcf063e2e840d681e117ce161435085b114ee12242468be306fa014c2d483a103860edc13d85d10f8a1bac3af8de1059d29de5e181e117ce16c435085850b9a1f0c37387dd0cbd1c5e27484a28ddf1bbc38b4a3b8fd21d22516c69f0cb5109614e81a70c8e0c7c5d080ed04721d4c37187c103c22f9c2c286a10b62173218fc1ad009e0c7c5f485a3038607841288281051a2f9c5e78bed0b0a1092513c7430fd61d5218fca2d063d109632381ab144d0c7e18f8b97009e06b40e185810b3a169c0eb8be7178610945e48bed0d4202cc2d88091173a28de6f38a358e821b8c50dc7c10b991096027831f1bae2e5a18fc60f009e06b4051831f179228b40e184251bda15ac2ce85a90b4e075c10a8be3083e2f541ff8deb17da2f9c3508a9117862f3c14e8a1b14ed28b61288281051a2f3c5f681ab0c8e162c513c1d703c22f0c5f3829d0d4219643ed86e30e821d4c1f180070471286e34682b5097e1aaa381c01703f90c7e046820d084a0c7c1438bd4884b028c307804f035a070c2b5859d0b52169c0eb8be717c62fb41ff86a10e062f5420f8a21146e09645e780f51b3e093434682e90d5612fc15b441f884a143c20f470384d6288a380c7af0e050c7e12885f503520a041468bcf17da0b742c5864703e61d243a686e30dd21d9c3ed8757063e19641618236807300e41bc828105062e845f6816d091a02c41c687010fca1dd230ac64b049907ae0468b970112012c05b83f50b62086c0f58beb0c6a2fa430a87cd0dce1f0c4e5c6a30b99213e50d884f0436089c5e48b9d1396026c0fc49cb8c0e2fac3058b5703ee286c4e58a2d178608945ef82f5179e0a74513835f1bea28ec0338621088628d2516c6070c16286c4e581f717d618045f485f10ae2213c03281d51bee2f7c0eb81db177a2f9c2c785af0c2a1f2c37180d1145a1f4c21383430c4537de0328df586ba033a4e5cbeb16ae2e742238229146a2f7c31080c714760d844e54df18c960bbc1264ded9bda37c45d04df385de2f526f8c26904ae09c45ea8bcf17da0bbc2d38def8c96093400881c29bdb013c0e1856b0b4e2fb4135825917aa2f3c6f5c2ef01ea09326f4cb9d17d6026c30381fc9bcf06a402f8219039537963838de38fe21ca206ac4b50e5a1f9c3d240d381a6005c06a4de186ee2f526efc05b0b62072a2a6c5410a9a1b3c28e84428f0b1f643c24ddd8a82120427284ce9bb7150427785529bb3150423283e9088936f62a18dbc9baf02540594dd585ea093c2bb82009ba718240fe4dd1860a1af635e86bb0afd373e0b0819902c600a21f1c5b103990f761f184bb07b9243e1be849b0b4a0e8a302c0c1121d180e30286030a45245627a8154921f243c06289149b9b13d40ab45d58fda1e6a2e9c5d50ab2174a6e5c52d092237260b88dc78f3a1f9c3904dc58e3e1fb43d94dc387ce100a6e0c3f1089536fe0d681af03c936ee276854108d236ec287854e9b7b0eac2244dbb8756150423484449b731ae4369446f8a8211bc299854e9b6f0fa420d4db58d72193c1264db38d2a0daa6d8c4f702ad1fd639887b90fe936be0ae831105c905663058522829f056425f814e82c304cc0b081989b5b14fc0ad8da69b5705940c94da9899212f404283de9b4f0cf46d2c12b02fd368e04980970a4536860d4821f05b607ba6cfc0f50495) (q (ReplayFast.packedGroup 6 0x18541d187350fd21d2406b81b3006a2ef40d285f50556005c0448091055207c2155c2ab01ae0b6c2fa81cf0c2a0e8c39a87e90e920c2406b81b3006a2ef40d2808f0ab607c45e182210546076c5f582ef97ce170c0ea80190eed0aae2fa8035177a163c0e7861507461ce43f287cf05dd073e06b8035177a069416b82f505d22f245ea826704060e8c39a87390fd21f943a487cf05562fa42c785f503e602240478b9d039e0bbe1fa861685b7073c5ce42ab96ae2d5406b82f905ee0aaa154cb9d044208645f58bc30b860a8c0ea41cf9bc202da06bc1cf01ae0bac5cb8035177a2d545ab82a917aa0bbc17982f11792081c5f482ab883202e2154c0d7006a2ef41018bc9039e035c1758b97036600d45de82ef012a2f541088be9017b18040fe40b98172003c05e41ef89ee055206bc1cf05ae2f7c0d98035177a06945aa8b5705b62f240f78bc3053e035c3b387e90e6a0aa411d82ab04da09bc1338ba117da2f543e682f305e206ec2ca858f17c62fa40288407121d0aae01a8bbd034a06e40db85930f9a2fb2154c375144907be0ed8035177a2f9c2c482db1792073c5ef81a516aa2d5c0f78299048608ec15482ab06ea287c50c826d04de087410f8ba117da2e745f587cd063e06ec39b87eb0eba1a8c169813f023907be16b8bdf036600d45de81a505fe07542e18beb0bee087c0f78a19142e1d3415d87e50e7206e217fcbdf16ae01940348b9d043a286450b8371067a2f544e382f103310b6e0e78bdf036600d45de8b5705de0bfc5ea826706e2287c11d8a25053e2f0c50c835514620b3c5f586d7045217146f842cf8b86181c38181d4839f2f7c0d9803516ae073c0f2832b17aa0dc40f68a2b109a0b6c5e481fb03f228644278017001e026c1a682a91b9e27220e7c615036600d45de81db17860a7c06b875b039e2f541ba82cf0d3e2fb413f8324839f06cc06b829f0c2a00d45de81a503da0e8c39a87e90e82073c0e48bc90b6a2fac30381fa9be700d45de81a504fe09f45f68ba10b2600ec0de4df1973a01940ea41ed806a07b45de4def899a05523adc1a50eb61d7c3f487d50e821cec0e481c70ab200040de4615806a2ef4136826f174218545f64a3b825e0a941b2461583661852510c5a50ce11f8e2fb8221011e07c23bbc035177a2f5413381b3049e091c32582970d4628823a5c1d500ca00d45de826707461cd43f487490ae6074c2e18beb0bee1f8c5ef874b003e1baa3a5c1b3006a2ef40d2824f05ae07cc04486ea8abb18d45f543a3806a2ef40d283a28ab7017c10c81a50ab6072c2ac855d037228ec6f7455b834a1d043a187e90fd61cd43a581b90ab637ba1d1c1b90eee06dc2c78bed07462fa22a6c4bb097a1532510c0f5036600d45de824f048e1914325827d17da2f542c98a210eed185607a82850c2937be047821903e11bfe10d85b50dfd37b629884a09bab06cc151824f1baa15cc00b81d49bd7069411281c89bd3026c0fe41cf8e821d240e74de1801a1bae37580ce947728ec39a4da1801a033a53bc7af0ef10bae01a8bbd040a083c1754a2786421cd220cc4090832148a0ffc5b10ba107b6107820304222e5c5e48be9012a07fa0e7c21705b607bc0f6855d000a073a1d7c3af0051288639d87d50fbf1f7c32c496b86f212341c5484f836615c42bb81d50032093a3f1c5f71b411f8600b801f03aa15cc12747cd806a2ef4015803f00762f8c5d0849b01ea047a1d1c59f006a2ef4015803f007600dc5f18ba1172e0df424d83a28eef06942c9827503711d9e3a4874103de07b42ae800503951d5627384ce8ea7014424d811e8de3014448746af8de21f8a353c6a7097a1aba0b4c16902ce00a237fc1a90e821d240e5800503e11bf63f586fe8dc31b8400546ef80ca07f42b881d48dd706345d746e98fca1f3a373c7dd0fd61f0a372c37d0747105c1d146e386f21644246838c882706b402782870385101e20984070a45196e3f487528c271bbc3f045ff8be616bc30985650f961fa43de45fd86fa0e8a035c06b099d158e34f86588ac31f543ef43e381da191c0d587710eee1b8c37587530e2a1f7c1f18238892f0b1432d43e38cb60b1408343218fd21d0218fc4970936133c1ee831d86fe019c22085c107690bae6f98bc883d717f42ff8522827704ec15b40b1835a169c32581c30022092a01ac1ad063e2e8401a825104ae37b41348271179e2f245ea8bed03ae078432581a90b4e2f0c5f381c30b620044025861504962e5c16b82e905322f7c06b81c903d61d0c01cc7eb0e9500d60eb831f174206b45e181a706422fb42d3803517be0a7c01c8bd50512070c0f0800f0022012c5f38b970b6202c406b81c90e861b9c3a5875503d62f2416e8df1179d0b76076823483d702340fa818f8bee17d45f5863517d1035e10b818f179102c616b8615179e0b7c0fc8bc8807300d45ef832117da169c0d6803905ae0b645e782831bdd00e65e1803500722f2418f8ba101ae2e5c0b681eb178600d45ef829f06422fb42d381a7063e2e840d6800f0136070c5ce81e10506017c5f38bcf07c603b405841eb835a2f7c0c781fd0c022fa410a896a831f08941118de881af2f0c01a8bdf053e0c845f685a7034e0c7c5d081ad009602540e181e105062f9c5e785b101da08d43aa86e70e86072411281fd0c0e2faa01cc03517be) (ReplayFast.packedGroup 6 0x1b8a6e0c1b11bd102c614180b09b7306c46e94db58a8a36e25e7c5431b812ef60d98db4838706b40e1439b86fa0e6a1d0c37d07411946242865081ef121c07b41d5835e07520fcc1b103f115562a085548aa715042a945518a8215422a7c5410a9d129624084a4893f120424f44a38902128a1f9c38107e50e761be839c873f0df41cf44458a8611122abc5410aad0ed61bf83b4840306c410041fb836207ea0fec1b103f9111e2a184468887150c22144498a861122225c54308951b5e2a286d68d9f151436746d38a8a1b4a01ac0351779035e06b8bce849b06cc126424f8366093a125c1b30495091e0d98246849306cc1244d9f8366367a0cbc547032d06462a381908327151c0c941958a8e0652368c5450da11b562a286d49bef0d746fb4b558d1e2d52237c4ed08dd05862a381609c5f1adc35a862d0aba271c35341998a8e06621d6c3ad099d38b60be8505085d38ae1f484209c5317a4352450b86c6142a713c53117d938962a183ab099d388e35486ad0cc21572398c54109e61cc23bac6890d591ba63748774979315045e446ff874e370c1e486ff0f11388609881549c3f1a2435486ad0cc6157270ec12f17d1386e0cd81529bd7066c3a542f78a82066c17b4a19822a37aa3f2c53f024e05fa3c1c52d01fe28623b7c7e70f05124623d80ff1432371c24847278ede1c9a3abc7e50ead386634686ac9c2f1acc1a58bea83e3151c1b181f09c2b1e3c3bf4e1388f61242708c0a702e9383e2a0819d0aa538361d383ca9c171e3c3834df18a5e37c230ac52d0c29382627b86a89bf7041430a4da58d121aa2376c10502e5002e00587af0dd90d7e1af8dfa86af14fc1ab8da483e715140f94e078a7e0d4c6d247cf87561f3a384c3a30e111c3e3b7870e9c0b019c068478f8fe21e3a05ec1b1017936be2a0819b1b5d380e22c85290a720f9c6ff87070e1a1fc43ec878f0f6e10bc253854a9c0311ec26a81050cae14b4249449d890212726ffc0a708a6039216dc48105b537f625f84cd0d5137ee11d83708ea31dbc3a84dbd88d636f23a7c7d90e9d37e607f8172894312042504df78a8e04e40b281989beb057418880fd02e537ce26584c9056537c605381709bdb0fa429142b1820a14b432b8614855f0abc26682b09bd704c427581529bc3144428983008e97151c3a547cd8a8236ba285c5130a161f323adc35f0eb51d8e3f687629bab11ec1c2848e9b5f13c42a947a38fe21e8c25a4dab8d1e1a4c2bf4bed8a8211d4276854e8fe71fcc3cac7d90f292fae1188dae97d3151c1b08daa894304542504be7890a148a5f1c68d0d512f2629984730a9d2f0e038814697431364230854a973b12046f647338ede1cca38dc7e70e352e5e34586870afd1f3e31884428e531f3c3944b578d6e1ad42bf40bb8092046400f80ba96ab121435a86508e2f120438b4a318a8a1ae41b086d69457120429a84a0944b1204250449d871e127250fc481093928660ae830f02e51c661d18718942f056c093831f02fd285609387408abb177c2ae49c986c60aca4e3c6630cd215fa487c0ff0c2b11ec30a484d8a8a13bc2ab86890aa6144431d86ce8fdf08c46b647e38c521f86316857e8fbf13dc0a947cf8fe21ec23e6c13903251e7627b855a8f3713cc3c0c5e90d591de63f887ee8eef03640b847678d1a04e43adc23b05651d2e1ae81391b5507ce1af81f28e930eac1f047418a7e0cdc0af817e8e73029c0388b908e6311d42ab471f879a1c0e3cd86ff8fda1e02375c7e70f3919163cd87ed0e31185e3cd87ed0e551856249879d0fce1c840b9455d8d1215142eb857f0d6e18a4367455b8262054a20cc7b90e610e8e3f6871e86e304c434a82b2864b056c6d6831f82e60bfe39487f10e390bde0978daa85e31a24177c66b05d713a4354416382c6064a0ddc03f03750b6e29a838f093d0aae2e385c5099d07ce35c81f18d2a1b420f6c5850d3a17320e3c049017506e62d2849b0ced06de02480b2831f0a7c2da8dea81af00d45de80d7031e099c30a82e917a9063e01a8bbd03722e5c01b80d7034a071c16b82f505d62f240db808d0e6a1fa43a4818f03e5071e0d9832b17aa07b41d187350fd21cdc3f587c30e82071c5e481f117d618e4155803503c90aae0d9832b17aa07b41d187350fd21cdc3f587c30e82071c5e481f117d6035c15181db05dd07c606b8749036600d45de81a50bee1bfc3f18bc3173a0a8c0ed806503aa2f9c2d685891395071e06b81b3006a2ef40d281f903f6007c04d85770c0e093c6ea8b9d17d60a645e1822700be071a0e7c09f0a4506e60d98035177a073c30a82ab179206e40f6820717aa2fa4192827f1be609f45f6873d17421ebc01d877901720fd420b86e317c506e60d980d7039e0aac5e48615006a2ef40dc8beb03e202445ce855b17860a8c15441b9806a06e431c81e48373035c0d981cf0c2a00d45de81a50546076c2e18be703aa162435180190372093c39d86450c961f543ef8bec83e306cc0e782ab179207c45ea8615006a2ef40d282db173a1f8c110874d142a1f9439c8df285b70b6c00680b285b71bac06b42ab812a07e20f8c1f117d2073c30a83a30e6a1fa406b81b3055618d45f585f70dfe2f0c15180650e950aae0f88be9039e18541d187350fd21d2401a8bbd034a2e743f1855c855306cc3f041f1839e))) (q (ReplayFast.packedGroup 6 0x3cea617cc3f1a5e08146ae4c1f983e08241078d1c983f30bc1018c1e9e9f08346c54f4d801a006408d4f4b830e02640674f499e923d2c6b1820918913d2e105821518513d266be8d55041a30da7a3c5830c213a162688e849e8b1c3c3dd412189a204827a1c3110f9d3d0605380e89e7f11942a74f3d9806080c5ff48d78156029446b4f3b8426345277ecefd0e553ce66e281749d070e8c7414f378c0e07ea79ac20719353cce6d18f23016505e60bc8d2504e232720bcc26f04da329a0bbc52f015605da0b7c16f09f605e227cc43109f2152a798cc430d3a30f2797c5ed1e013cb606680cb005115f63e385ce8adf15bc009857d023219c451245c383aa1a4c2e186d689ff1cbc3ca872d0a7e030c1d3871109fe10ba73bce770e553ca650f8f2914493cae33885a5093d3ca602881189e4f1444289830289cf003405a4137899604dc22283f100510b6e27382da9e4b139c1f04f238092013424f4f219b561b5278fc09101a13c7628e841a9e3716942bf419582ca065278cc4bf09960f7a763cec707113c5e2e780771e2b1be43e34f1387ce10c25fec0a7070a2ff2788c76f0d3a0f1a781c5331e05396629d83a71cb13c3e0ad87e49ddb031c77681849e1b013c785c5a703850f5e02885fc879f0f5c1e784ce92a3134426b84d312a10dbe2a3854506dd3c261c28e129e0f195c4684f0588da1552781c4730aa93c061d5846b07c13bfe77183d89dfb0e8c0ba4efb8e4a1d92090c7291db90476090801102393be627985e907b138be34486d11c5e1b5277bc3910c36106a77ac55d0d4d3bce32984ef17c51dde093815b09ae03fc296864509261e643d08de30e4e1ddc0be4ef18a121c72777c04b01650b7604d82dc9ddb396c2194eeb8a1e153a774c09503f93b9e23384469dcb1f8c3674ee3808e17f2770c0c702f93b7e1d380c508653b76292854a9db718c42214ed99bc61ec43774ed78bce1a9a76ac4cd03313b4e36886d51b4a1ab435b86b50b7616642bf4ed196ae1b3a767c34d03013b3602581c286031ae41804e7b818639ec2184ecb8186038a764c0c302f93b1e3bd873e9d8b16841cf4ec389e22f2275cc6cf0da2187c1988eb908650d5e0ad83569d83056c0bf4ebf876a133a75ec0c31c913aee2958dc31c76123a75cc7970e66060275bc71d1bc61e3c740ce8102f93ad62d2839a9d6702440594eb18262055a757c3ab08853ab60ad81729d570f9c2844ea9809a0e72753c4f71d3e3a9626681529d4716941d04ea1874e243a74fc4f71d3b17ac3564e9b874216842104db788ce36da74cc7290a953a5e34486ce8ca309143284e958976132c0aa4e938bce15fa748c5a90bf93a3e04289149d1b13340ab4e8b8f2a1eda744c12f02ad3a1674284929d0f384c742c5d51d071ecc2a54e81896210ba73fc38307bd39f61a4815f1c3139ee282817c8fbb13943ee4e7989da11d42ab4e77874605c273ac363032539ce1c184028e3f0e14295871f1c2539c6026839e9cdf024405b4e4b88d6392a736c5eb0d4d39ae1d380c31cd61f52322c645092539ae3b783ca939304e434a89c89cd3074c34b85c89ccf139c3338393143d39963c587229cc701840434e6186c2397e35c86d09cbb1b4436783310c3e060c2188e5b8f2a1cba11ec691047a194272cc4b50f0a0f2a72bc57f1cab0fbc31584429ca705940cc4e518086021a381c01f02310f361e68703091d1f5639687930fa9393e25883c89c9b010405b8017010d10fe301843f07e5392e1d584449c930e9c2174e47808e0e72722c3eb0a45390e277854e9c8312ec2a74e3f824e056c0be4e3d8f62378c0be4e3b8f161e7a71cccf5078633e271bc19102ca0d9a71ac5a5073d19de1f484428ce719dc2b586729c6713bc2ab4e2d87ce10ba6fdc505085d373e3d187989b97166c1cf46458c8a051a09dc1d102752e8629884e50a9d285e02985a90385243e1f3842c8fe314a46f447ed943e289408b839e8fd7132435647e989e617bc1ef84c90d551f9e1d583d88fbb14c42a947d98086011c24f47d7872a287a3eac53b1c591f4e27b8e1e8f9f14b46fd47c98a7e285a3dfc52d121d0f8e12c83e28f7b151c6e747b988f6372a3d7c46b0f9d1bbe29c8ba0837716540dd42dd83621bba167c1b1059d06ae0d582dc830314fc0c04239835608e211bc1ab046d08d60d582348397069c0e541c9834e07220fac1a903e90e261bc838887170de41c5438786f20e1a1c6c379071910be29d842e892711ec249448f88f6123a0c2c53f030905f629f817c830714fc0c146c78a7a1b1a21ac53b086910ce29d8432885b14ec21644318a7610c20dec1a503791c963dc87248f4f1fac3d347ad8fd61f723b9c7eb0ee51cde3f587368f171f643c5470d8fb21c32388c7e70e211e963f687a48f131fb43c445098fe21422077c7f101dd1d863f887608edb1db43eb47ab8eda1f223bdc76d0ef50ea63d783a88e0b1ebc38246f98f5e1be23afc7d50ebd1c563ea87148acb1fa42b246e18fd21b823d4c7e90fa51dae3f4876a8acb1ef42b247a78f7e1592284c7ab0a111e963d68508896b1e9c25a477d8f5212d2388c7a509690ea63be83a881df1c440774e318b6207360d381cc9c3304ac0bfc53f02fd37a626e854b8a72152a24ec4e70a6a12726d3c53f1b4d374e27b8e1882c7151c0b146e3807a) (q (ReplayFast.packedGroup 6 0x40be3b987c29cf7030c73d84b108653b3e0af8ecea05b01bc7104feb8a863d645f344fb8d9e1b4430f833109f2060427d85050a963a2c2184f579eae3faa5f3c57f0d7a2f9a740c3e701863a0227cc72f1bc61e543d884f89db70fa42338eda9d9f030476747af87d21eba70cc35302b638623fac7f503093a3625e8e8ca0570c4c517502981f2384a813c0ff09254096009802502313e867d086d0a047081c66d50218062163c0de42e380a20b8a525c33d149538d63b68746821b127c71a8a2481ef043407b501f82560cf40c1497d85860b244be501d8e6e06f280dc1b3035e0ae23a0cde30e81406618c900a87930e9c22783c8a02f1b3c5aa87e2a02b16842cf8a1e9ce7012408d47638f2e1ccc0be474f86ca1b42170c3e71ce508be332823c84571cac39787630e9e0b84115822f038a0ad2809c0a7070a1ee2808c0310379403e4dc89ad070a26ca0b3c8fd11e20e1447a40f782ce03da74dce9b083940362b287daa01714bc0558174a0130dc4358822f05c9401e53380c311953c167828180a00b0bd46794a4b8682292a801c0a502e9400603280ce8d330e1434c8ea09fff1534318846d0a1e144422184c90d9d3a862278ea09ccb0f9c73284029ffb13c42a84ffb86820cf45284ff9862e265a1f9c5230c060fca510c49f1442289275bc0c307ce3adc0ba4e7f874a39fa7fbc7270f2d195e26a865702b6041418b86149fe70b0c16482cd124d1a6634c8ff29feb1c3c3d04fe787ce3f9a7f9c4d50a56123a72dc0c307ce396a7f8c5a107353a3e0988e8e9243030c4904fef88da2e8272dc1831cb63f9a7f6c4531b853fae35e85229fd30e0c0378fe29fcf114c2174ebd88ba0f9c75e4fe589861b3a5cec4e517393f8e27683ab08d20f6a1d7c37f075d3f8622e80e89fbf13947918dca9dff11a41d584ed1dfe3ed27eec5a10b2e0f627edc06f1f693f66375848e9e0b3794072454d8c6211b4782854d0a9d3f5e34a86ce921f0f9c41c46998f2a1e7a2bdc3e70f1e1424255890e8adb15b42bd86708aeb15d42bd8699047d1afe2bd857907021afa7e9c0911fa53f5609882b69fa701840674e9180a63a427e8c091019d3f3e07a824c9b9713945ce8e351f090f461e88dca9f9b12f425f82b29f97030c21742a79936050c5d94135855e0adc09a824c854b0a9c15284ce9f931a5436a4fc78c4203147894fc5812a02da72ec4531cb91d562a183ab0ea93f0e1d38fb286f70dec2be4fc1957a01c446e4fbf818203927dec1ad051d3eee06081809f73079c1734f099e123ede006800f019d3ed627684690e913ece1f380c302fa3ec672d842e9f5f17642f18b569f5b2a2c32b8b0898ef320c637820318ed08fe1bf8483099d03de11f812d01ed3a9625e8ea49f5706cc0d782b49f53130c242824d05693e6e0988f9b02ad3c261f083db0b3617f241cc47b0a561e9203ec825104600a203dc07b000201f241bc837107200a2756c845108e00a24c8c33906662642742c52b1e1138462978e108e3f134c38f447f8a4a3a12134c27104d10ea62948eac81df11fc077437b86f60ea26cbc5451b2d0b8e2d282e29e7f14cc79f4fa78c0e07f27d2c4ef1b4939d609c8e748f5f15143d741bb834a06ea743c4d10a4a3a1a7c2c4e51f093c361468f0c96ab09045aa4fa39bba2e8423a831c9f431a4c3478b570fc61b4a3aac4810ea910b622a83a7085910fe291809d087d1d6e34a875a8cdf0a5c147864b0cdd3e7e0b281909f3b221c36f88a49b2f120c1bf84f70d12133a69fcd3f04d6365c1378d2e9f3712f415a4d3f9a7e099c6cb4f9989ca14c450f45538a66154a7cbc37d0af615b4275849f143e045433846bf8d7e148a79dc17904aa328278ccf191b99347679d8d1c9f2b06d46178211183d0bee17d85229f271514241837f1f1b1a547c64ef986fa0dfc77c4f398a4a3ce476e4f9189d2127a7c7c4f709060dfc3468f8d8262133a7c5c12f0fbd37163f88dc51be90486090817e9f0f0c5c7c34f8982720ada7c3c1050a5a0c92691cd2304aa094c6984d239a46099c6b9487f90f60e1443f47e788d61f9a7c2c531093d0b8e24d83a085c30b8c28382e09d27177474947bf89ae1efa769c4ef0d123b4a372c04d0b421b927c1c06f01d13e063038dc09ee303040628a089bbf025405e44b9898e12e47b886ad0bd63dc20d3c1a71bbd3dfe04a81f89efb271c3554f7b94821b745224e0d8e7a1be403949a39346269436c89a88edf1dbc7064f718a8a15047bd8f71169e1b745a44f7b8a8a15045888b0b0db22c327bcca7314de1b645384ad786b22b5a52dca5b0186231a7bbc0d900ae01ca513ca271ed13dd6323865885bf0b7c14d82369ee7016c0e64f718a8a150436d8f6f8dbe2d327b6c3c50b9d3da602f82271ed13dae1a189ea94c30d345304f698b6a072a7b3c6ad0d52175c4e34edd89a23b727b2c5cf1ec71eac3a34f6189ee1ab2134c26904da34ca7afc6011b813d76325824a9eb701047374f598c5e0ec42214f578a6a0fa4233861b072a106a1eac3d50b36011c1d04ecb88a63b2a04cc0f3013200a22ffc5830bfd170e03285c28bcf179c3554f558d5605547a9c0470b360f541cf4f51802600840594da1812a368405a4f3b9e7634ac1028c3a9e7708241018c1a9a3b3564615820f1a3530be6178d1d184e081c60a4d1d841a) (ReplayFast.packedGroup 6 0x34341e18d04a1c702ac45d50dd9dda1dd267fc0a5015226ca2ced0dd0b3a078487186a119ce082467f50e399c6082467c459d882616742d190e6a1bb08348718ce70826167486e50e79a221a8468650e5a1c633941048cfaa1c708541068cdaa1c3078486fc69f0d46343a86ec6a119c5436e47980ab1171436681785d2a1af0a2478550d587561f9c3aa8e5507262e5a869c11517393ee61868fb8a1a313b42348eeb1d5d433e73a852103e143360d181a1025e394a865c52d01fe0cdc18787c8a19301c422b80e2a18b0e9c22b84329c2703fc70950278d12397a7efc52d204d045e08b90c48eb3029c29884e51c221c8438d814701f21d647ef8b929d97029c73287071d95431e335904082e314b407f81708bdf17bc85450c587a21a9a861c6210d8d430629780a71fd942fe3448e60a17b03140734ef18a7a14b423d815d0f061acc77850bb9bc63b02740c4531d011c7e3538e090b961c7a85cc08102a942de06090b586b20602859c06f03dd37967dd8de51f7d3ade0ad80a708a63ada858ce650e3942be767845f1d3142b605280e89f770d047dd50ab8b361a92854c4f307c102660978098855f06cc0d782aea0af161c82b400982ca1ae41b08302800b0024002829d0472429e2af81cca14b356c6a58219190128d651a81caa1470d140938e5aa0bb0f9c82e842e8ed309643b450558d1a13dc6e986a90b32415238fcea51d1a03e4037871ea1431a34175509f81b2051a84ec3311cbe273a84dc33d066e2aba84cc01b00420342525c1b303620c1a4f1c09d01a115de2bb824e939f292c84c89e3066a273a84cc333067627427c6c5451f19292e19b8a4a9e0f240c78388fc9f5b3eb458650118b26404284bca5313a60d24526502d81f240b23b3c35d0ecd425623d87830e4e1df2849c68d1d3d40ae0f986091e6e1b3a776c639183d3b56008824e9b271a8c6c94e5984b209bc6904d938d3e364a1e6c45d070a0f32722c62b1d5d1d0625487410e391bb629686ec9c0b11040694d7589ee1a24097854703361f3428685110a26133c74b831d032109960cd82648f0313dc3c04d33862e14a41924d25831a034a3b4c2d10ed24242653c02f0b0a0f0c246838b194b40bc2e84c9d825e066c7cf450b89c61a8c72c4439874e3bb20c2c53f0f261e5c38887330309065e722857e8133066c2788099032d058e0cd84f10272150434a83631cea142c0cb81630a36154426784391c0930be2778774983f157435a8e96813302640c946d79daa1b5a513c61b0afd1f663ec810c8eb314c43ec8dca8d5f165c3534279861e40aa13bc6890da909d62cd83a084e70fe41df838884cb13c42ab421d98be32ec10e8cb484c71d64357865884c33e7444d425f94e229bc36f8a5e84bb289c0de425b84ba0984131827504b6329a12ec25f04ba34cc1328d2084bb097413b8d2484bf327464f825f1941098e1308ca504c632b2130c27904e609846ba4c13985e307c10a820b1825041e0768106a123191c11c508f8b2609e401d81bca11b16240de508b853a41da844c1390a0e421e2908198a10b0d143e450838c6236ac76843af89ea0ebc014807f07b537a6293845f1bd1420633c87109ccb1e3c6f1815b1d0119762978b9d1f3203e41c18e6502dd184e076848d0c8e041c309865c80bb017403c4e718b4a39c283fc2851b3d41f61f7844aa0f7006400f80d081e703cc0b5420181360802741c4db0a523a0c1d44f459e8a039283cc36102ca397c6da84cd1f02066283bc3210cb63dcc2af823890b7365c42d409982ae054c0308043013141d604d81f8a0e7121c240811ea0e3192c124506f80ae00b406c80769edb160c2d88f6ca0db1c9c0b7506b80c2021c834c00f01a1419e21f8ed4894313ac250425384a634941338d7484a7094c12a8d329e5713ac29a8f2b14550ece22184470766033a057c08b015d41966638c8b091a32f2831c2ab1d7d182630481faa0c303f43e4505f87ce114c062843120bb382c6ff4e378902121433a47f3833604bc71b81968a0f1a5436b44b383e61a5410086090d9d061628081848307060c0c084b10966141428384350fe61b1a0cbc12f0336065a82dc6b90d9d4166016858307fe415e1e18388848f091c12480190ae607527a1c15d1e8540de3448e9e8c17182c0fe4f3381fe1f22742c15f066e06022f2c1310d1a3eaa2edc5e50bb62d5a73dcb090dba2d1a27cc78f1bc639ea253c72f09f21e5425384328faf199c27487d68d23134481b46518d221942427c4d31d090aa615182f50552213c100456f89023cca27fc0250add04de22b84fe826704cc09b43cd89a60f32322c4d70c891bfe22786fea0ab192c33a47eb89761faa532c0c301822992829c33d0682293a3b1c0c30ec610c2828c6b91d2d413e57986dd16454136163904b857a2ae2824cb0d208f1b745a75045809e070a821c487090a092a806d00d0cb141062748a2aa07f17a41ee4dfb803a008c1bf80cf08892a9e3c78de30186060c0c084b11bf50d361a68aa6a07b0d0452b503b8052020474a50398c623b9a7dec1b31f7940de292848ea06b0fa42338420a06701bc0aa4f578bda0f62773c3e91dcd37b6240854307d2119c7ac8f569b6f150c6f64397872e127a5f3c54307d2119c7ac8db70c3618645f34411818e23ea204c4110812110a818c5cf0712)))) (q (q (ReplayFast.packedGroup 6 0x3aca077c58d06f2016c24d87c10f861f1c19085650dc21dcc37c8f7308fa09cc82b838b00f201dc09482330d020fdc26b80fb01ca1c1c386878f01de10c427e837b0969126e2c685ce83ff1634046820b00aa183c87890e50096077c0f081d7175633e466680330786016c2d881a70432319404880b707ea415c3b88a770ef60c843e386fb1ee617441628078834f16c41e1858d1eca069a096c7c30f5a1962083c6a10b1a196437385d2811b041c66f808d076e015465a860f03be075c5d38cc90066016c09680451e1a0a0c1288a3a825b015465a812d19b6078467181d7199216c40838cdf03be2e9c0468ce70fd209ac2c086a1154504b60838cdf0b1a02341db8055196a183c0ff804503c2077c0eb8ce719c62e9c66486a10b62436c2e88ca718061f0c647804b0259125601e896a83ff1254143803d191d041e02a8cb5020e077c5d3410780aa32d402985a90386094404683b7020e339c7868283191e3364017814301da075c664805b1459041e02a8cb5020e075c66441078b16015465a808d076e016c0838c8f005e050c03c86fb0f56078467186a103fd118e076908a820f162c02a8cb500a616a40e1808d076e0a0466c829d03c2338c35085b121c638c2046c055196a183c0468ba703c2075c6718cc90b0616c424d8cdf0b52014c1d081c3091209440838ce70d42118c1408cd9053a197c7b983210fb5118e02985a90386041c67386a10742109429a84a1191e41040a18953078a338420690e504f633640768462820f094402985a9074212241718283191e3364017814301da041c84587128937015465a81e119c6075c66485b1011a2e9c02d80330786126c128858119ce3c341418a3b991e33640a180ed145b01e484586f28b0309441e185830d42329c2e88c8f0f860a043d68f7519b1126e3078055196a02340f08ce30b06075c66485b10936336c5d383c3008a339c13586a10d4e2a3224dcba7078600cc1c18495008a339c24d86a1009e16042e88c030f8604b63b9812c892b0a1c1448c8f19ce12544b5449b991e2e9c0a7814304e224aa24ac28919ce123413d83e319b104b601983c30716415c24483f5023e007c0e3408d80aa077c65a4055840e084c6018055174e01043079023011a04b4001803b191e0a2c13e80b90166344466c801f03c643b43508495093a021408d4495802e021c0ec813f1992118e14e8768825b0234128820700aa2e9c1098c030b1e183c81181bd0e6a1cfc19087ab08c643b424a83b7025a173a24ac041092a021c24bc017016512560ec8cc9008202cc049809118c6017c7188299053a0a7c66c8cdd05d228ec0c8836488c7081c02a81e3174d06d61fa8388825b16c40ec8cc8811b183c197902280ab081c1098c030b1e183c0da806f006204b4046846300aa323c024849519c209cc53b873d017202cc0de801f07da09bc08f841b0932339a24ac049017202cc1fa840f003e047c08c848909d60e340ab8a1f14ee04c439e8f5d037a095466c4463836a183c096808d0062081c1098c030b1e0944810873d14ee09cc67082a720ae1904671412d8c1e118c09681431e6904b63079023040e084c6018463009a00c4037858f093606f439a873b0ac21254673828b0259125632d813f092a09f466c84970912046c2a8c01f0165125e3238a2c892b04fc08e8119091203ac07a8cd90c8e125c8484463840e084c601804d006201bc2c7860f092a323c231849b037a1cf437c855100e5126e128812d04de3442096c04d09360b8c08f811d025a373224ac2070426300c2c7849504a2015224ac04d006206f439e86f90aa201cc231c04d01723acc2068c6301ba338202ac1b504da408439e86f914ee03e4037814f028600ec10382131806183c02a8d1108c643bc026849500f2154602b8eb318c5125610382131806183c01d826d0286408439d873d14ee344423190ef009a1be42b080f9076e12542068ce1078a338c0ed827519922e7402d893108c201ca24ac2070426300c026858f0c1e3aa41cf84890b36197c35090ec88c71b8c153c3f5017101560a1826d01f201bc0a790210e7a1be453b803b040e084c601858f0c1e0154671859903b6332402d807900e60a9c04682730c823382153c3b71ce201341d08415081a12542a88ce108c224c202ac0f900de053c01d85cb00aa0edc1e183c521de33842068e7080ab01bc03c892b00aa015c6318eb31e3e02e4026846307b902368778cbc808b3c342d38f0b1d9a00ac029804521e62ecc0f081d721ee339464d8d0521d234341538cd5035202341bc85b100b601e437983210dc23dcc0768299016233c287bc20d191e337c6718cc9078641640a1805b21eb1dec37d8078a1e72fe46078c09172207840eb858d181a30041e185b100b6050c03c86fb0f56173a872d0e5180e300c1058c0ea1e332d4661820b1971344667382071a2143be682820719bd3cd679a8c8ea1db338c1038d0ca04743b41089022a1db33941018cfa946b16c451a4bb3976608345d350eba1d632d41078cdaa1d708241028cb88b3b174478a80788b033c3420985810b461672871cf630ba116760f0802d0b3a075c86d820d1a1a34148748cd50b62016c2e887c30f8e1dcc37c8389015201da86dcce519c6337c6649059078616c465249b1a1b6029405489b099ff33fc87188f4a1d3) (q (ReplayFast.packedGroup 6 0x16610c805f1bce0324382874480ab161c1de8ca5071100e61d980d2806b183c02a803521e20cbc02a808d041a00d45ff8039197a013430790f116ce2d8c2fa8eb3017202cc20a80891b460cac12882d705e60bb465b8cbb043a0a6c0fa874d0eae0b7c0d5864701de322a01ec5b1146d00d601c808d041a016401a8c090096435c68381e11a061a8401e8d0100ea325404b827b19d603b432382710b1602dc1318238816f0a740eb8cce812f012c86b8d0700ea325413881e11a061a840ef8bad029e050c353893280eb012c86b8287016d00f61068c0903c2340c02590d71a0e162c75981df18ce075c5d68ccf078a00f201ac059011a015402985a9038609ec86b8413041a077c0f081d700ea00d40228b91181a30445fc8c05012e300201acd0919da342c01a8c9719a2025e14e86a1028603b43b4407583ae07842d481df00a6070c13d825121ae104c2fa80751932343c6778bb119a6050c017858b08c6016c3e586f300e601e422e861080eb075c2d481df00a6070c13d825121ae104c106858300ea0fdc23e8cd719960f142e98647025901d62c185b100ea2e7c5da8ba90d42069c50d40758b620f1402d8f6d0f821f1c19086f9039a0a740278c9080b300e4046820b0c1e439467a85a903be3b340f081d7175633e466685b100b6011467b83c51eda1f043e383210df2073414e8ce90502324c027c143005e01e2022c40d017100f62d885cf1ec6379a01cc03d007201540228cc1009e01640ed8cb280b3322c0a180330b1a016c3208cbf077e43d4139404f807201540228cc1011a00f41068bff00923acc62f8551017202cc04b864100ae00cc2c683830c1e32fc20d83bf01ba09cc29a877b02361bec09f8074808b00f4019806f007207fc2c6808d041a0784606804b21ae343c0278413050e15ac0eb8cd300b233bc12c829d008a047405d811909120fd4075838d20ee1dc2022ccd319de0a74687825900de0e0c78c8f9b14ea0efc68480b90166103c00f8045023d016607a8d9f1f9e04641748e8d1fa9013e02590d71a1e00cc03783831932053c0a18271091a013c677827b21be06d2027c58d0c2500f601c803d03be07845d8403d80aa2e8c02a803903c6330201cc1ff0b1a0e0c1bc808d041a17d402a8059076e0f0c1de803d0352013c5ff8ba3197e012405c80b31d66103c00b801f0112317c04383f70432017c0a685b103961d0c01c87a703ea0b5c083828b0659041e6638a1f0c8e047c13e8cb6809f0a1c786804f03be2e445d780b7817202cc207801f023e0464022c4eb143d00f602c83c300aa00f464581df173d00f602c83c303fe0de4046820d00aa00f40228bff020e071c65b827f198e1a841068bff174601041fb80b70b62163451b41c781da2e8c02081a901663acc0448c5f07ee017c2d8800b0e8a379a0d3c65b06420fdc2d8829d0392079c0d5410780aa0234106804517fe01641e18ba3008200f41db85cb0b1a0e0c08386a3034e095c65b864b038e19cc05c848917460fd4795838d010e1dc41fb8061064216c46f38c5e834f08345ff83c317460edc2e585f5034e122433981c7808202cc00b80871d4a3d820d3c3c3077a0ee41e083b7034e0ef41e1858d07062a6c4678f8501d22a7c38687b70dde149c7a386e90719069e5ff8383034e071c7c841a787ee16c45ff8ba316c22d942e5858d11fa03a438781a71ec239342e683f50f861dcc1c641a78cf23a94346877d125e04a453c410797fe172c66390650465011602c83c307060234106860f020e01140d3848d034e172c0ef8b9104671a8413882330d4e2a6a119c4a5038f14d405c41b592661c5c497410780b20f0c0ff8289020e069e0ef8bb4820f07fc13d805907860234106810703be2e42083c10703be2ea2083c48d007a16341f182a7071902de7598c5e80b307fc2c6808d041a015402c802b006600f41fb85b1016e2ffc64580b901663acc1fa801f18be379c3a187470ee61eac1c385d109121a8408f80ef8516331a05bc3f70b62163410681df21ae08cc5da8de70d42438a02cc0590b62157c0ff808d041a01541bd80b703ae300402590d719ae041c128827104b23b346468ccb0ad603d46cf811f023213ac75840b780aa02342fa820d03fe016405b85b107ee015c047855f0b1a06a45ff80ef054e0e22077c3790ee21dec37086fb01d601e409f81431916012408c82510516041c66340b78b5e16c42c683f7016e2ffc62f8cb3198a019478f843b197e0fe41398a770fa2184205bc5b103ae300407d8c6080b3069c07781ff0b1a0234106805903ae11f46008c610ba2012c04887c3016e1dcc0da405980aa069c07783f70b1a023410685f503522ffc62f8cb300ca3c7c02c903080bb29dc2be4059884e2ffc62f809116c22d942c6837907ea0fe40e38cbf0b9e322c21d87c10f861f1c0a18cc50f5215943b986f900f60174311838b00f2039433f848b00b21e8c38341a7834e1634046820d00aa379c24d87c30ee60e241fa84fd03ae02e45ff44fd8172300223ec1d718021a8402590d719ad0fde1bd8ba503ae2e8a1bdc1d903be32ca0d3c58d1ec903be07781a7011a083402a823303be2ffc62f81e980823aca077c58d011a08342fa81a900aa07a410c821b01de08cc2e787c30ee60e241fa81df17fe3d6c62f423397462e445cc80fb8096) (ReplayFast.packedGroup 6 0x94c1358e588d7f3a6476042ef802a009c011801d1d5902de05b888682d7066c3e840b7816e206c0b582ef0a823e3c437416b911e1afc0b582ef0ef61d8c445477b8532057c16b8da70ef61ac43d686890e9d1dee3b883e702be14ec395872f107222243ca88351d7a0c3c29788fd06fa3e1407c83250ff50bbe177889a8d7f0bbc05b888f0d7e226c41a877b03361eb4402815d061e005401187cb11161f4629987cc8f9714ec1fa83e70a5e384405380b50e3a2d6428447b9814e30223d6c6b311511afe40b87630ee20cb440487f71026204440a830f02ba38441c287230f1643020b5c88f05de210c05b880b004e005400e80230a823e3c41b869b05ae0df424187630ee220fc41e87fd02d6207c29780a7061e05740ba87230f1643041c288411f0a1f74298811502921afc15d885a85df1eb442387ad0f720cdc0af86dd05de1f443e588a88fa304840918d9711511f2e6cb812306fe120c27b8f8d0d120cdc16b837d0e9e224c2888f91106a03e4187817e8f7302dc40d47ad8dba22a405b881b0ef704bc6cb42ef911e11542268ef9111102de3d680b70ef6226c36e88a9058e0bbc44947b787464062177c68905de217a3d6c8350f4f0c3c3d2c15d0f7e1df63298e6c8ef704fc19684ef0e4a1d8c3b8807d0ef60b04431477b8582219c3ff867f10c901f600a802700460074160807c87931e141e4477188ea3be205bc13f108e02dc19688352196224a05bca151bc61ec419b8127111e226c26e80b7111620d418790cb0a5205fc449906101f2431c42f40b788a202da3b1c4ef17910cb61be8015004e3e141968f988c4719ac31147578a623e5a311c4eb0c45095e0bc82571e7508fe2a084ef047d1d3681190f08e4b1a3439247458c721ab2392c547027208fa28ac5190a2a133a38fc0c314d11c667a2854a8e2f0c4c801471381861c1c6ff47058a52371237dc6fb20922d2a37dcf6f16211bc61ba8b0e8dd302ac05288f68dcf1a8c62b46e184de4042273c09109ce3c7a36ac11f0d870034834469189a610be1d3838507ce0f2470a842e8d031e2c201467f82ba13841c280a701fe1ee233ccfdf1c261644806465f8d1a0f8a28fc51f0835188e08a84a28c2704548634611a0663d021f1c4ef1d39070e2298eca81df03bc34d83e3038628ba2c5c07109be049c3518e6a829b391c62540ef8b16290c309862301de38cc22687dd09de2f2427e8a3912da28cc4628a3f029a246438f80a70c21188e077861303362462309c61301de13bc5e484fd147225b451988c5147e122e22e848a8c2703bc2778bc909fa2e842368a2f147225b451988c5147a14bc05384e100e21bfc1c18f990cd60b1c51146118ca60e142698eba8b17290c4e680ef09de162c5e48a388a0304dc38885011d91162e2c588c487a319ac1e886a6895714bc0ad853d07ce114c7d98ec90ec612ac39586c30f49162e1fa80ef09fa162a2fac15b216237c227ec4ef17da11d42f4879b0a621a9c26484fc8b1728cc22e896d02b6029c5178de514390536077814d1c6515f62368e328ad71a3474e456589c22f0a252c3a721450f8e46280ef094a28747ff8a3d018a15945f68a3308ae0f8c3cb870f12da37fc0738a3900e22f2427889188acb03bc2528a1d1ffe28f4062861f0a6628e42298f130f2e1c3c6ff896c894b03bc2be8bed146612942a784f1097a1b542b58554894b03bc517857d17da3ffc51e844d08e6231451c84a50aca28cc1d3858b059a24622c6c3631f91162e0778fff147a066c4b689cd018641722c0c0a702de1c8c3868f40894b1b0425280ef0afa1f3448c8a43059a28ba2bec5111fae28a451782c30ac915ae51780ef1ffe28f40ce88c5031a0d8422b8a1d065603141bb8c7e8acb1b042528a428a4b19f4292901e8abf0dcc78245518a5e029c0ad8efd1b4d14960958136836b0ddc0da44a5894a291227ec3d92152169477144c789921a1c72b44a581de13bc429885121b9126e0359062891703fc038884f1fea3d0223ec6891d2e18dc356447782b61efa21cc013204a372a1e8cba1173a3e64028847307a11066082847e82ff056c1d482ff02fd0fae26384c30c06148c32183ef07d60f3423b415982b20c1a1fcc64b20fd03be0778f7b145d0fde34585d70d590f362668da9010a1bc448a43c18e32051a077ca41078214944298851145e03bc344879b14660f3432988c50dde11843d887b30f761e3c2ea870f0d220e1451c83e30512307c48c86ad00e212ec76d8a3d217a28721f1c61f0c6228f476f8a1c879b21444298eed0d4d0f065178a3f10a2214c077868909d2388a1dcc52902b63a64703438d9e221e4a1c5c68f04910e1e019905686f7029c782432d8cd6046209ec01d004e04f411f42f389d21ab2176c071074e031422b80e71c1610ca16fc68909e6176c35642a782fa1ec4254854a85131a2460f8f6084e7133c18e819884e30e1437f426380a20e7211cc5351bd908ce20c8e7c843b11ac75741ff9c2e057418887650e4a1bb20fac52b0799071e2398ba08387291436d8a42836b14b479941a98a5e3ada0d3c3330fdd05362368a3c825b06743ee410788ae01c428540f589be04da077ca410dbe290a075c0c501930e9c82e40bb8cc21f8a05bc5270a95025e0ad8438811b188482f408981fa34ca02bc057078601dc03acf150ba5))) (q (ReplayFast.packedGroup 6 0xa7c26184c5038a0adc28c8235069e0cd43688aba846f2dec14f84c3098a071415b851b0a321214243830904ce0c0c1278b7705b208d411b8007214d20960f18825170120fe24084871073052c08d48258b1216c484688178e7e1eac4e548118e522dbc1058b6a8e5308441018b828df712042438e728dd300c413681431c1a06f22d2c5b51ed238d4313446388c61bca2a1c59f1c6d007600e8023019d0ff634d86fb102a1b6458540219a4a00840c6846d03410ece2698dd485fb03e4427409d902a2c32010c18d033a0274010818d1a4a0cc405f82fd034213c479f89f9162223ac52f89a715f6056c05390b71e0a1cbc22e870d15e63f6c070436b8e523b3a04ec09d05fb06346928fff03410a9617e86ac850f11746f241798a1e110a04ec18d033a06341b680211a4a150c6e98131034215245d084f11e7e153c286828702aa02741d58eff054a0f642d285a9052605e4135409d9fa6391c077809d055b2c8c36d8b1e813b027415689c50dd22d3c1d986a318990ab636d88171362240c22e8c4a850f06340d084f10a9e144c288850d1a4a3cfc5d0854906da04c40108dd3027e0a641b588111f6e047c0a5825104763ed41ce82870992019c15a80cf03ae024404d83050516027407782ad104a0ff2409c45d1f7d0ff61fe8c4d040a34da1fec6a313623064627800318690ab61568d191aca354c0018d66855b209404e428786d60db44088fb7023e08ec2a184cf055a0a1c1828fc507f90a1e14381e487fb3edc1ce83051ebe027441288130c1a0ff41bb8d84904b0ecc40bc6db163e0e145a2443d8a86130421e8522902b1bec36e86db1691204e1bb8c388c1b0ddc6c0426b95461b6c55240219a4a06340ed863d0c8218e40ce81a11ffe2e84278836b06da153c2878443099204c415a823b004109a61358269193e09bc65645d995e60e1458443b387660e145a18fff168d0ece58e8fff16450dbe36d89c4813b2cb436d8b3080430dbc2f585d90bc619cc04e836506d63f5c28e8faf00420eca04ec36f013a033c1d9801b07de204a04ec0210136027435e860d1027420c2bf855306d9204600c801f019d202654e8385151d09ae134826704d63282400c3651fae0daa3ffc26d19450ffe6d9836483770ffc0dd42fd8d1a1a241b642fb85fa0bea3fec02d0ff7037c03b47f7988234c41098d94848f0a8c123430182ca0c02208d007018210421cdc39b1d6a42aa3f4c9cf212d06ee01f81ba8faf00b47bb477189ae384a3b4c695205516f624385bc8ebb135c7ef460b87de391224ac59109290dbe1c0836e8143028430547398a6a1f5a35fc6b9202d15ee29d857a8ceb114c7d945bd898a3ea21b7cdfb00f9000e35085850ed20b44001901d0eb901ae17f8e1080d30dbc0ea806900d515ce34585bd1ec10bce2b385730d16177417986748ca314a435f456d8632400a2a9c6bb0ca1120e0a180788377165476381ba872f013437284171e4a3b121bdc535072d025e5f484cd146101f603e869b1f3a025a17bc0c70682060204bc07d012e205c44340979136223c03e8097106a13c40ad848306fe221c3fd88051f1a2f240618ffb1116062e229837a816b13c40ce4097907202d404b889a816b01f442382f70ada12fc0c587710aa61fa400a801d010e008c05a880f10f620a4400873910f11dc603e87fb108e15b42bac4cd1cc1062e266818b110e397c3fd456d908e008c00e856d06c20344729456d910e1fec03e42f7908e151c03e869b025e20e417b856d09e237ac2ba456d85ee025c03e87fd11010bde4238839012e0d8417b889a8947287c146849e84b30df400a8027023215b4251423fa19a065205bc06f01c5025e03e869b1f3901f603e82ef110e2294420865f114a210403e80b7111e096443087630ee22194431844f0fee21c4344909d20b608fc30f88550246025c41247f78ec621943b888630ffe0d140618ebd0f2e1ccc41282a782b6060212cc841114a223c41a8dad0e5e1e5440287710ec6222c75e888880fb0a9c44d8843114a223c41f84ef0e4a066c3fb832d00fa202440a87630ee214b44098811014e0e1426982590dfd01f6277872500fa13bc39287f7002a009c196811b06fa008c16088670ec61dc407f80b510ca2ff4431483f9086229405b887709de1c9441f886f0582206a421c8a510860df400a8023003a1d8c3b880b5100221ec43c8829014e21440cd880f065a021c038887f17292146400887b014e0df43ee887f1811210e15388809083226c153c8a5016e201442088430c3e223c15382ee908721dc828880a9083229440590bf107120fe0978023003a20fa153c2a7106920fe0688f9e907b068c3a54839816e21da41bc4cd1d3d1d1627b87449017221c36e88a8894f049c0ad8ee0854f14a40ad84590186129c27c82a684c314a46fc40b7816e098444386df0fd2226a3fec6db11391d5e27a8f8c816f02dc4524261910e02dc4478261111220d445287fd10161d5c40b47f78fee0b043ff4817859a206a405c15d061e201470887230f16224c1c290c08ffb1f4444547fb8db622a2130c0b704c11fbe1b190888fd30df41bf84ed08ea3d5a3e8c0150702008c2998bc908de11cc27280b31d351f2e1b181f10272421a12cc81b00e2222212bc72510d505e612b825902f11eb622a83b88ef703bc7ca8c1284a7) (q (ReplayFast.packedGroup 6 0x5040ec81ee828305042758f2b0219050633981d704d1047e26c8b1e81db02740768a6f0336042e163892481db03b404e86b9066a2b9c0cd82c7128103b603c83630a4204e40cc86952036027402186b9005e0ca435a86b70a2203b40858bbd1f9e009c65480fd020a257c4ae84e51bba127c512907b07623c6a085c9c900f103b61b185210272066434a819b0566226c35c869520361ad45de8fcf20f632a40828b43059213ac3aa8b490a2a0c741444079813a01e436582bb0d6a1adc436886f058e24e40cd8acf0dbe2b4427b8e930d5901e635c86b5049200bc19480ed02161ae401781a700f1042e35c86b50492069c35b8521025e06645288201066a04260578d5481db1ae4076409d8d72148473a809d01db0aec558409d8d721ad42908e75049200bc19486b719d208c404e819114a2080466d80af83ce03ba04ec12f00f30b1c49c4051844e086c63c82011aa1010e02180498576263a023c2330ec9010e41888350d720ca428889790592270402180471bb6012436682890339012641888351da5011e35c802f106220d402386cd05120b1c48640478d72265c19a81a119e5010e35c899712f200bc19a83630652148409c81991cea0b244e08695106220d435a8fc9008615746e981a28087066c7d1890d023a26e40808ca8806f089c10d8c7b04023552017c30b1ff100ae27b8be28017130c26282b2800f14647f24001800e2d4c0008b6b00163c345af802f03ae07845b88b8100b616c40158b7d0786120c3798321039a0a6414e80b116ed00ae02d800116d63c345af802f09020c8c50b83b704a20a0c241846316ed002e003800116d6120426084c3096e2e1c00581d703c22dc45c086ab0b0a1a840158e91064616a41f08413081610345bc8b8316b60854077402b970216c45a9805b00022dac26084b716fa0f7c01983c30ba21f043e383210df2073403c82bd053a2a341408b768017001c5a98b5f005e00045b584810286075c0f08b711702016c2d885850d42329c5be8323076e1672003c00103be2daa002c5890b62173a001c3fd013900060008b8500062de431a872901dd0006002800116e207640ed8b53170200c40034003801600ac0248481090e046c0598017027e0cbc1458b870b2609f45bb800500022dc40ec81db16a62e0437086a100061cfc14c87ab03aa16b42e6402b96d200045b8800b0172131425b81d902aa00aa005c32f000a00045b884c3098a12dc5ad803700162d4c0218b81211a1cec39e875f0df2011c5af815502861f5c5ae8b6900422dec028827f170e1aac35082d505a20cec491405196f6146426184c516ee0acc14d85c3127624741a18936808f2e045a984c3096e0a2c13e8b870d561a840238b5d16d22ddc28d8519098613140108b7b05660c1c14d8aaf149e0cd455b40478902121c83787d7078604fc5be80510235010e00081db16e100ae5e481a2801700040ec8b70800f162484685af102d0016128826d04de09545af8b8716ee002c5ad84870ea6001c5be800516a5002e0249072800b150c5c1800517020f0c10981ba800b166471b4001838a0004002825104ce09540e485bd16f20ba45bb400580021204015873d0df200142ca858f0b2616245be8b83170e2e0437283d516b62d4c01b805b04ea01dc03983b702860b8c5af4005800208dc002802b008e2df401f8824800b00ac0238b7d007e2d7412e8b8500be00145ad873d0df22d4c00580dd0c762dfa005c6e9037a01ca002c00100561cd4190865b0e7a011c5be803f015e069439d8715000a083c1bb8a2e800f12042438043050a047a002cb7916d201bc1bc8a7716a2121423c8487031e2d7c00282e9046a093c5c382990dc612340f680a707f6042c0848141028a001c0e68e310b7216dc25a878507961252002c1c50986131415a8b77053a001407681ab00160b5c02f8b5d031a0d9211ac485090e0ba413f824c83db120424688fc831f12042438043107102be015804716fa00fc39e86f90e021cec2b0800109022d4c02d82750dd201cc03b8b5f027e2da4057811d051609f45c38b770c8e158a057cb5304ea00fc2408b79041e008447e8b5d070a02ba023c73d0df2063c5ad80470e7e1eac24082350a2e2d4c1ea83d317023a8c2d881ed170d145e01b80010902121c02d82750dd201cc5af813f023509d606c8274808f0004023805116a62d7c0a187d704eb2d7411bc02116d108d60c78b5b006e2dfc11a804700a22d4c5af805b01be1ba211acb7f16b61cfc3d5873d0df2145c240850d046a2e042d885cf076e3a6c1ce423589020f5413a8b53076e016c3fd418f8e7e1eac39e86f9090201340c78b8107aa09d45a983b70062016c03c8483037b04fc37d8b5e831f120402685b10b9e17341db86a11d462e1a015c18f00550006000818f8b1e16245c1863d1701000600087430e6e130c26281c5056e0724015c1bd005600c401d8b5316be20fc5b44001898613140e282b703922dec14f8481031e196c39a80011c6207345c08559037a00fc0188b7d07aa2d4a000c4810002016c0de908d16a616545c083d516f90726128825520862dda0c7c1c90b622e045bd818f0c722e120e4c23716f22dec14f84c3098a071415b8485090e07240e68f73000e2d4c11a8b77049609f413f8b5f170e423c0f1873f17021eac0f6423596f6) (ReplayFast.packedGroup 6 0x137432842678d120054368425d8a3a1b34225406b80d60d5a12cc12b1f85093635c8fa08493110c222861f017e1fd43634247849241c43268e08846f41ec36a42359bd2049c71e423384660c5c18589948467261c1878a8083db426c4f3833313d907364e787e9039a0d1c1a989ea839b0d344f241c98392073468b820d182d07361098207185107266248d35040a358a0e2c4c320cd06f627986891c5106e60cd8f8a834b0c5c08286ed0327371c427418f86c20c020bfc09b01a1052635a86b703490516759800d1e3d050e38e84a9217505061b58108826b057418f8ece82331794434410183a60ada078c10501fa252203cc00f0e0501a615582b8804f13a4013401d86fe01f400e8631089501463be847e804f011c33386a4804704044d04015802a008c4d34015837a008c35c8ad506220ca403c8027025e005435a86b70a3215142c68249157208c46b981190d96297c0288d4300d213dc0784119837a008c00a80270b1a2ae413b80f1857e2c32013c079002a06f401186b50d72144408c80f11f9e009a08cc887110a0a22013c027004606f403c89f9161614443e688eb09e21ae456a831102b61ad428c8545161a03c415f814915721a5415a8a5f1d9e1cac1d18e1115f611bc79f849a81e32b541888118804f008c01389f8808f166c2cc8a1e804f056c294853900f200540de80230d6a1ae428e86b10a222b5444288870622011c1988289161a136c1588b09004e03e41d48e8302fe1c7422684ad1bc614241538429017e111c581404780461ac40de86b915aa011c55c80151f9101e600a81bd00461ae4078813500f214a456a89f906220af48308193157101e609a81bd01e2008c5858511059601e4586413581e200540de858d209903c6011894c808f0d240238bea803318c459940158286005436486cd0c3e06f401186b50d72148428c85110a8a2b54585894d0622057429480f113f204bc0cc80bf11d604d458684db05622c2427580270032133c07c8b03074a05cc22c8ff7086504d644388850d921ad435b85190a22151427b84cf0b820c74220857f0bb6399c58186a516121164329841881e306f401186b915aa0c4400a894d02862c2c19486cd0d6a05ec0788135028a050209ac6b90d6a1b3456a831101e205742888b0d09b60ac45848135004d050e00a86c90d9a06f401186b50d7214441948ad5129a0c446d787cd13f203c40a281430233009c5848105039103c656a8249157208c41a48d6c802b008c35c8ad5038a00540118b0a8033148428c875504e5005609f86c9037a008c35a85110a8a07b42728ba1002a063c1198567202a03c408c8f3f072a006208cc0fd0d9204642978df50e421c6c5818469086e145409182cb1206159458f41199ffe2c92078c51103da139409f80150d6a063c11990150ace0734364861f037a008c3588545084e08d40dc823715f60066272851d0a32144423784231e46046400c80f11d7d08de0ae852f0af61c746fa42358ace14642888f29143e006407883931d7d08ce28884ff04b21b2435a867116ae3ca42e080f10a2900560f6813f0a223e94333801500461ad444287e283db1ae40de86cd027e047418880fd004622144438ed30391073622681bd0622071407e813f00461ae42888b0b1c862e8408e81c98ce60ca47d68cac838b008c0de86b90c62071403e81c90d6a1474288844d100623ec3f1845508a223c477b88f4839318c435a851d0a2201f40e4844d08c2116422f8b17111a2c9477b87e283931ae40e2c70515a906f60118a8a821314a437740238046234401189890d722a0c18783290d6e14845248335037a071467981a3034204bc0cc8201021107160118989037a2a842948a490d722a0c42e885f038a278476786df1bc62a8c3d882df0dde2a3a0e2c6cd004606f4550885d10be0d8c53e86df15460b041448934837b008c52486b915060cd44c4830f065214447ff8bed15322a3c0628457074e41745498bc91e0611cc2788d79033a0d8c0cd8a7d058224d2034c2ab00d106ee35a855c8357169c5ab41a58fc23c820c9c3311f91063e2728a20828b1a54098901b0a8a3e3c76981a0828704c47e782b282831ad435c879d026b3f3c1b8402789d6288200ac027002a0df408c8f90821704bc0cd819280f313bc707404383421e7201bc1a9158d008e03c80430d7200bc194802313b2295c19b810b0d9a33cc01b814114e1042e4ec885910ae00dc5388289021500de32b86df14d629bc5d0846d08e6299c53181a91195008e01b86cd004500de35c807901da0ca401782c705920aec35a86b7006e1b24679814115a2258409a837103ae3f3c693826d1951050636485eb0d5a3d84277819e81db0d0419a89ee806f35fc01b8d4503ae349c136825519523f3c6b640238d720ca4017807905921adc0118201004233f466d821b199a075c12380ec80471ae419486b7004633f4632822103f6336a076ccb904aa33a2011c6b906ca0ca40768c850046357c04e81d70546348a076c6b906ca0ca435b80ed028231c410d81fb18e505060eb82a318da095463c40ed8d720d941108227004635040eb82a31a2a09546a840238d720d940d884b3004606741448a110182240a04ec2190442353a03cc09d01da15240d186b900f20d8c09c869506521ad428882b705662ef47e780111d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x28440ad812b067a04840e489028827117c0538f3883931164230845f03922cea13dc025169106ee0738025091203bc5a481bb01de0c640128ae902ba240c13d80a51e72118422f81c9963e1ebc59641bb825e151435c836102ca394c72f828320f2292c452841309861a3c3498631087e00240e481ba88272b4419d8a7084f7240c59d8ae9014a11640ae8f388393051413d83fd0391044608890b881cf00944b0842d004a07cc256842d082607cc7ff802506c604e40f8858d0a22148430f8bed033202fc07387830e3a1e3c59d8903218a2c7a073c8e115b2039c570442d804a10b2209c02512c21254012841303e612b650890cb15d1125601282e3085b2584209c02507c70b04568430782721d6a171c1a3219d0a6e0ed869506c63e22100c6d30d6e080212ec25d0d9d0a0e1b08db4847b39841b084cd1ca506ee1b08165060d067e3298fd90e41009681b802482071d1474b4025804a015634483e2804b12240cf81a3004a047400a82671d2e0cc4318805502f606d40698935020a316c302892080ab068c21681f3219e1422012c19f0d12122402a817b004a07cc00e879b047a194c3bb895f128224940a08954804b01540bd868902061d3c35a819f004a06ec33486890f3617ac00d801d06ca05220ddc48910361592081c29b0af500960bd86890912432c16087770ca615ec01286a70e9e21840dd40558346158424a8413095a067c0d184950d121e6c4a884130ac2122473685eb0ca61ab42ae84bf05c613ec081832b19f20a0c07780a5006a301c67d80b90dca18d431f83f519ea33f467b85af00a913ee1958c9285c7194c24480f91e9a0a2c1718e510c2a33e467a8bab02ba0f0c49f44958ac21224867857488270ddc2b0877d0f7e05741608ab0833f146c2b1858b03e6122408e8267066205ec0cf81b5092a005474b86310d121e6c4a884fb020a104a27dc931123624b449580c708aa13ea2c5c267066206d400a8e970c621a243cd89510b1e0c5c2c5458f9262246c493892d0f5a24aa2c5c6890f3625441338331036a056c73686530f9e24d22b1c51b04ce158c0f983630a13067c28489170912047407f84128ac7146c216c563217e14242168585926a0aec49c442d81fe42fc344879b12a2005474b86310c3e14b47368653092618543cc850502ba1e3c1608aab155a10b455445638ac6244c15d89108ac70b1c16089dc8a3712242b1817b0966007411e86690cc61a243cd85eb0d5a006c25d87e31cd2146a14dc65302f6122482886290c5a00744e3829b061211dc40c457b82f612245aa801d0acb009477a4563891215842b185650aeb007411e86530abb14642ba423d804a08f200ec381003908f635385d70bbe15745ab823c8aeb245c3df815d13dd15962b08365108a20147174563896612d6344813906c6406c2c683d30c6201f2259c4b51159006e00d8013010e36fa0d9c4b312bd00960d98013004a06b408d82928ac34144318807d0d12398431686290ac21a9c42289c68ac318e4828414382b61bb40a187ce8ab323447c388dc879f13dc3448545025e35d41328daf0a1a133c1e787ea8a8708dc1b5451b96ae3a5a28cc30f13dd05b607c816d1f0607ba28bc01503e114561878a568a130c5c18f44ff8a2606420b9c15b0a5a05cc3a08614898b0c3c57344c18d1204e41b1872520363b4a25ac2c111b912ce1608ace887f14dc21f44ad861e2502254c3171541128e4e385530bce15fa142c2f7050a1caa24fc2c113d1125618b8934821736bc289810a88f311e45a24483837a2d0223cc95d059a2c22073c07108ae039a234c7091c21118e06290c4889705741878174847f0d8411f443d863203ba21bc45308ba2c52073d0c50f2e1c3c073443382be1acc1a882488853030c1d384571d7105260a48fa0884705bc20cc70901d10f7e3048e9680330f7c00c440d82ba1c5a00cc40d003206f4535868d1cf610643cd8893163223f40a08a0d02720d8c7d58e2e8833257416b8549023a005454e81f1062203f40cf84138652324a206cacd12ba0b04584413b802a3a5a040c3630d2a04ec09781990f7a146c04081111d2a3e32205ced9216d0ff630c8a2687f711c404285ee87c34154159401980320f7e0de90371cf50f56225807c80332b9400c83d503e62d1a00cc5490032067c73d8ae5217e06f2044d0790011006600c8e7b07962b9200cc08912ba2b9400c81bd968a1b7c5844019912639ec8289027066218a43168a0d112226e400c826f138e11540de8b18811325745848a0d159a26e40448a9c87ab1b0473d43d39c5e099a1e5c57517d1071635c81c48763115c2c541c582ca151c1b08e61038a36d21cac4ef1c3d0e4e7f38e7f1b850de61bc83931a5a085460e43938422084c61e437998aa34ec1078d8e86e310942514079801e01e46e5436b89e2066c097815086a714cc6db434d80ce1304291843d13c50d26009801b09ee13cc043434790ea20c41878884863f2a2c078c989061e2a0a011c0f100462422185c6dd15490c06289830485bf00c402d85b11e2d0b4625d84bd0b91015e0198056857f0dfc1c0844300f90ae622182b19f02028422242a38a560eca14dc013004a046c7de42898eba185c78742858a76243a141c1f920ea027c0c8427f89ee194c5f14275803e00440594273870a116c743426f824e) (q (ReplayFast.packedGroup 6 0x5cc090823304fe1b742628ae7008600aa13fc121046e05ca0e8c1b302e604840e8827f0cbe14b4143c15b0ec613f4077828911ba2af45288ac111ae0a1a144c15b1b5a125439587b711e909fe3b184fd0912230450089fd014e0e1432f89e9067e13dc3b184fd0bd639b41528eb5017231120e8c1b3097204840e8823382e604840d9843d046e14b436e82a1159d05ce0d98121004a05cc1fb865f04fd05ce0d9802502420a240b982330cbe1d8c2098ad31662154448342338ec6280c46180a7046505ce012812103660a24209840d064a00ac57580438ca605cc07c804288270c3c57543258a5a158c150c32501f20a82206c0250242284a1fbc40d14250a261fb865f051209fe1fb8a1302b62d3455284d1062e09fc3e7428987ee197c1fb84b903a33e3c098868d04760ad407b85e509ee17ac08881d103a60a2435581690052128c145866903ee3742206cad31f0e2a921fbca130a5a2b4c483849501dd0a8641b828983421f7a119c763140613f44ff838509a6230c22e84f707ee212c42485eb1cda1fac32989c71d76282c2368e548367103432f81b304660a84144851a881b06cc11982a10512166c2b24289868a14b407f86dd21960b04842828915623bcc26242a1846606cc012896321962baa11bc6dd141d08ce09081b30efa15720dac0ff046506ce0908025036a06cc36e82a08367009409081b50dba06ca0dac1b5046e10620dac1b512c60b1c18541b5881a104c4b181b51425104e11d868d0bd60cc47e686ac881b15244b183fb8582158a1e6cf87159d0a8632f82a10efa257c3ae87991bc63c3c50742a186860d144ea41b3824206cc3b184fd1cda194c21e858508ee127a11bc65f169907fe053819283d713242f583fb079906e61098c068243048424481eb037204bc0cd8daf0a260644132846d046e3a9a0dcc12f033636bc2898191017e0994236844d1cf21d8c27b81b91d1201bc7ad8e6d051607fc21e8593180d07fe47a88f10d2223ea0f5c121004a07ac15081ff0dba13445528aeb1e860aec329802b15a50e8636e890683ff2d345738aa103fe424c56742a185421b7415081eb0a5a15ec4808ae714de1acc199c0ef02ba103477d8fb885430484849812103d604bc01282a115d62b4c1878333120e13dc1b38aeb02ba104c59884890bd6044473687eb0cd20cac07783fb074235ec6bb80a516460ef479c42a1804a2d320f5c121091207ac3b3835d01cd07ae01281eb05421b7456783eb85762a82150cad3045b0aec55241eb824200942ce86dd045a226444d80f702ca13dc2a384890bd6169c29b8e9f07ee39b42618669138e1af40f583ea845b1b744808b39159e29bc0468b2b018a188419f86850bd614f423d87eb07f62c7426983a7218a1e4c3cb87110ea20a84116459d8b5a16745a684d1025e13dc29685eb120e2cc422f854b0f761c3c7a0806f02aa3c0407c8273164516b62ce80f7114e22a42d3c12f09ee17ac0888f2d07d2119c7ac8ee7088a18ac2648f7c8b3b2d34268852d120e2cfc5398459018a152c3dd870f01ca164e05280ee8b1f2cc436e8b2a80f7174c78a807a8b0b164c2c241218242197c2c781210b37166c2c24193832605ba2cdc76309fa164e3b184ef0bd639b432986690d5a0fdc00d8957115a206c4aa80a709a60e1422e8ebb12b211b4263458f8242197c07f81210ec614b4736865305821d743cf8785158213f446e84d71f822af4322838508ba393a2c5c76309f9028e3d080a320d915862f484f30fcd048601281210ac21b7409084c512be1e94573457b86860ce452a456195d61e9c4b14121804a1584090857b0a361b741638aa08af720f456945618ece00942b18121804a158409045758582257a2b1c56315a515962b085638dba2b3a2b0c2c10a371b744af441992c60b0456944039bee0d3426743e184fe050a1abc419081908ce0da83730a5a0dd43e44147828e037c0b841bb8a5a122405388090805062e2328676826b1dbc38540d58d0a14f41ab812b01a90486160896281cf1a3409883e0804b04d4012812101ce08cc00a84890ac228440ad818b0dda1a5438e86d10376378c1988fbb1e0e050a0ddc02514e1062e7c3802515a104d601281211545039e0c5831701ce04d413d84f1004a3ffc5e481f30a363e1c0dd451b8576279a0c5c0e7026a09ec2788121004a277c467815b1ffe2f240f98a9714ca414c0c58a90895b0e9c227878f1c5904d609080250a5a12b428d85611546041418b8a1104be07cc09a8ae88ac3048400a81f10a370484012850995460aec568412181ce0484284816309e20d7c012842d095a2f247ff8a1114ca056c28d8e850e560e8c7088b2c8a372b840d48adc8a1312b4073812106be0094296842d15d2057412f8335169213440e4854b0f62378c3b08ecf14220d8c80481f089f718c46de44ad804a240a24ac15b1b5a0bfc2b6412181ce04842788025092a10b456886b904f62844481815b1b5a04ac396872f0e1a12b45968fff167610446ff44ad8a7e11ec2378f3f163e2cec26983a7210210a224ac02515a2039c09084f1004a12544818a1117921544596449581ce0094097819b04ca36bc22685130a66064405f8903165a3ffc73c8b3b01922c7a21fc4d3202510b61878ae884f7066c70e41bb958a236c0d48abe824309ec01281bb15a2) (ReplayFast.packedGroup 6 0x6440a40bb8276046408981f301da02ea09dc01904bd046617181138032067a05dc0a3003228444b08903039209ba051c019169102061bf838107a9009e2c685170d2a04c41b1901b090213ac7c68f93022a0554042831d010100660128027003202ec0898ba1014619046e940a3974211b4226853117da01e43b180a3023204ec0ad813d062e2a4c53e8a9904b22a3a09ec15b027a01ac01b413d95820aec549413b80f2237415d88d082331d8c0518a01174211b44608a09011a2762051c119174211b403c8763206e028c09d813d0aa206a4564413d95860aec54a413b91be0aec4694119974211b4226853117da01e43b184ef1182046450189ff141603ac4ed4119802a11f2089c4ef0ad628343b18b270a5e0a1a05dc4ef0ad604b41528acc80871af40ac857e8033009402180bb00322d0c05dc4e90ad502660608c648087009c01280430176026481b81128177026481b83eb0ac502660b08119027614a436e809915a6028c1858963067a418204cc26701760cc442e8099103104ee2ba856310d202ee27485450d1204ec6d2813d017504660b08a0f09d21b7450982ef108a1a2409d8da50177040c05d4043804e068401281a70232010a0d3c12102c3006456582c112b5046627b866b022a184c311814f1d4a0b9a089c30b0576158a081c4e90cce179a07ec44f1c9101e633580788193044c1bd4099862e418203ccdfd04fd011e4e38e6c804f040c012802700f20f3c0cd90930afa0d9c3f9807d21320262013c025020601e406480270cbe14c427787631c862fb423684b301fa046433580470fd903f62988bed0ec6104c575896315a62cc4591815d025201c427083d106521d62013c53117da1d8c19684ef0d120bc401380151b4a10e43308ee481930094081895d0582197c566407981fa14c46d780fd0a6203241e887631c862fb423681190d1a04e46fb8ddd00ce01e40684119834e04641608160834f22b446e82bd11a105864928957011a256208ccac114a202345634117a0f60582023c0470d4d03f606488fd01fa066c53587630afa2c9c0468b3281fb25741528acd0ece0b1c54e40c9a17e03f40cd8c9d017e1f740cd88fd0ec615f43988b27166a10dc0648b1a81fb42fc4b181191742113411b8531217e1d8c5f6811716462a9418b80fd034d045e5d0866b173a045c7cc41a780e216041638a94823342fc5a3410382061b740128103023206ec27486c105fa1314360829903a20d9c121832915ce2a8412381a684870a840e8c29903a2257a116c1650a8e0a2208cc103004a1b740dd84e9090205942a3822d025e0b94480811904ae2b3c537868d06ba37dc15984cf056e01941218245055609ac8508b2b0cce023435e8b39069a032c24c903a85cb0fac150c12f04fd08b636081a30e9615d42b14103854213a408182fd05ca04bc1508103045a09fe335827e85cb0a8408184e905ca0bf62b5856285cb0a840818963057a2a94090c66b1cd9040e090812f0d120b9400a810282430b8c17880151d2e18c403e812085cb13a4335811505ca188a173cf530d550b963098f54854300945a38025054240dc152c2c112b90a8625a8acc85131a34201427f8c26045431181ef1ea61a9a135c4810e7214d40cbc6bd032d092623590d4846f42fc48341d18d820fea0ddc6c1036739ec5a1412189d236943338120824b111403e4121802a3a5c2748da50cc21f8c42e8819057a21b2051c3171549010e00c8b42804b048405184f11792010c01284890366240c5088a71165a056c060808d014e3eec59d8de50e5e11b422e870d163e03846dd83ab00de3c22051c0250086074450840258242010c01281b3014613c41328bc9046d028e02181bb024900960908043014606cc0128265046f240c5968a7108da023459d40258366028c0908043004a240c596896114e202341608b3b15a20d746fb80bf046e0c2418b826b047637845f6848b163d08de07f80a70a5a05bc0c987210e462c7c375870d0ee23fa407040a382ca04842998daf0fa2010c4818961087a03fc2378b1f11422f2425d84b708e614cc2968233167619dc5f3835307d218bc1c186bb07fa1dc40518420846701c407f84570b26108a092c04315d2258444f88a3024907460da8960824b0b0477883390d66057418787830e3a1d8417385f90f7e0b9432387210dd61de429684d70922164429e86590cf21f6c341865b0d8e42442d98125212906ee16389608367010c0128b4e834b134c227842e833f0f8c4b0417385fa0daa0a1c53b1d5504de07780a5120504860128815008704840d981730086067c3b181d102b60d1409b831702861bb4329871d0056378c15380bf062e056c376871d0f1e378c7c3855915823a040d28ac71b762af209bc1d1026e197c53e4137868a1d8c3428dad02562a4c46884fd0e561e24396815b0a7a11ec54784d308ba04dc38881bb15320e9428183e508da09220e8c9e1062e04143b18a011182029c0c984fd13f9067e0b981210366010c11b86dd068a12a40cf83e11541067e1e68aa08087010c32f812103a2010c0cf815b0ec613f42968e6d0ca608cc187828904fe237455e8e111b8e0eca144cac104ff0a2407742338a5a2ac456d8adf1b5a185c1d9419f8ec613f429689ef140223044fe815d061e39b470884d3070a067a021c1d10366))) (q (ReplayFast.packedGroup 6 0x4601286db01c2058c465801103a20094051890702b613c40758fff1792104447d88f503020f9c14280f50e5e1ac4478879517da14340898fd701da1d5a008c0a3002203ac01284d50a5a0384278890711823ffc5e4812f033623ec6d7826511ea39e4289844d07ce23c40b38191017e39240d2879100de1754814836a82c7009407080a3120e0614468835f0225028e05180e182c603ac07081c903a214b40da41d1866e40f20e4c52d03e63fec0dac15b1ffe10440c0872b074615b407740e182c603ac0da815b02f6004453989631f760304278872f17921c3459880a71bfe37940708b3f089a11740378b2307563c246dd41a787da3a6a0b1c0eb034e058c4ec81ed13d207cc28c89ef02ba07242788bc903a211a450041c9804a0b3448b4163845e08c42788163025e066c6d785130a66064405f8233061e145456f81c91ffe39e43838ae3095a2b6a119c02509aa0b0c34f8153156203e40ae8614846310f411780250a5a3ffc0f6823103e214443588bed04660b344928335066508ce4a08ae304662b6a118c025059a24e2117ce61050607cc25e861f03da29447ff8bc9158e417c56041ed858600920e4cfff17922b8c0e48ade83a33ffc5e48a09140207260628dfe838b0ff420d41a794260ddc0d341bd88ae142a0d3c02501d614b426a804312c613c40cd8265179239e42368b3116462cfc05381ff070a03e40d386fe837703e40d3c06f06d503ae00888fd0022006423c84f101d6056c5e48b47164e3ffc0538b330352030c229855e81d7004400c84791d862c9c5068b47033609947ff8e7914d611340758b32833f13fc6d740eb81d62c620c2c2c9004903d617b80c701ea1cba0b0c2e11f09056622985f4827b056c33a40f18a4e42ba017c02f01e1047e2298e64823314b43b840c989d60322086c46b0c1503ce36f802480331a6c00c40bb8c5a18a4318807d0afd023e34584c680b3023c02c40699a8631e41138d7280231f7401286db002201a40cd8a1302b6241c2728ba1179202ec226846d16620dcc59f80a701863c1205dc01100d2066c509890709ca2e845e4846d166206a459f4069804a1b6c008896300870b34012402782ca14c42728541090208ec09c835d055e009c35d822e806f10ac11385a4804f010c34b8068802314c42728bc91ffe389c03e802706e202ec0cd84a1022a19b43328f850fb204341c18e21002600443f180f3049e046401b8309051d00de01b8a09140227bc860852f014e05743c6872702e90466012811385862372079cdef20b502ee01284e517923ffc71380a3025a2e84226813b058629445608ac701d62af2051c025059a22b2013cba1089a389c7ff84e517920054013819b0146009405d80f31ff6104401b82a7062e1cbc5478a99152603d63ca80fc806f009401b867d0aa236b40958b2501ea2c4a079ca0913fa280407589d8806f27a401b8ac08177230446e88f511f623c47fd84110cfa04ac1d384df030a03f2051ce271ffe13945e485310a8212040f98f8d1fae18b41da800d002e372c07983f2804f0094096813b1fe500960128019168a028c00c8027174211b43ee813d033611cc21681191421028e08f80bb004e1f745d080a3003211cc2368b2d15a204f40cd811302562d3c2558b3a827b0064051819e817702ec00c802717421134272813d14e209ec508815b1bca029c5e48b2c82ab29944eb80c5140d02ee013801902aa09ec46480271742113429880191d8623cc2a68e2701750556013813d8a62071c09bc1c5025903a6038845701d1046600c8903165a06a459d40a3804a00645a280a3038e009a051c01914e2028c00c8137023210b209bc1370146009c00c813b027a2cba09dc139027504f609c80270a62139400c854f17da1134236813d0276006459e80eb164104f609c890502771a541b181f10b1a14847d18198826f028c00c8b2d169e006450880270a6213947ff8e270a9e2cec22681a90177006445f88ef11f2056c1d380c705ee0f9c7d840a3803229c408f8019165a009c00c808d0a6213942a7846d167502663108462804f00645a48019004a06f4051802700322ba2013c0192092057418780bb013204bc2758019004e047c0e48137165a3844391870d0c2104de00c8027023e14a416d8b1f0dde1ecc1d181370895047e00c8902804f006401380bb022a1422013c0190176026401390488133028c00c8ae9013202ec09d81150032028c04c81ed209210b45088ad1120604ac2a881c9165a194416d811e8277006405181a1209210b41948015209204f43a7838b19d1026600c80a3085a068405d84eb09022864194813b0d2a3e3400a825f14221b3c4818e05013104f6551823115a104ee00c90468147006405181f3000504660f98b4e821f0fb416d838f08e2043c1d740a38032028c284411380322842076c3a501d903f61f380fc81db187c21a40a381da02ec00c8113022a028c2948a11000629c41af8ad11b5a1cbc6f1870d0f62240c0e486ef1f7e2c7c05382db1659044e00c8025090503b600c80ed0d82000a076c019169e03b40b280bb0032009435c83611cc20a0c11e8a4b097a18c405f807d167606f4481824d022a19b47018a2b165903b605d8019004a2d0444b8895169613ac08a836111fe0a0c1268a6d0c3e18c43368b371456417c59440bb8176) (q (ReplayFast.packedGroup 6 0x89c6bf8b8f05f5013e2178bd71736089c2c1805f06dd00ee0778037007603ec02e403b806e013c6c78d5d190616c402f82191bce10ec3a3876d050218ec6c580dd17b2077c1b5803a8503363c2d886431b2a01142fb86251b0a1b042c3830a809f02e41fa80ef006e0c3c31d82df03be00f402d81a7034604fc17b90a50b62160c35185cd0f821f0c3e383210ee61be47188387053a0f3c1e2807b009e037463e8c7918ba0a0450b42f785d640dc12f403d97ae2f1401e8b9a85bf03bc1b382f10566160c01d834d05be037421d403b80be16c407786a3146a17341a587c30e6e1d340d1814b07d60bdc01d908c861f03bc01b808105860f7c17581ab04bd0c2e51a869b1ef100de01b83b303c6078432080ef061e0c2c04a8ee9028a33340db8e551d2a068a1d9c03703c619042f582c9007d0abe22583b2806f0abc01b8c3f03c62f6432085eb0856362a225c02119f50abe3208639055d10f609f81a28877231c00888ae8873301c06c8c64886f10dc61d80d918fd10de06f80dd17e510d60108baa879f31fc10c8d5885b70cfc16d83ce885f0d941198bda85b710ec0a2403783c60784320863901de0abc16d87f70be600dc19a842d8426016c088831986320cca109cbb904262e4a157c2bf0bda17ac7a880b904be000c7d786cf099219dc1ea8145055d00f62c1803c822317cc3628225022110ae06f803e8847144c28f407780b601da210cbab180e037c67b4419844a088c3fb8f810669104e27484f30645103601189288807010c17543fb804233320f4c1a121c9017605c83f503d23acc1b2804d00b90fde10b825e87e706843a643ed9ae230cc1098d208403353c1008d45045231c21f5cca3193e081c655417f80ca05fa1f2c2eb062e097a1f1cb7316da2e245c58005878600121bdc7eb0bdd0dce1b9837a87ab00fc1ea846108ae2ce21eac3d515de116457842f786160bdc1a582190ffd0f861b382bd07860e1c53b87c70d46174a0d5c1ad03550f7e17b836706160b0c02f836b06dd01761b3830b057a0dac2d883c300b90f5658f86df16390f3e69882071abd0f366c38d47044e31f206dcbd51726036c5cd43b39b2a35341128d7c875f0abc6a4403d8d4600f21d0c0651e3d0d361a68bb8857b0af46c2438d9b1e356c1068c3c87130dcc1c4438b8cc602ea1c4cd8306f70f145e94373877a0efc5eb40878f36021a179c003007e18c404480c5018207b41798b3a86df097c34d8a3486d7160c2c48d2e86cf0c1c6c742df86160bdc852834b043216245e280dd078a0b7a1b2cbb917b20d361038bc486973454689821918d90cfe1598d8a867b36446ad82211901085e1618043842e008402141ab8d123a5c35387eb0b9206aa19bcd91044e3202100cdb504010cd66418bf3042631b2199cd271afa0cb61098c36864b0b8c17382131b2a089c641431d8d9e416c30443198042058a18bd05107bd0c3e1728d4c86170aac6a643079a5a081c6ad42fd8822276217bc2f119050bce36f8a0485e331b41038c7285df2f145ed822117350bae52f8a6f0dba29ca021c0431999085e17782eb1a9e085c6af42ef9aaa35fc10d8d4485d7089410f8d4085cf34c41138c6c85cb30941098d1285c731041138bf285c3362c16dcd2b042630ea164cd491782037463842c38586353c6a0822118e10b0e161809d04363212161cd5f044e31ca15ecd29040e355a159cd59040e34aa157cd8d044e31fa155cd13040e3502153c36f13810a96475890305431b6c483429ba09e2c72144c97712f61b744b9428793460a1c36f86dd13850a1e4dd86db137d0a1633082ea84ff3c0c05a8bc884d7269c4e086df1379099e4e089c50db6269a12ec5bb0b7e1ab212cc2f30d4d095e47583a1120100fe01f88ea849b163c57d41118b6a04420c5c18b09763cfa0e9c6b90d6e2d5c79081d306c901de0168076848f12ec25e85c91da1091604d9000833f066c0cf4243934e08f64de86dd138900fe48186df120100162ca803f071240bc00242378b5e16d46a542338c0e3ba202ec05d070d08c6318825c845f08bc4c88999067e262a117c99313520d2c4c641cb839608ae115833506862662115c971067225ea0cfc12f033d07b60f68a5b0182031c47241ed917a27d406289d283a3074445b80c7115d074606080c312e9072e4b98993069e26a20e4c351068a2b520dcc0110a5e2bea0dac4f1025e386a0d3c03519f5058e67d81b9197104065438385150902ae00880a50156238a079cd31188208146af40ed81821c7a075c1a9160502be34b8100808733f410d8cda8023010c008402583463332008c0f3004a1b6c00840198382178c2d54011834e00440b184c50032058c07580ed026200440ad8a6f169a2b9c0e88fbb01821a54057822a8033004400c8a0e82c700440b1801103e62d320d3c011120100660798018822717dc02d85b5043604460e58e350c49006600c80ef01d6044c0da8011034e03b41958319004a1a541b1812f05361b442908199039202e40a28eb31db612ec08841c98d4630f20dac01902260c1c07641a7814a2402089c019002a07c401280110225061605c85350add060600781a682cf1a641c68ea082c707b4567411385920b0c53d40ed804a00441618ace8033004400c881481d7004401286df12bd0386296852f164d028e723826306d5) (ReplayFast.packedGroup 6 0x395430e404580c201ec022405b81e610846138021043e0102029c1d7002d00c61c48068804b005c0ec8017000a076c02e80530c7e097c01f803100ee377c17786a30049014e02e8081002e076c0d78005009e014c74b90370eea14840e984bf00b5014e002863f002e076c3f5805d05d6014c02f8ddf072e0bbc19e83c300e9017e002863f00bd01ee1e28d1c80ef32045eb80dd1b11009601280b880af015c57b402587ea105c01280759b0e31f41108d5680c301845c94073802208f202bc05708b6114457740699b122f541e18d8080c32f141028bb8802f005c02ec6350009010e1bf83810249005e02180051ebe020400b8601036218fc05083e5062e0c7422383af097a13246d58fdd07a9005e002863f057e010c7af805d0c3618040d880031dd202f45cb8017001e3a7c043805f8062095a02ec0050086180430e804f0005010e1fb8043000a017431e863f057e06aa02ec21705d501665fd8c39091a310a02bcaf1089e2bfa021c0050c7e0afc31e804300b2100c02b404380ae010c12f4057800a18fc15f863d0586097c02c805680b7068c0c840598d12079402786ad0692091a02bc2c305d5013e2cf86ae808b34b461e82051ab501066938d55040a30da01bd0eb180d00c621b80da800b001401b81d701de00c411982cf1f023cdc6fb8058806300140ec81db006e075c0228d2f1b1e2f640208d9500620dac2d786a302f617343e087c30ed61cdc84682511a7e09541368d7119560aa432583f91f9e35f414c82d70d8a0dd41ad4045800a076c32180ef006e075c02b8769008a41d4122817f0e960d7423381a30172374c3fb837906661a8c36286f0808b001401b80570ed20a640ed864301de07640eb80450fee0de410985830b5e1a8c2e687c50ebe016c6e9804e80b70a1c00888e905a610f421c4045800a00dc3b481d903b63dfc02280b91bee11c40d0829b1c722eaa02bc0ef000a00dc0eb8057063a17140ea8017001a07e414180598342058a02bc037000a0b7407781d903b6075c02b81d5001a1fdc19a83790426160c2d786a30b9a1f0c39b82eb048608a4008833311d60aa405283ed182a09548104057806e001407781d70ae2171477480031d3e013e0d181628083068467d4037800a00dc0eb877a806f00140eb8041006e363c05c83f501de0014027861f03b218ec2178d8b078a1a8c0128cfb057a068c026813f1d6601ec06e8c82809f02e41fa80ef0c8601140ec83e117b10106002804103b2187c01b863b009e02441d081d70166110431880ef009a0b6c183837300a7000c854829a809f010431d800503b200dc0eb80ef060e0d3417882b3078a0374351807b087a1d32020c037000a190c0eb81d901de02e4022836507ea0f82006c00d092d00de0ed8004805b02547774025878643641c34005800a353401b8d4b0b0603bc02082e5184a077c1068bc11a821a8c012802d18e23e046a782370b9a1f0c3e287730ebe41646a38a1704a20b541ba83fb1a8900b6016808b01b2015c6a38a1700a616a412887d700f61bd437b83b70dfa1d7c1cf82d507ea00440564025827e0092020c037000a352c5ba8b730172013c05082331bae3dfc321804d008211c420783e51a8e2f0417d83c304020a6a027c0ef006e00146a58d4d055635040ef804b17823acc3518c71034e068c09f82f7013a18ec6a482c9078a01ea01ecd591e9e30ea01dcd7901be30da002c037000a00ec0278d8f007a3e0415783e4807b30fc0d88c83007a077c5ec80d90d4610ec02b82271b0a36541be8a170c0e3cdc179804708260972027c03b000a03bc01b804f1f02370483a857900b2077c02e805b00be16c42c18061005a1a8c2e687c10f8e0c8437c8f73053e0a740348073014a090c0d5826a80d304fc0d1900519d101862c185b118821a8c08885cd00d21f0414e83211c61017e02d8d91022235ec0108cf880bb3e045ed83e5044a10d45e840599f0203bc1bc87f7085a0dac2d880ef1f021fdc6e085f10136018406886a3084e17343e087a90c4e106418c404f8076001401b804f03be016431d8f3700ba016c21b843b00be16c42c186a30b9a1f043e383210df23dcc14f829d00d200b403b83c500e604fc0d18cf680d330cc17a8c3680bf32041118d7b19f20bd40d08d6f031e37dc14e88d911aa1b7446f405d97ae2e6c06d85b10b06017c351843b0b9a088c3e08bd106420bd4718829d1799016601b80050076013c0ef80ef00b20f9417183370b62160c35185cd0f820c847b98299053a01a40588e6d007e0294135405997ae2e6c5ed858300be1a8c1138a34809f03bc1bc803d81de0cd402f836b0b621a8c51a85cd08320c943e083331e6e0c8417a8e31053a0fb201dc00501de00dc3bd838d03be00ec6ae8bd9187e016c351803d1b2a18ec6c583c500ea1ff201ec21b022610ec36080a5051100ee01d800501de00dc1c685b10ef6077c2c186a30b9a1f04190803d1ee60a7c7a4802121c900f65c9820d178900ee077800503d205ec01b838d0b621dec0ef803b1aba320c5ec8c3f01b2016201dc0050ef6077c0778037071a160c01e805b0d4628d4161863b086e0f3c1e281a7087a01ea002c0ef006e02e41fa803b1efe028411980951bae190c777804d0082103c233814507ca00140278bd8800b0f3417383e300ba0014640405d8446)))) (q (q (ReplayFast.packedGroup 6 0xc2409880eb004e011400880fa82633ffc0088113035223aa07dc11104f62532075c32b008a009c0f9801101590336298813680fb009c7ff807d07290246022801100162bea031c09115e501160318027065207cc02288b111660aec45a4045808a03ac005802700c60ca406680151ffe03ec0a6816703a204ac15d89a5133e1a240984167804e018c19480eb019a0aec4b3414d802a261c4b289850d1204ac0e8813187ce397207dc98305762672075c02700c60ca406fc1f3131d033685f89c0808b018c1948063004e07cc02289a6812323ac066894c810f0e1426983a702cd018e04380df1cf2009c7ff809101d61f3403180fa81d7021c06f8e79004e3ffc0a6809081bf213401340878122009c7ff80df01d6021c4cb89b512f226b44d3815f01e9018e288850d09e2009c7ff85410d2a04c47eb8f8d093618b41da82b500c609f474a414d938226d445d89ad0762243207dc14d134d037e07580271ffe01f4048817b00161ae40ce80b901a613c407d8c2f1d2e387c319863703621fe4415882d01be208207dc091004e3ffc0e881f301d6021c07d814d938226d445d89ad02fe263a07dc9a5116a26344cd899f032a0642075c02708ea3ffc0488087001602e40bd80d3136a22ec077841108a602a45fa4091812225a401383cb0655024604880eb004e13bc41488271c3d03ae013809109de03ac0cd80fb004e13bc7ff807d1c3e201c160882281f713bc2608026812325a44e0819b0122269a075c81f103a387a024c79f0a0a1a02013c0490022009c588406b88ea0992013c32f0092053407d802700160c240ae80eb02b60044475806b157103ae00889f8804f03ac01340fb80160124008802709de0f4407d8197128620344078949115625141c284d3014e11742f58e6d0ca619a43568ebb128e11b4047419787a20044584800b1cda194c0b7c75d0f421c9c07f8011061205bc0558a2e82bb004457d414d8cbe009a02dc4d300b503960618aa70e0e02a40724049938a22ec0a68087004e13bc00589a7121a065c4b48345035626d4236858b1742153c4d689b9201e143c22e80490652265c0ae898f06d21a140958d99086613241cd415d805604c40ae828b216501260d589b50b1626b422e846d00162e848078345035e262432f8048835f02e407780a9188e312c17482631d6a3a4414941ab868a13bc2c589ad074e069e72d812b0ad6263a0cbc265033e36bc23a846d017e14c407589ad136a26e40d2806f0a85065622e84531355053645d814d0655064e5ef8e471b31057634686ad0d52172c32981f4829b269c4e2813f010e009c0a6819d12d239e42be89ad094a26d20a6c027029a0b1c4c4414d8ece050e160898e81f7162c01340eb836a0a2c73640b18912004407f840c804f009c1524087801626ca013c08b004e2c42040c14b0fb1009e045802700160c240408ba10fba066c4d38afb13f211b407540818102022c01384f100160c2451780b9134e02ac57d8b0915e6176422e808713f206a40ad806b03262c0c55c80f908da05347104087801609940cf801908da02fc03780868103022c013800b0612269c57d847504ca27e40d4815b160638446dd871d017e297c6f190b4804f022c4a6808b004e002c1848b11134e06e456a8afb0d6605740538e110e3a1c8439186eb0e1a03ec23c8ba108ea020405840fb934e057423d81190cfe050c1c180b1022613b42f687e6810301c47f0402781162c34045894d0116009c1658a8a804f022c0058309134e2bec0538027022611b45d0847901f603fc04081ff00de014c05840278116002c57d89a7014e02e4443830908a606a4088819508f219743368027015906564d381a90222114c053808101fe01c40b780b10e4211d42f686eb18a21a743ae4191874e137c29f812b0cfa14043ea417f89be030c292400b9d86002a0a2c011129904964e080111619044e4da8011160504464fc801112d103ee133801113f21a7c23b40df88ae030c6448bf5041a31d206dc1d3048d03365868b03076227e2058c2ad15e5002e3b1800a815f13e43628aa6815b0b1455c400b80163c0c5e4819d097a0276730832a81230044166890c8017002c0c5862f0fa215042998f3f096e11942aa819d097637640668f4b0c060d4c045832b0d7622141f48be71fd60ff41cc8eb32069002e0458b1101163c0c0ce89a7054a11cc5d0847908f601f4237894d161a2c0c57980ff0cf6115c03881bd02522ae40058fad0ce60474658407b929a23ac5798ab900e201ea045c011054d021e5848af31606069457d4081929a269c07f819302de01dc5798721025211d427686eb157204641ae823b070637cc7ab407b8252029403bc4d701fe0f040b74075814a0d5a034c351069e274a02fcb11039227e202ecf8103290116008897c8033066c022400b8272269c29680ff09c62214299854106120cac0b2835d047628bc47580a502de1c8437584930232194c1c180af0016154c0cb83fd0031016e295827080a713b4797404589e23a22012c0111219005e590845d165d001600b81d9000a18d431f8053004a3d7c00b806501de0114001825f007e016c7e8858d03aa159c2e3805c80b7018468e80df00b501160778017000a18fc31a8053004a3d7c0ed804f0fd60dec02e8045053600dc010827680bb18fc31a83a10812) (q (ReplayFast.packedGroup 6 0x64a0f2c46d1c86143c7c0821c83bb3ffc04541db8cca434a0e2c449088e12ec7754033806607120b4c169060900261b0800883b3239c00e88b483ab33dc605820f197d052e0a581a283a7089414f8a4c83a325fc0088a7e8393001402ec05d134e0c344cb41c58b0e0ef42d79030837b047c389410d98b21a7462a401b821a006a023c10d008d06d608681c4835f04347b341ab821a0ff20d4c10d07a505260868148832f04347764195821a2f9a0c8c10d0d7d05a60868168831f04344e3417f821a36aa0bec10d0afd058e17081630422085460d4177862a269a0bacfa70ef505b60348a6113f5059e68f820f1861058e69c820f18a50326064816282af22140088830828f18fc3bd41398a223c72099c96f0022291a08bc3bd17c1043644380111069042608489d114b20d14529410982120d0456b41099ed627c2082ce91026103de32a85fe812339b482880910715036e57b8011135d015e06d805681cf082c63540e381c62fc410a8c6e81c708441078bf681930324108820f181d03265ff82151985027604d80a11b72148a01bd0eb1e7a00da04cc15b1cee3c3a04bc52d1c0204146e4408f9172007447f408d8976132c0ab40838186064203fc41b1bbe1072028c0ff0e561cb41d1871b028d00a63da871b0f660e8c3d88de302b603fc0938e3f213e05c200ec05100520d840f98e6105061a3c3188117003a092c083818e803b00a4028801d011101460ca801115a900a600888850a92000c0088029162100ae3c081eb1cd900a600888eb1016152404b84f7025e00ac01481b300a2020c14d40518a9201440ba880b02ca08e4126845f014e120404b812f0a8e04243dd870f0bd639b409987eb0272199c35e857f0c560fbc83e8523017e126485980e2805300440288a8b1016025c27b812f0a92041403f829b0bd2043401487e7090e0e0c7128e87172e117c1c8824c80ff1524405846104e611fc126865308ce023a015c011012e01442a4817500562ae417588eb101613dc0978547160601fc0d98481013205dc04e808d049902662a48011053602647458108810717a4124405180222c44008819515aa1d9c55c809701ee152403c8e7b101605fc175807f160600a414d81090f761c3c2308549012e01e473d801d000a04bc0b6805080ff116406286211dba1ec43c787790862140c0b3402989ee17a4780808300fe00a406583f11c9500ae27b869b025e151c0be868d0056374c1ae82b70b32039c0ee85731c6e07bc35e8499019101e603c8002832b152416b81750a92007413c800482ff0044475409d88e214d41c7849d013a19840e2409996222bcc581809914bd05f67c7888282ef1a2c1d64097812e05f40bb814482fb15240d180970e9605d20bbc01120962a2a0bac01101f6001418f816f86222b520b3c68506aa430a0a6c011161104860088af2812f00740908089012d04862a48003012e05143b3814d024239ea0a6c011157204a4588868509ba14a429c847b01fe17ac73687eb0ca611fc3ae8645089a1e6403787a30bde0eec5794097802228bc00e8549000a0176008831315a9002604b805d001102062758080810f113c04340e588a60392099c5dd04b102761c0809c8087010c099413f802208aa09cc687050904de00e82948263007414b412b803a0a42087c01d051d041e00e832e81f7007419340cd88a60e4a064c13904590276064810e80f719bc00ec00b003a03aa022c62105d9007600e804500ef2c4400889c4808b1b74022830901de269c52f89f90a52056c47580a51dfa42da022c0cd00ee04bc07789a70a5223ac74f8e6d051607ac0f78af300de118402286ee80ef1b7404e89a7003a002c0778003129a2ae4094830911d602942f58e6d0ca619ac584816f00f601dc238806f06f5036e57984550225027604e80cd8db2049204ec0ef061203344a68a5f134e27e40ad80fb06b20272066c7670655027617f87e4811f382435385df011d01a619c8068812319a476b401b8fa61a2400d8e6d0bd61d3c334877502921b3406d401d812240dc048809d0036007400880bb8286243200dc5eb003502760489037001600740d18011121a0274867898e813b0b0400e40918122007604e90370199006e34a8e6d0f36006c3ba86630cd2007405d80db1d2d02760668689020e02742f58e6d0f361dd43318669003602ec82d8e9710e6036a04ec0cd0d120272083c2d7065503360668a2e81f7056c1d48261201603e458490c715f503ae0758b0a819b033409240eb802226f2066c0cd0123004404840cd80160cac0668b0b134e14a426d823f11d602fc05282830c62044c22c8718819b27e419580cd06be2ae409588eb134e002c585815b0a520c2405281750e3a0e8c6f187b302fa3b2408480bf022613ec57940cd93f225344758127134e002c585815b0a520c2405281750e3a0e8c6f187b31c7e3b246f480bf022640e457d4091801609aa03ec1290cfa041a022c7bb0e1e42b2013c5110851002e0228011145e0cbc19580eb008a02440138309001601f413d8131026d01f60228011101a01f44a5400b808a0044013800b027e033407d847910fa01f207dc02701d602447ff804500220c2407f80fb026e056c23b81770ca61c747d28de31602129c52e4137808a004441d807d13ed03ee85f812481d70cac0228091004e) (ReplayFast.packedGroup 6 0x5bc0bb8f3701921fbc0014177820e05bc3bd809b1bee03220b7c107003e1dec09082f50aee07ea0b5c10701d90486083825302410016083800482cf253428d896282c3158c55c40d182de269a027c013009d00f601e80d1042a082c61540fba04e03ec02a9027000a0d1c0d44155803a269a08bc11717be36641e18d9c822f045c5ee83c51b35045e1df811682872f1c1068b94824f26dc0088b0680a32c2c26e89a70a5201dc088812702b6297c2058359216e030400180cf04de014411a845916122bec089838f0ac104d67ff81128267114c09940e9923e24f41a7894e8093029c297843f109e0e14024407189c201c409a80e8826f38ec08c40f78662141c0e6404181ee0102099c52f014e056408f80f90f0e0582055c4f11c4102a605580a880b311e467f8058804b009404b404b809639ba06cc36501b208441018bca82632c14476845315f902a645a80a9133904ae23a903e81cf039c09582150422305a095c32d1a4d03260d080c8812b02540db80ec824304ac04b411d832e1dd203ec07d11d5045655c82c51299043e4a48011121503de0878d17041e03da087c041041203da082c5fb0c3903de0208c290406305a027c04f0c3902c66c980b1041e1a7c3518d3c81e703cc0b3820904063082076c13104d2025a073cd351892083c6be407580ea1044460403ba1ce00ec634406d897612fc03640d798ee0bc410880d681c70cfc071820b0422346a071cd69040634e206ccbb704162efa06bc0e718ed034662982091ad1032e0658c2d042a35aa065c20b04123152050c541090214c405040c781da282c06289da816302c434f8c5681631a7437340af8d460de2050c0a10c12073c0fc409d81c60cd204bc0971515024600980b8810705fc040c6350d9d01961bb800480c3115c0414025863605da00dc0910035002e360800b0b16022a005c6c10116004c008800b135a2e8423684e50a6201f40f289b5004a04446d7890d0286002c272856a804b0e9c0088345034d002e00889ad00260794360808b002226e4277807d08ba00440098385004a20c4030811308da15f40058e43033a2434287807112f20d0c0c9818d088a0714264862b035d0186269838500fa39b432982a30f3e01141e44025802226241c2807d08ba0044163890d105e20cc012800b136a0184088819b033e04bc05f81a500de36c2030c3e709a60e14295845d068a3f2c05780c301ca1e5c3bf87870f321ccc1e38401054603dc0c1400b89de004c005846d0afa390c132850f02220d1403084c907361832030c4451f6e0e740108d98804b1b04008800b074a12c425783a7022611b40238e4304ca143c0888433132e3c9c012905506d901163cf878b0f321e3c1c2852b1fda036407e403b82aa23e445f80c7119100ce08a81db0a6213c41b880811b96043c7108ed4804b14441804013816223ac781801301ae11bc13f8763004a05ac0898077019e022c4a6804514bd004e077827f01963acc0c48187031a071c009816b0a6611cc00585410a9e11bc25b84bd1cc63a6c0c0809d0a3a0344181806500ba0adc00583030a6611cc2a784b7004a0fd42a0803b0ef6018431e8635080e00ca01dc46f004a11cc1fa800b03c20c8c20f863500662f441ba81048067002c01d822f014a30ec6208c3d006630e2082cbd11782074c5ed40cb84fe061c0c680130d8501fe008831b1515004e2398ba104fe032c23983e91eb20094299876300160414009811d1dde06dc026807f036a0654242805d1b6e193c324813704b604cc0e881e71ac2355409f8fac823b14cc2398e2b0c6a062a082c3e90a6611cc759846f1d35035e6ec84bb1791033e09089ac8163009405840759ee20bf2012c763024a0094166807480fb004445d402580ea2f24278802480eb01d43b18b0c80eb01f447580ef019e1d8c5e484f108e62e8423c852d097a14cc5f68fff016a39845798b0315aa01c422b8074819f2f24278894c80fb2f24278890d1e062f2427884bd08e62e842998bed1ffe1d8c00580b5116a11e44cd899f1cc201c423d8457132601f40c6906b17be035c16c8bd480fb1f2c03e898c81631d8c045409780222622000c81100022e341038b6c804700e47f7804708da025c2be84ef0ec6066c08e80cf09920eac1cd80b10046041465785d915f50416475810195f6117457940b1823a26044668a89150e2a1408080b108ba32ba067c09708da390c28782b8812f00e4023846d04ca2a2c09282cb1299019e1088c22807311b401c8533016900e602380391fde2c2201cc09700ce00e4023846d1ffe044458689a716222bec4758a5f0b16029c06083591ba62bcc1b6845d190e368462340978912019c2788039008e3ffc26a8111134e2c4457d88eb14be06e40ad80a7012e42dc545872b0e5e0e8c2ea870d1be203e4067848f0ca604144098af2820b13c408287e6819f0e0c3f385d880cf11b40ce80a1057212ec2ab403988da18e40e280b50136143c01c404783ba026c2368047019e019c72a81fc816b153c05a855483cb00444d941dd83ba12ec2648fff03ca18e4356808a83cb11b40e241dd88da11142878e4303b9011e23681dd1c86143c7ac857d033600447ff81b1138a25e4486834303ca111c30382c7008e26220f2c763136615f40cd890d117611b45d0818d03ca26b4807807108ba))) (q (ReplayFast.packedGroup 6 0x3bc0678059009a015c00783c5077a0e7401d8bbb041e2e52013cfef005a00642368013004600c47218027019e13b47f187490bc20f5c03d4027805a00c47f7846d1c86011c01c802708f201f400980328063143c10e846d005a01f40238019002e004c05c810100ae03ba016c019002e024401b4021801601da00cc013004214c401880cf08da077c00b8e910122006407781e10059006603e81df0062033c00980210a62143c236804700720ae400c81e10976132435684790067269c57d848b129900c600980210a623a44287846d075613b410e863907b1009e0cd8ffc804303bc0f081df1f6a11b400b81e10042004c02581df00fa390c06784250062009c321402d806200f406583bd078a050c5f240279f0200f4065845d06ee1a8c57c402181de11b40f0801317da109406781df0062075c0168021035a00940e081bf08da153c0e284bb006601b431582b1004e05f2010c51d004100b60098bed084a033c0f0846d01de077c02e80308043390422240178c7a3ffc2368013002e3ed40678ba11fe218d40e28f5f0086008403e8117005a153c72180b5097613c40c384430a3a00d40e5813f08f20104074402d974200fc01681cb04ca05740a6848b0289010e2ab8555097605e2020c48b02b900ce31782d0804f090402f4017812203bc0ef8017002604142368ba10026005c77f80cf006601f47ff81c51ebe0084013806900821174362837515f9005e019807d1ffe11b400985690b46167c31a81c521a23d7c010802700d2010402780670d8a005a019c46d0aae155425d850f0c6a110a017c12501b61b7c57d402780ea010a00ac04517da14440f8400d808a27e4022800d025a01f43ee8013134e0154067815b026a04cc57c8061156607cc34a842900660052006cfff134e0114067800d033a27e408984f100fa004c0708055004e049c5938061038605648168ab4804f01f4009806515f5003602289f91ffe044c03e89a70026038402a80cf001a2c1c0328af8801b033c1d389a700fa056c00980e1008a01841d8800d038604f40ac806500de048c07c802f021d003603e8fff00260154067800d15661f3434a802680cb029c08f83850f0e3fb2022c06501023ffc009804500aa033c5868afb0226137c29d83a701062c242ec80870c3e163455c867d011225340cd819f0146139c3dc88ea811311ec0948dcf0231020e02a8b0d0a6204ec6d7811480cb269c022c081019e0044022898f010622ea022c011019e02040328fff0226004c4d9819b033e1f7405f88bb13720694037804502e5020e1b180111ffe1634085811312f2187c176890c8103020c00880810d3609aa041c1551615020600889c10022020425a898e810340dc00880658582243200fc157023a007c02a8064803f13dc04b801f03e6412c4a6401f80aa007c002407f8d4e1ab4345818e8063041c0184075820e051a034c10701e500f6083803c80cf041c0584065820e0192031c107015d017e083816880b3041c0ba4057820e058a020c1070081013608383788087041c68e403f820e3c9a01dc10717a500de083877a806b041c181402f89e20542016c13f00bd003657a88e315f227cc57683b112890026004803f0022004c7ff8b0311d627e40de8afa80131ae400480b91ea2003430d861901050036004803f0342041c05c800d00223f4481c81ed18ca31a401a8211005a317a004c107007e068400480110d7200dc021809b005e032481b81e103be053c0468e8d1e1a1b44118810703da00ec632821517dd00be004803f034200dc02181f70d720204083809b034200bc00884bd09921a3c349817f0356168c2d085970c6a18fc0ea83d9179e015a01bc10721ca00dc31a81df1d1a416a021c03f00121ae40218fa70d9d010e08381a1097a1334344815303fa02f42b480c9208a049414690e0807f041c044402f820e06b40d88036801300240bd819d005e01540088fff1cf2018a004c009020e02240ce4009820e0024088402f820e068c00481110022253403e8011034600bc09281f3015900be052802f029a14b407f8099066203ea017c1070d12029435c854509d20614603807f02ae19ac0818190803f0c7c01780d0800305ac083801f007e013405980930172004c02183f3034604bc759819901ae10542a380011b46038c13a8e6d0296048406c82f90c9e0374127808f03b20d8c150403f820e010c071801f0172004c73681390846016401080d701da052c06c80dd007d0166083801f0172010c00983030391010e0838095003f027c0098e6d003e01a4021863b0c8236d404580a900b20492021c10700d2039c00f809f00261dec0d88e6d02c601d432180671f023e9c83c8df702ca0664007808b0086297c0988355157101d600986390bda36d4152808b020101a6083801f0ef60bd40904067820e027c3bd803901a601d404e4059820e0de4798869d00ce043200fc107013e1dec79b81f920ea1824050800f003e0164400819f023603b202cc1070ef607ec2b481f9001e027c00980a10bfa41d404e801f036239b40738149054a0164084816d00d2011c0634059820e067c02e811b00b1027e083877b1cda05bc07381771e6e07e483a8609013e000c36b80f682ef041c3bd8e6d000641e4064416f820e1dec0b781f91cda03241b0800282df041c3bd8e6d0136) (q (ReplayFast.packedGroup 5 0x2dc09540098222000c002801100262bec0078113037a01f2000c07d00020014008801d1616001c0098afb014e003c089812500ee04440ad811f02b2070c099871d0f0e03e40378b0902e2430423d84d5129a0e0c2ec84f108ea02ac1ed8ab9074a0352000c00500220074585800700262bec007811300fa114c05383e7037201dc00485311612002c0678e7908ea066c4a6800d0706005c202860f00021e4c00a40018dd61d7432985ed01de00040ef83dc802f0014008801d1616001c0098afb001e044c22980770f0e1e3c00acfc714bd003605381371fd9002e0028011003a2c2c0098afb001e044c22980a700b600cc0dd804880130014008801d1616004c57d800f022601f422980a7024a36bc5f6894d019e1a8c0384007800601f40028011001a005c002801114be13b4002801100122ae400381111c321cbc3ca872b0f1203040098e790bda06e457d819d014e02140664009800a0044003800903e6006456a4009800a00440064007800a004400380151571001e022806b000a004414c8055022a0492002c005000e04440048077008a39e40014007934e006c003898f000a00744de8055001e39e40928113019e018403e40098012269a003c007134e07cc00d4007800e04444cb815f000a269c4bc8003001e004c08989b31cf203d40674007800a269c001800b219e01da002c9a7000a01dc003800b0341001e00f8006800b001c0028111003f066c001400582f6068400f8997000e269c0078013022600144d9401f81be25e400389a7067600744de819b00fa04440078013022626cc07280ee803b15240014007934e001c05d401b80ee00260058002800f000c4d38021002a0672002c3e705ae05ec278807d08a6030c742872f0f2a3f9c07e8431074a033c30f8bed000e14447c6874f07fe1b4a001c00504be01f40758003024a09ac36f84db003a14a40048ad502223b3c07881411bc600bc06787b10f5e152c22c8b028013000c00480ee800b000c344879b003e055c022801a800703ac00280cf0486007403e8073000601440158166800b0014230807c800b008c0b3802700f2001401280ee804f008c0b381b3000639b4329847f01f23a9c121801d0341008e26c82eb0006090c039801d0fe227e43d983b90baa05842b58e6d09d2194c3ae81b2803311bc57d89a713f2005c0ac813301f20534008807d02f600640d080eb08be3b7426887b10052378c4a68e7d09ea156c55c4019801e06f408940178226003e00b846d005a06c40078023024a13bc2f5807f0c0e190a007c0ef001e006400b809103c6018a007c053004e3fbc0168019002e11b400982330c72) (ReplayFast.packedGroup 1 0x1400880010006001c0048077001e044c52f801100262bec03e8453014e03147e387910f2e1e2438790c10706002c06785d90a6236bc864894c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24116 : (runProg 6 (evenMask 217) (s24116,get4 s24116 0) p24116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h72 h78 h84 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4012 u72 72) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R (R Z5290 u62 62) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,(R Z6918 u16 16),Z1964,Z1964⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z181 84),(R Z4572 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1341,Z5605,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7140,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z475,(R (R (R Z4896 u62 62) u72 72) u126 126),Z475,Z475⟩,⟨Z1515,(R Z5771 u96 96),Z1515,Z1515⟩,⟨(R u45 Z2308 45),(R Z7377 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3375⟩,⟨⟨(R Z748 u16 16),(R (R Z5117 u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6430,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z7776,Z2522,Z2522⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4130 u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,(R Z5435 u86 86),Z1164,Z1164⟩,⟨Z1993,Z6943,Z1993,Z1993⟩,Z2807⟩,⟨⟨(R u65 Z239 65),(R (R Z4722 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1368 28),(R (R Z5645 u62 62) u126 126),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2204,Z7200,Z2204,Z2204⟩,(R u28 Z3067 28)⟩,⟨⟨(R Z511 u78 78),(R Z4972 u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1542 u62 62),Z5815,(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨(R u109 Z2327 109),Z7435,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3454⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R Z5151 u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1781,Z6758,Z1781,Z1781⟩,(R u113 Z2554 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1287,(R (R (R Z5501 u62 62) u86 86) u126 126),Z1287,Z1287⟩,⟨Z2041,Z7006,Z2041,Z2041⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z308,(R (R (R Z4782 u62 62) u72 72) u126 126),Z308,Z308⟩,⟨(R u28 Z1419 28),(R (R Z5685 u62 62) u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2232 107),(R Z7302 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3211⟩,⟨⟨(R u28 Z568 28),(R (R Z5010 u62 62) u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1580,Z5854,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7492,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3498⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1851,Z6797,Z1851,Z1851⟩,(R u113 Z2613 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,(R (R Z5550 u87 87) u96 96),Z1315,Z1315⟩,⟨Z2067,(R Z7054 u16 16),Z2067,Z2067⟩,Z2975⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4856 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1487,Z5735,Z1487,Z1487⟩,⟨(R u43 Z2251 43),(R Z7326 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨(R u109 Z657 109),(R (R Z5054 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R Z6233 u16 16),Z1614,Z1614⟩,⟨(R u49 Z2499 49),Z7603,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3589⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5245 u62 62) u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1888,Z6858,Z1888,Z1888⟩,(R u120 Z2666 120),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R (R Z5296 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1979,(R Z6925 u16 16),Z1979,Z1979⟩,(R u113 Z2725 113)⟩,⟨⟨Z194,(R (R Z4616 u62 62) u126 126),Z194,Z194⟩,⟨Z1351,(R Z5611 u96 96),Z1351,Z1351⟩,⟨Z2155,Z7159,Z2155,Z2155⟩,(R u107 Z3031 107)⟩,⟨⟨Z484,(R (R Z4911 u78 78) u96 96),Z484,Z484⟩,⟨Z1519,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2312 45),(R Z7383 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3393⟩,⟨⟨Z755,(R (R (R Z5125 u62 62) u78 78) u126 126),Z755,Z755⟩,⟨Z1754,Z6574,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7782,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4152 u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R (R (R Z5452 u62 62) u86 86) u126 126),Z1168,Z1168⟩,⟨Z2000,Z6963,Z2000,Z2000⟩,(R u120 Z2815 120)⟩,⟨⟨Z263,(R (R Z4732 u62 62) u126 126),Z263,Z263⟩,⟨Z1400,Z5654,Z1400,Z1400⟩,⟨(R u43 Z2214 43),Z7257,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u43 Z522 43),(R Z4981 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5829,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2333 45),Z7454,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5156 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,(R Z6768 u16 16),Z1807,Z1807⟩,(R u113 Z2558 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4250,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1302,Z1302⟩,⟨Z2047,Z7012,Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨Z321,(R (R Z4823 u72 72) u87 87),Z321,Z321⟩,⟨(R u28 Z1426 28),Z5692,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u107 Z2238 107),(R Z7307 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3248⟩,⟨⟨Z592,(R Z5015 u96 96),Z592,Z592⟩,⟨Z1584,(R (R Z5866 u62 62) u126 126),Z1584,Z1584⟩,⟨Z2435,Z7533,Z2435,Z2435⟩,Z3517⟩,⟨⟨(R Z958 u20 20),(R (R Z5212 u86 86) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1859,Z6812,Z1859,Z1859⟩,Z2626,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4494,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1319 28),(R Z5571 u87 87),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2080,(R Z7064 u16 16),Z2080,Z2080⟩,Z2987⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4865 u72 72) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1493,(R (R Z5750 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u107 Z2271 107),(R Z7344 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3322⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1621 u96 96),(R Z6242 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2507 113),Z7619,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3599⟩,⟨⟨Z1045,(R (R Z5256 u62 62) u126 126),Z1045,Z1045⟩,⟨(R u109 Z1918 109),Z6870,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2671 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R (R Z5310 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1985,(R Z6930 u16 16),Z1985,Z1985⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u65 Z221 65),(R (R Z4686 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1355 u92 92),Z5629,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2177,(R Z7177 u16 16),Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨Z499,Z4924,Z499,Z499⟩,⟨Z1525,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1525,Z1525⟩,⟨(R u109 Z2316 109),(R Z7393 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3401⟩,⟨⟨Z772,(R Z5137 u78 78),Z772,Z772⟩,⟨Z1769,(R Z6715 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1255,(R (R Z5472 u86 86) u96 96),Z1255,Z1255⟩,⟨Z2020,Z6968,Z2020,Z2020⟩,(R u120 Z2821 120)⟩,⟨⟨Z272,(R (R Z4755 u72 72) u78 78),Z272,Z272⟩,⟨(R Z1408 u92 92),(R (R Z5661 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2223 43),Z7281,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3105⟩,⟨⟨(R u107 Z548 107),Z4986,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1572,(R (R Z5837 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2356 109),Z7458,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R Z6774 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4362 u62 62) u86 86) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1307,Z1307⟩,⟨Z2051,Z7022,Z2051,Z2051⟩,Z2942⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4836 u62 62) u72 72) u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u28 (R Z1437 u20 20) 28),(R (R Z5705 u62 62) u126 126),(R u28 (R Z1437 u20 20) 28),(R u28 (R Z1437 u20 20) 28)⟩,⟨(R u43 Z2243 43),(R Z7314 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3260 u128 128)⟩,⟨⟨Z613,Z5024,Z613,Z613⟩,⟨Z1588,Z5903,Z1588,Z1588⟩,⟨Z2483,Z7579,Z2483,Z2483⟩,Z3543⟩,⟨⟨(R u84 Z970 84),(R Z5224 u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1875,Z6848,Z1875,Z1875⟩,(R Z2652 u20 20),Z3816⟩⟩,⟨⟨⟨Z159,Z4512,Z159,Z159⟩,⟨(R u28 Z1323 28),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u120 Z2087 120),Z7086,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z2994 u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1498,(R Z5756 u96 96),Z1498,Z1498⟩,⟨(R u107 Z2275 107),(R Z7349 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3328⟩,⟨⟨(R Z693 u16 16),(R (R Z5104 u78 78) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1626 28),Z6350,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2511 113),Z7701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩,⟨⟨Z1065,Z5267,Z1065,Z1065⟩,⟨(R u109 Z1931 109),Z6886,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2681,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4114 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1160,Z1160⟩,⟨Z1989,Z6939,Z1989,Z1989⟩,(R u120 Z2763 120)⟩,⟨⟨(R u65 Z231 65),(R (R Z4702 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,(R (R Z5636 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2200,(R Z7183 u16 16),Z2200,Z2200⟩,Z3047⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4964 u62 62) u86 86) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1533,(R (R Z5805 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u109 Z2323 109),Z7416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨Z776,(R Z5147 u78 78),Z776,Z776⟩,⟨Z1776,(R Z6732 u16 16),Z1776,Z1776⟩,⟨(R u113 Z2550 113),Z7797,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4208,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1278,(R (R (R Z5486 u62 62) u86 86) u126 126),Z1278,Z1278⟩,⟨Z2029,Z7002,Z2029,Z2029⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4765 u72 72) u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1412,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2227 107),(R Z7298 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5000 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,(R (R Z5845 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7475,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3491⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1840,Z6784,Z1840,Z1840⟩,(R u49 Z2591 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 Z1311 28),(R Z5541 u87 87),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2058,Z7032,Z2058,Z2058⟩,(R Z2968 u62 62)⟩,⟨⟨Z354,(R Z4844 u72 72),Z354,Z354⟩,⟨Z1467,Z5722,Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R Z7321 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z617 u92 92),(R (R Z5040 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1592,(R Z6037 u16 16),Z1592,Z1592⟩,⟨(R u49 Z2490 49),Z7599,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3561⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1884,Z6852,Z1884,Z1884⟩,(R u120 (R u84 Z2661 84) 120),Z3830⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4556 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1327,Z5592,Z1327,Z1327⟩,⟨Z2102,Z7119,Z2102,Z2102⟩,Z2999⟩,⟨⟨Z459,(R Z4886 u72 72),Z459,Z459⟩,⟨Z1505,(R Z5765 u96 96),Z1505,Z1505⟩,⟨(R u45 Z2299 45),(R Z7365 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3357⟩,⟨⟨(R Z697 u16 16),(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6414,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7770,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R (R Z5275 u62 62) u96 96) u126 126),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1955,(R Z6901 u16 16),Z1955,Z1955⟩,(R u49 Z2700 49),(R (R Z3978 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1100,Z5291,Z1100,Z1100⟩,⟨Z1965,(R Z6919 u16 16),Z1965,Z1965⟩,(R u113 Z2718 113)⟩,⟨⟨Z182,(R Z4580 u96 96),Z182,Z182⟩,⟨Z1342,(R (R Z5606 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7141,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z477,(R (R (R Z4901 u62 62) u72 72) u126 126),Z477,Z477⟩,⟨Z1516,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2309 45),(R Z7378 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3378⟩,⟨⟨(R Z749 u16 16),(R Z5119 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,Z6434,Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z7777,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,(R (R (R Z5441 u62 62) u86 86) u126 126),Z1165,Z1165⟩,⟨Z1994,Z6944,Z1994,Z1994⟩,(R Z2808 u56 56)⟩,⟨⟨Z247,(R (R Z4723 u62 62) u126 126),Z247,Z247⟩,⟨Z1397,(R (R Z5650 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2205,Z7218,Z2205,Z2205⟩,(R u64 (R u28 Z3070 28) 64)⟩,⟨⟨Z512,(R Z4976 u87 87),Z512,Z512⟩,⟨(R Z1545 u62 62),(R (R Z5816 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2328 109),Z7441,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z5152 u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1782,(R Z6764 u16 16),Z1782,Z1782⟩,(R u113 Z2555 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1292,(R (R (R Z5506 u62 62) u86 86) u126 126),Z1292,Z1292⟩,⟨Z2043,Z7007,Z2043,Z2043⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z309,(R Z4783 u72 72),Z309,Z309⟩,⟨(R u28 Z1420 28),Z5686,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2233 107),(R Z7303 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3213 64)⟩,⟨⟨(R u28 Z579 28),(R Z5012 u96 96),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1581,(R (R Z5855 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7513,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3500⟩,⟨⟨(R Z934 u86 86),(R Z5191 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1853,Z6800,Z1853,Z1853⟩,(R u113 Z2614 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4480,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1316,Z1316⟩,⟨Z2076,(R Z7055 u16 16),Z2076,Z2076⟩,Z2976⟩,⟨⟨(R Z375 u16 16),(R (R Z4860 u72 72) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1488,(R (R Z5736 u62 62) u126 126),Z1488,Z1488⟩,⟨(R u43 Z2252 43),(R Z7327 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3318⟩,⟨⟨(R u109 Z659 109),(R (R Z5056 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,(R Z6234 u16 16),Z1617,Z1617⟩,⟨(R u49 Z2502 49),Z7608,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3591⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5247,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1889,Z6863,Z1889,Z1889⟩,(R u120 (R u84 Z2667 84) 120),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5297,Z1104,Z1104⟩,⟨Z1981,(R Z6926 u16 16),Z1981,Z1981⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4644 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1352,Z1352⟩,⟨Z2170,(R Z7173 u16 16),Z2170,Z2170⟩,(R u107 Z3033 107)⟩,⟨⟨Z485,(R Z4915 u78 78),Z485,Z485⟩,⟨Z1520,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1520,Z1520⟩,⟨(R u109 Z2313 109),(R Z7386 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3394⟩,⟨⟨Z756,(R Z5127 u78 78),Z756,Z756⟩,⟨Z1755,Z6582,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7783,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4154 u78 78),Z35,Z35⟩,⟨(R Z1169 u24 24),(R (R Z5454 u86 86) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2006,Z6965,Z2006,Z2006⟩,(R u120 Z2816 120)⟩,⟨⟨Z267,(R (R Z4741 u72 72) u96 96),Z267,Z267⟩,⟨Z1401,Z5656,Z1401,Z1401⟩,⟨(R u43 Z2216 43),Z7261,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u43 Z531 43),Z4982,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R Z5830 u62 62) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2334 45),Z7455,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6770 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2574,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R Z5521 u87 87),Z1304,Z1304⟩,⟨Z2048,Z7016,Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨Z341,(R (R (R (R Z4824 u62 62) u72 72) u87 87) u126 126),Z341,Z341⟩,⟨(R u28 Z1429 28),Z5693,(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2239 107),(R Z7309 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3250⟩,⟨⟨Z602,(R Z5018 u96 96),Z602,Z602⟩,⟨Z1585,Z5867,Z1585,Z1585⟩,⟨(R Z2457 u16 16),Z7534,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3519⟩,⟨⟨(R Z959 u20 20),(R Z5214 u86 86),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1862,Z6814,Z1862,Z1862⟩,Z2628,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1320 28),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u120 Z2081 120),Z7069,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2988⟩,⟨⟨Z406,(R (R (R (R Z4866 u62 62) u72 72) u96 96) u126 126),Z406,Z406⟩,⟨Z1494,(R (R Z5752 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R Z7346 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3324⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5088 u78 78) u86 86) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6298,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2508 113),Z7623,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3606⟩,⟨⟨Z1058,(R Z5258 u96 96),Z1058,Z1058⟩,⟨(R u109 Z1924 109),Z6871,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 (R u84 Z2672 84) 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5312 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1986,Z6933,Z1986,Z1986⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R u65 Z225 65),(R (R Z4688 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1357 u92 92),(R (R Z5630 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,(R Z7179 u16 16),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨Z500,Z4925,Z500,Z500⟩,⟨Z1527,(R (R Z5794 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u109 Z2317 109),Z7402,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3412⟩,⟨⟨Z773,(R (R Z5138 u78 78) u96 96),Z773,Z773⟩,⟨Z1771,Z6722,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z7789,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1270,(R (R (R Z5479 u62 62) u86 86) u126 126),Z1270,Z1270⟩,⟨Z2021,Z6983,Z2021,Z2021⟩,(R u120 Z2867 120)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4756 u72 72) u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1409 u92 92),(R Z5664 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2224 43),(R Z7293 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z551 107),Z4988,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1573,(R (R Z5841 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2357 109),Z7459,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6775 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2587 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4364 u62 62) u86 86) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1308 28),(R (R Z5532 u87 87) u96 96),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2053,Z7023,Z2053,Z2053⟩,Z2946⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4837 u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u28 (R Z1438 u20 20) 28),(R (R Z5707 u62 62) u126 126),(R u28 (R Z1438 u20 20) 28),(R u28 (R Z1438 u20 20) 28)⟩,⟨(R u43 Z2244 43),(R Z7315 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z614 u92 92),Z5026,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1589,Z5978,Z1589,Z1589⟩,⟨(R Z2484 u128 128),Z7581,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3553⟩,⟨⟨(R u84 Z971 84),(R (R Z5225 u87 87) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1876,Z6849,Z1876,Z1876⟩,(R (R Z2653 u20 20) u56 56),Z3818⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4516 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1324,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1324,Z1324⟩,⟨(R u120 Z2089 120),Z7098,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R Z2995 u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z4880 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1499,Z1499⟩,⟨(R u107 Z2276 107),(R Z7362 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3351⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5105 u78 78) u87 87) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u64 Z1629 64),Z6366,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2512 113),Z7702,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩,⟨⟨Z1067,(R Z5269 u96 96),Z1067,Z1067⟩,⟨Z1939,Z6892,Z1939,Z1939⟩,(R u49 Z2682 49),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4116 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R (R Z5423 u86 86) u87 87),Z1161,Z1161⟩,⟨Z1990,Z6940,Z1990,Z1990⟩,(R u120 Z2772 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4704 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1361 28),Z5640,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2201,(R Z7184 u16 16),Z2201,Z2201⟩,Z3052⟩,⟨⟨(R Z507 u78 78),(R Z4966 u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1536,Z5806,Z1536,Z1536⟩,⟨(R u109 Z2324 109),Z7417,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3434⟩,⟨⟨Z810,(R (R Z5148 u78 78) u96 96),Z810,Z810⟩,⟨Z1778,Z6739,Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z7798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4214 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1281,(R Z5487 u86 86),Z1281,Z1281⟩,⟨Z2032,Z7003,Z2032,Z2032⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z1414 28),(R Z5671 u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2228 107),(R Z7299 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z558 107),Z5001,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1577,(R (R Z5850 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7479,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3493⟩,⟨⟨(R Z906 u20 20),(R Z5184 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1844,Z6786,Z1844,Z1844⟩,(R u113 Z2602 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1312,(R (R Z5544 u87 87) u96 96),Z1312,Z1312⟩,⟨Z2060,(R Z7037 u16 16),Z2060,Z2060⟩,Z2970⟩,⟨⟨Z357,(R Z4846 u72 72),Z357,Z357⟩,⟨Z1468,(R (R Z5723 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2248 43),(R Z7323 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u45 Z622 45),Z5042,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1595,Z6050,Z1595,Z1595⟩,⟨(R u49 Z2491 49),Z7600,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3581⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5234 u87 87),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1885,Z6853,Z1885,Z1885⟩,Z2662,Z3842⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4560 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1338,Z5593,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7137,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z463,(R (R (R Z4887 u62 62) u72 72) u126 126),Z463,Z463⟩,⟨Z1506,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2301 45),(R Z7366 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩,⟨⟨Z724,(R (R Z5114 u78 78) u87 87),Z724,Z724⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6418,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),Z7771,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z5276 u96 96),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1956,Z6908,Z1956,Z1956⟩,(R u113 Z2708 113),(R (R Z3980 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,Z5293,Z1101,Z1101⟩,⟨Z1967,(R Z6921 u16 16),Z1967,Z1967⟩,(R u113 Z2719 113)⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1343,(R Z5608 u96 96),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7142,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z478,(R Z4902 u72 72),Z478,Z478⟩,⟨Z1517,(R Z5773 u96 96),Z1517,Z1517⟩,⟨(R u45 Z2310 45),(R Z7379 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3388⟩,⟨⟨Z750,(R Z5120 u78 78),Z750,Z750⟩,⟨Z1742,Z6438,Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z7778,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1166,(R (R Z5444 u86 86) u96 96),Z1166,Z1166⟩,⟨Z1995,Z6950,Z1995,Z1995⟩,(R Z2809 u56 56)⟩,⟨⟨Z261,(R (R Z4724 u62 62) u126 126),Z261,Z261⟩,⟨Z1398,(R (R Z5652 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2206,Z7239,Z2206,Z2206⟩,(R Z3099 u128 128)⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R Z5821 u62 62) u126 126),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2330 45),Z7442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5154 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z6765 u16 16),Z1784,Z1784⟩,(R u113 Z2556 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4246 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1293,(R (R (R Z5508 u62 62) u86 86) u126 126),Z1293,Z1293⟩,⟨Z2044,Z7009,Z2044,Z2044⟩,Z2893⟩,⟨⟨Z310,(R (R (R (R Z4811 u62 62) u72 72) u86 86) u126 126),Z310,Z310⟩,⟨(R u28 Z1423 28),Z5690,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2234 107),(R Z7304 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u28 Z581 28),(R Z5013 u96 96),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1582,(R (R Z5860 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7531,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3505⟩,⟨⟨Z936,(R (R (R Z5192 u62 62) u78 78) u126 126),Z936,Z936⟩,⟨Z1856,Z6809,Z1856,Z1856⟩,(R u113 Z2616 113),Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4484,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R Z5569 u87 87),Z1317,Z1317⟩,⟨Z2077,(R Z7059 u16 16),Z2077,Z2077⟩,Z2982⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4861 u72 72) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1489,(R (R Z5741 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2269 107),(R Z7328 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3319⟩,⟨⟨(R u109 Z660 109),(R Z5060 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6235 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2505 49),Z7613,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5248 u96 96),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1890,Z6865,Z1890,Z1890⟩,Z2668,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R (R Z5301 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1982,(R Z6927 u16 16),Z1982,Z1982⟩,Z2731⟩,⟨⟨(R u1 Z200 1),(R (R Z4666 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1353,Z5622,Z1353,Z1353⟩,⟨Z2175,(R Z7174 u16 16),Z2175,Z2175⟩,(R u107 Z3035 107)⟩,⟨⟨Z488,(R (R (R Z4919 u62 62) u78 78) u126 126),Z488,Z488⟩,⟨Z1521,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1521,Z1521⟩,⟨(R u109 Z2314 109),(R Z7388 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3395⟩,⟨⟨Z758,(R (R Z5128 u78 78) u96 96),Z758,Z758⟩,⟨Z1756,Z6586,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7784,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1173 u24 24),(R (R Z5465 u86 86) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2017,Z6966,Z2017,Z2017⟩,(R u120 Z2818 120)⟩,⟨⟨Z269,(R (R (R Z4749 u62 62) u72 72) u126 126),Z269,Z269⟩,⟨Z1404,Z5658,Z1404,Z1404⟩,⟨(R u43 Z2218 43),Z7263,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4984,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R Z5835 u62 62) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2336 45),Z7456,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6772 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2575,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4332 u86 86) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1305,(R (R Z5522 u87 87) u96 96),Z1305,Z1305⟩,⟨Z2049,Z7017,Z2049,Z2049⟩,(R u113 Z2934 113)⟩,⟨⟨Z344,(R (R Z4828 u72 72) u96 96),Z344,Z344⟩,⟨(R u28 Z1432 28),(R (R Z5696 u62 62) u126 126),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2240 107),(R Z7311 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3252⟩,⟨⟨Z606,(R (R (R Z5019 u62 62) u96 96) u126 126),Z606,Z606⟩,⟨Z1586,(R (R Z5868 u62 62) u126 126),Z1586,Z1586⟩,⟨Z2479,Z7535,Z2479,Z2479⟩,Z3521⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5220 u62 62) u86 86) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1863,Z6830,Z1863,Z1863⟩,(R (R Z2650 u20 20) u56 56),Z3811⟩⟩,⟨⟨⟨Z139,(R (R Z4506 u62 62) u126 126),Z139,Z139⟩,⟨(R u28 Z1321 28),(R Z5578 u87 87),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u120 Z2083 120),Z7073,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2992⟩,⟨⟨(R u1 Z414 1),(R (R Z4867 u72 72) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1496,(R Z5753 u96 96),Z1496,Z1496⟩,⟨(R u107 Z2273 107),(R Z7347 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3325⟩,⟨⟨Z688,(R (R (R (R Z5100 u62 62) u78 78) u86 86) u126 126),Z688,Z688⟩,⟨(R (R Z1623 u87 87) u96 96),Z6314,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2509 113),Z7697,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩,⟨⟨Z1063,Z5265,Z1063,Z1063⟩,⟨(R u109 Z1925 109),Z6872,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 (R u84 Z2673 84) 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R (R Z5418 u86 86) u87 87),Z1115,Z1115⟩,⟨Z1987,Z6937,Z1987,Z1987⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z226 65),Z4698,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z5631,Z1358,Z1358⟩,⟨Z2195,(R Z7181 u16 16),Z2195,Z2195⟩,(R u107 Z3044 107)⟩,⟨⟨Z501,Z4930,Z501,Z501⟩,⟨Z1530,Z5796,Z1530,Z1530⟩,⟨(R u109 Z2320 109),Z7414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3417⟩,⟨⟨Z774,(R Z5145 u78 78),Z774,Z774⟩,⟨Z1774,Z6724,Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z7791,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1275,(R Z5481 u86 86),Z1275,Z1275⟩,⟨Z2022,Z6985,Z2022,Z2022⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4758 u72 72) u78 78) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1410 u92 92),(R Z5666 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),(R Z7294 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z4989 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1574,Z5842,Z1574,Z1574⟩,⟨(R u109 Z2360 109),Z7464,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨Z883,(R (R (R Z5176 u62 62) u78 78) u126 126),Z883,Z883⟩,⟨Z1833,(R Z6777 u16 16),Z1833,Z1833⟩,(R u49 Z2588 49),Z3760⟩⟩,⟨⟨⟨Z88,(R Z4376 u87 87),Z88,Z88⟩,⟨(R u28 Z1309 28),(R Z5537 u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2054,Z7027,Z2054,Z2054⟩,Z2956⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4839 u72 72) u96 96),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u28 (R Z1439 u20 20) 28),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u28 (R Z1439 u20 20) 28),(R u28 (R Z1439 u20 20) 28)⟩,⟨(R u43 Z2245 43),(R Z7316 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z615 u92 92),(R (R Z5027 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1590,Z6006,Z1590,Z1590⟩,⟨(R Z2485 u128 128),Z7597,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3555⟩,⟨⟨(R Z988 u87 87),(R Z5230 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,Z6850,Z1879,Z1879⟩,(R (R Z2654 u20 20) u56 56),Z3823⟩⟩,⟨⟨⟨Z163,(R (R Z4546 u62 62) u126 126),Z163,Z163⟩,⟨Z1325,Z5589,Z1325,Z1325⟩,⟨(R u120 Z2092 120),Z7101,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4881 u62 62) u72 72) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R Z5761 u96 96),Z1503,Z1503⟩,⟨(R u107 Z2277 107),(R Z7363 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3352⟩,⟨⟨(R Z695 u16 16),(R (R Z5108 u78 78) u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u64 (R u28 Z1632 28) 64),Z6368,(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u113 Z2513 113),Z7703,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩,⟨⟨Z1068,(R Z5270 u96 96),Z1068,Z1068⟩,⟨Z1943,Z6895,Z1943,Z1943⟩,(R u49 Z2688 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1162,(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),Z1162,Z1162⟩,⟨Z1991,Z6941,Z1991,Z1991⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨(R u65 Z233 65),Z4708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1362 28),(R (R Z5641 u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2202,Z7191,Z2202,Z2202⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z508 u78 78),(R Z4967 u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1540,(R (R Z5809 u62 62) u126 126),Z1540,Z1540⟩,⟨(R u109 Z2325 109),Z7419,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3451⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z5149 u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1779,Z6742,Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z7803,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1284,(R (R (R Z5492 u62 62) u86 86) u126 126),Z1284,Z1284⟩,⟨Z2035,Z7004,Z2035,Z2035⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R Z4774 u72 72) u96 96),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u28 Z1416 28),(R (R Z5678 u62 62) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2229 107),(R Z7300 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z559,(R Z5002 u96 96),Z559,Z559⟩,⟨Z1578,Z5851,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7481,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3495⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1849,Z6787,Z1849,Z1849⟩,(R u113 Z2605 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4462 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1313,(R (R Z5548 u87 87) u96 96),Z1313,Z1313⟩,⟨Z2062,Z7044,Z2062,Z2062⟩,(R Z2971 u62 62)⟩,⟨⟨Z360,(R (R (R Z4847 u62 62) u72 72) u126 126),Z360,Z360⟩,⟨Z1471,Z5729,Z1471,Z1471⟩,⟨(R u43 Z2249 43),(R Z7324 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u45 Z628 45),(R (R Z5045 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1610,Z6118,Z1610,Z1610⟩,⟨(R u49 Z2495 49),Z7601,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3582⟩,⟨⟨(R u84 Z1025 84),Z5235,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1886,Z6856,Z1886,Z1886⟩,(R u84 Z2663 84),Z3843⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4566 u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1339,(R (R Z5596 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7138,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z471,(R (R (R Z4892 u62 62) u72 72) u126 126),Z471,Z471⟩,⟨Z1507,(R Z5767 u96 96),Z1507,Z1507⟩,⟨(R u45 Z2305 45),(R Z7367 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3372⟩,⟨⟨(R Z746 u16 16),(R Z5115 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6422,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z7772,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3649⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z5283 u62 62) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1959,Z6910,Z1959,Z1959⟩,(R u113 Z2712 113),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4050 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,Z5295,Z1102,Z1102⟩,⟨Z1975,(R Z6923 u16 16),Z1975,Z1975⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4584 u62 62) u96 96) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1350,(R Z5609 u96 96),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7146,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z483,(R (R (R Z4903 u62 62) u72 72) u126 126),Z483,Z483⟩,⟨Z1518,(R Z5776 u96 96),Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z7381 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3392⟩,⟨⟨Z752,(R Z5124 u78 78),Z752,Z752⟩,⟨Z1752,Z6442,Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z7779,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4150 u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z5446 u86 86),Z1167,Z1167⟩,⟨Z1996,Z6962,Z1996,Z1996⟩,(R Z2810 u56 56)⟩,⟨⟨Z262,(R (R Z4730 u62 62) u126 126),Z262,Z262⟩,⟨Z1399,(R Z5653 u96 96),Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z7246,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u43 Z519 43),Z4979,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R Z5826 u62 62) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2331 45),Z7453,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6766 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2557 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4248 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1301,(R (R Z5511 u87 87) u96 96),Z1301,Z1301⟩,⟨Z2046,Z7010,Z2046,Z2046⟩,(R u49 Z2902 49)⟩,⟨⟨Z320,(R (R (R Z4816 u72 72) u87 87) u96 96),Z320,Z320⟩,⟨(R u28 Z1425 28),(R (R Z5691 u62 62) u126 126),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2236 107),(R Z7305 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3237⟩,⟨⟨(R Z587 u16 16),(R Z5014 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1583,(R (R Z5862 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7532,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506⟩,⟨⟨(R Z957 u20 20),(R (R Z5208 u86 86) u87 87),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1858,Z6811,Z1858,Z1858⟩,(R u113 Z2617 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4492,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1318 28),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u120 Z2078 120),(R Z7061 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2986⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4863 u72 72) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1490,(R (R Z5745 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R Z7330 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3320⟩,⟨⟨(R u109 Z663 109),(R (R Z5063 u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6236 u16 16),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2506 113),Z7616,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3598⟩,⟨⟨Z1044,Z5255,Z1044,Z1044⟩,⟨(R u45 Z1892 45),Z6869,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u84 Z2669 84),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R Z5305 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1984,(R Z6928 u16 16),Z1984,Z1984⟩,Z2734⟩,⟨⟨(R u1 Z206 1),(R (R Z4668 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1354 u92 92),(R (R Z5623 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2176,(R Z7175 u16 16),Z2176,Z2176⟩,(R u107 Z3037 107)⟩,⟨⟨Z489,(R Z4923 u87 87),Z489,Z489⟩,⟨Z1522,(R Z5787 u96 96),Z1522,Z1522⟩,⟨(R u109 Z2315 109),(R Z7390 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩,⟨⟨Z767,(R (R (R Z5136 u62 62) u78 78) u126 126),Z767,Z767⟩,⟨Z1768,Z6592,Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z7787,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R (R (R (R Z5471 u62 62) u86 86) u96 96) u126 126),Z1254,Z1254⟩,⟨Z2018,Z6967,Z2018,Z2018⟩,(R u120 Z2819 120)⟩,⟨⟨Z270,(R (R (R Z4754 u72 72) u78 78) u87 87),Z270,Z270⟩,⟨(R Z1407 u92 92),Z5660,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),Z7272,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u107 Z545 107),Z4985,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),Z5836,(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2338 45),Z7457,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6773 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2576 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4338 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1306,(R Z5529 u87 87),Z1306,Z1306⟩,⟨Z2050,Z7020,Z2050,Z2050⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4835 u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u28 (R Z1435 u20 20) 28),(R (R Z5700 u62 62) u126 126),(R u28 (R Z1435 u20 20) 28),(R u28 (R Z1435 u20 20) 28)⟩,⟨(R u107 Z2241 107),(R Z7313 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z612 u92 92),(R Z5020 u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1587,(R (R Z5872 u62 62) u126 126),Z1587,Z1587⟩,⟨(R Z2482 u128 128),Z7536,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3540⟩,⟨⟨Z962,(R Z5223 u87 87),Z962,Z962⟩,⟨Z1869,Z6833,Z1869,Z1869⟩,(R (R Z2651 u20 20) u56 56),Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z4508 u62 62) u126 126),Z141,Z141⟩,⟨(R u28 Z1322 28),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2086,Z7078,Z2086,Z2086⟩,(R Z2993 u126 126)⟩,⟨⟨Z429,(R Z4873 u72 72),Z429,Z429⟩,⟨Z1497,(R Z5754 u96 96),Z1497,Z1497⟩,⟨(R u107 Z2274 107),(R Z7348 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3326⟩,⟨⟨(R Z692 u16 16),(R (R Z5102 u78 78) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1624 u87 87),Z6334,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2510 113),Z7700,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨Z1064,(R (R Z5266 u62 62) u126 126),Z1064,Z1064⟩,⟨(R u109 Z1930 109),(R Z6885 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u84 Z2674 84),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1159,(R (R Z5419 u86 86) u87 87),Z1159,Z1159⟩,⟨Z1988,Z6938,Z1988,Z1988⟩,(R Z2759 u62 62)⟩,⟨⟨(R u65 Z227 65),Z4700,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1359 u92 92),Z5635,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2197,(R Z7182 u16 16),Z2197,Z2197⟩,(R u107 Z3045 107)⟩,⟨⟨Z505,(R (R Z4935 u62 62) u126 126),Z505,Z505⟩,⟨Z1531,(R (R Z5800 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 Z2322 109),Z7415,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3418⟩,⟨⟨Z775,(R (R (R Z5146 u62 62) u78 78) u126 126),Z775,Z775⟩,⟨Z1775,Z6725,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z7792,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1276,(R Z5485 u86 86),Z1276,Z1276⟩,⟨Z2028,Z7001,Z2028,Z2028⟩,(R u120 Z2872 120)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4761 u72 72) u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1411 u92 92),(R Z5669 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2226 107),(R Z7296 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z556 107),(R Z4992 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5844,Z1575,Z1575⟩,⟨(R (R Z2381 u78 78) u126 126),Z7469,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3489⟩,⟨⟨(R Z904 u20 20),(R Z5180 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1837,Z6780,Z1837,Z1837⟩,(R u49 Z2590 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1310 28),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2056,Z7029,Z2056,Z2056⟩,Z2962⟩,⟨⟨(R Z352 u87 87),(R Z4841 u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1466,(R Z5716 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z7318 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3263⟩,⟨⟨(R Z616 u92 92),(R (R Z5034 u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1591,Z6008,Z1591,Z1591⟩,⟨(R Z2486 u128 128),Z7598,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3557⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5232 u87 87),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1880,Z6851,Z1880,Z1880⟩,(R u120 Z2659 120),Z3825⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4548 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1326,Z5590,Z1326,Z1326⟩,⟨(R Z2097 u72 72),Z7103,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z2998 u126 126)⟩,⟨⟨Z455,(R Z4882 u72 72),Z455,Z455⟩,⟨Z1504,(R Z5763 u96 96),Z1504,Z1504⟩,⟨(R u107 Z2278 107),(R Z7364 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3355⟩,⟨⟨Z696,(R (R Z5110 u78 78) u87 87),Z696,Z696⟩,⟨(R u64 (R u28 Z1638 28) 64),Z6406,(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R u113 Z2515 113),Z7769,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3637⟩,⟨⟨Z1088,(R Z5274 u96 96),Z1088,Z1088⟩,⟨Z1949,Z6897,Z1949,Z1949⟩,(R u49 Z2694 49),(R Z3976 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4124 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1163,(R (R Z5433 u86 86) u96 96),Z1163,Z1163⟩,⟨Z1992,Z6942,Z1992,Z1992⟩,Z2787⟩,⟨⟨(R u65 Z237 65),(R (R Z4721 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 Z1365 28),Z5644,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2203,Z7193,Z2203,Z2203⟩,(R u64 (R u28 Z3065 28) 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4969 u87 87) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1541 u62 62),(R (R Z5814 u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2326 109),Z7420,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3452⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5150 u78 78) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1780,(R Z6748 u16 16),Z1780,Z1780⟩,(R u113 Z2553 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1286,(R (R (R Z5497 u62 62) u86 86) u126 126),Z1286,Z1286⟩,⟨Z2038,Z7005,Z2038,Z2038⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z300,(R Z4781 u72 72),Z300,Z300⟩,⟨(R u28 Z1417 28),Z5684,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u107 Z2230 107),(R Z7301 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z565,Z5003,Z565,Z565⟩,⟨Z1579,(R (R Z5852 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7484,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3496⟩,⟨⟨(R u84 Z923 84),(R Z5186 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1850,Z6789,Z1850,Z1850⟩,(R u113 Z2612 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4464 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1314,(R (R (R (R Z5549 u62 62) u87 87) u96 96) u126 126),Z1314,Z1314⟩,⟨Z2064,(R Z7053 u16 16),Z2064,Z2064⟩,(R Z2972 u62 62)⟩,⟨⟨Z366,(R Z4848 u72 72),Z366,Z366⟩,⟨Z1477,(R (R Z5730 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u43 Z2250 43),(R Z7325 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z5049 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1611,Z6182,Z1611,Z1611⟩,⟨(R u49 Z2496 49),Z7602,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3585⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5244,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1887,Z6857,Z1887,Z1887⟩,(R u120 Z2665 120),Z3847⟩⟩,⟨⟨⟨Z176,(R Z4568 u96 96),Z176,Z176⟩,⟨Z1340,(R Z5598 u96 96),Z1340,Z1340⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7139,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z472,(R Z4895 u72 72),Z472,Z472⟩,⟨Z1510,(R Z5769 u96 96),Z1510,Z1510⟩,⟨(R u45 Z2306 45),(R Z7368 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3373⟩,⟨⟨(R Z747 u16 16),(R Z5116 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6426,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z7773,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3652⟩,⟨⟨(R Z1093 u86 86),Z5284,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1962,(R Z6917 u16 16),Z1962,Z1962⟩,(R u113 Z2713 113),(R Z4004 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24116 ok24116)
