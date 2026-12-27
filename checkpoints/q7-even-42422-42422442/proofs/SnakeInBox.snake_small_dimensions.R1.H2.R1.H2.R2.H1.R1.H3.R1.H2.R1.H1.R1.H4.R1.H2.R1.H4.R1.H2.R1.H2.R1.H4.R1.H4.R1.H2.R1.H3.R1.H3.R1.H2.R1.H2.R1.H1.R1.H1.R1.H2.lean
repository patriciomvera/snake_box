import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658083905) (lf 127554355527716) (lf 57349)) (node (lf 4362280977) (lf 837768497676632116) (lf 4362280977) (lf 4362280977)) (node (lf 31339638497305) (lf 810742494416699420) (lf 31339638497305) (lf 31339638497305)) (node (lf 1040479) (lf 9372080998813587701818) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605869320014209030) (lf 3457327) (lf 130853695766576) (lf 79791760605869320014209030)) (node (lf 32438747488267) (lf 864770297587531792) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200551866527) (lf 94568603549726) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266164902) (lf 679992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3375473) (lf 140753058660456) (lf 113810124955783)) (node (lf 34637770711055) (lf 9298023783451228373008) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455598217) (lf 864791188308672552) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 855758700152291336) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087049461892) (lf 13086556188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133603213615283) (lf 95667712540696) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406036) (lf 9297996778346138517550) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528067960540692536) (lf 7010510423617259749390) (lf 13872528067960540692536) (lf 13872528067960540692536)))) (node (node (node (lf 1335443) (lf 3178761) (lf 8560081975002093977638) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 954870335869190202) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911276699) (lf 864790088797028380) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 9371873840927309676616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885804043) (lf 3506487) (lf 1062947375842525234) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 9371657637358869921808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 141300197744817) (lf 7822230222052832739358) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255266859) (lf 1044951124778221630) (lf 8255266859) (lf 8255266859))) (node (node (lf 3288473615) (lf 3375485) (lf 8781713156148537688168) (lf 3288473615)) (node (lf 131403384971431) (lf 819738698689249304) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893197963) (lf 1135017065582231592) (lf 13893197963) (lf 13893197963)) (node (lf 13577380158383141290032) (lf 8707908112678497615880) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 12282159239) (lf 116561319460892) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864357) (lf 7822239225953552613400) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 6863008549512073887796) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 130851414065166) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 8707908129171172032550) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1144024269602144328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 12885426204) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 1062965519932293132) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 1044939574134423608) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 7600833256674315042832) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026937276696404162) (lf 9371783745845017919518) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13429788191944845590572) (lf 666607515399782408) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 97316510998665) (lf 107212047613968) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189333009) (lf 7379409281792660979736) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405532684431) (lf 9371756731943835041836) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576213) (lf 8707610877302113878028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 1144001175226966046) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 116560312827956) (lf 1777865) (lf 1777865)) (node (lf 9445872513900345131228) (lf 129752305074196) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 134151828045866) (lf 13355786375)) (node (lf 31338833174537) (lf 6420151563962208682000) (lf 31338833174537) (lf 31338833174537)) (node (lf 96114251527134608856825886) (lf 783713199668396062) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16443547813) (lf 1044951123033391140) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 3539285) (lf 127556100358206) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 9297969740255699828752) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 819750793317302312) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438094895) (lf 7010510420318724866056) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 1144003925214478352) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 1143997876691861528) (lf 105564995961004) (lf 105564995961004)) (node (lf 942163) (lf 9371873825534146887724) (lf 942163) (lf 942163)) (node (lf 8523800631) (lf 114358605185036) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 864785697394393132) (lf 105014032031887) (lf 105014032031887)) (node (lf 1107989974220161174) (lf 864777994168942620) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 138550679928886) (lf 1810587) (lf 1810587)) (node (lf 141304358953151) (lf 792723698129174564) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1106053) (lf 1056833) (lf 140748495257636) (lf 1106053)) (node (lf 352291) (lf 837769597188259894) (lf 352291) (lf 352291)) (node (lf 4362543145) (lf 1144008871808172060) (lf 4362543145) (lf 4362543145)) (node (lf 140752254075088) (lf 116561118134336) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 110511187370119) (lf 3162419) (lf 8781505959779352690736) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 1143993478645252112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551768223) (lf 9371720695450234617886) (lf 140200551768223) (lf 140200551768223)) (node (lf 860233) (lf 127557509644344) (lf 860233) (lf 860233))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 140753461313646) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 9371846788543219826704) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013001) (lf 1144014369366392872) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449747505) (lf 104462731952136) (lf 7449747505) (lf 7449747505))) (node (node (lf 3691192343) (lf 100066497314844) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273753084066) (lf 6715425574329711493144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778329) (lf 9298023799943902789678) (lf 778329) (lf 778329)) (node (lf 8389615675) (lf 93468018163726) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3326217) (lf 1044926379994841126) (lf 872488965)) (node (lf 125906229436549) (lf 12886237248) (lf 125906229436549) (lf 125906229436549)) (node (lf 138001260109995) (lf 1144013269854748700) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 139651802185806) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3440955) (lf 130853829984306) (lf 11476770955)) (node (lf 26941055131661) (lf 837748699420753936) (lf 26941055131661) (lf 26941055131661)) (node (lf 140750441922736) (lf 7084369466302363254814) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726091) (lf 1071984262045827155) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3473789) (lf 9445831974898843418734) (lf 44531361882121)) (node (lf 105015105872015) (lf 10200776728) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 16912449576) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 6493893502061884063756) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893641) (lf 810737553727979550) (lf 1677893641) (lf 1677893641)) (node (lf 11363716797751741530148) (lf 7379535382582227583000) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 2023575) (lf 7084387492795500675124) (lf 2023575) (lf 2023575)) (node (lf 114852675792889672658419804) (lf 91269397528596) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 96768432144426) (lf 11074183301)) (node (lf 819750800901554310) (lf 16912769148) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823350956079) (lf 1144019866924613660) (lf 69823350956079) (lf 69823350956079)) (node (lf 7315693605) (lf 950349691261059092) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3424585) (lf 1153029265336860728) (lf 95117487743109)) (node (lf 130303739125901) (lf 6862972500923845558288) (lf 130303739125901) (lf 130303739125901)) (node (lf 1026937276495052932) (lf 7822284265248361283614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135037413930598572) (lf 6493992579054663139336) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 792713258540826760) (lf 810737552788455440) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288719377) (lf 9297870665461944008728) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416623758) (lf 9371765739143089799212) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104664461493) (lf 93467883945996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671579283) (lf 102265520603176) (lf 10671579283) (lf 10671579283)) (node (lf 34638307680295) (lf 138548666662936) (lf 34638307680295) (lf 34638307680295)) (node (lf 761939) (lf 7084387493895012302902) (lf 761939) (lf 761939)) (node (lf 1139548161054703836) (lf 8781505944386189901844) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11811618864) (lf 11208417415)) (node (lf 26940786647049) (lf 7084234350616960499728) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117051) (lf 864777994169024542) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047274535) (lf 950357389050527782) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3490135) (lf 140750240088126) (lf 96216999387275)) (node (lf 34637904994343) (lf 7379517363785671557136) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259970569) (lf 11677319208) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 9445480638052814864392) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 810737553325326360) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995944592) (lf 6862963498122637312024) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 98967723868206) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 134149814779916) (lf 17114783927) (lf 17114783927))) (node (node (lf 104464276209806) (lf 1144021519279570988) (lf 104464276209806) (lf 104464276209806)) (node (lf 35737953558581) (lf 1134993975837704220) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 7379562422871689527354) (lf 2056395) (lf 2056395)) (node (lf 140204310388927) (lf 97867541135396) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597573) (lf 17249050817) (lf 8781695104366632828964) (lf 1597573)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 34638576115755) (lf 864786790262095900) (lf 34638576115755) (lf 34638576115755)) (node (lf 17181638864) (lf 9371873836529263165504) (lf 17181638864) (lf 17181638864))) (node (node (lf 684626317392527492) (lf 3391797) (lf 8781587024572645507120) (lf 684626317392527492)) (node (lf 96218878664843) (lf 6641539514444890226704) (lf 96218878664843) (lf 96218878664843)) (node (lf 9371806279240076607646) (lf 7084333437505344225310) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108541542600) (lf 14161576004) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 3408249) (lf 8560226103384309628990) (lf 1187857)) (node (lf 105015240155303) (lf 139647641436176) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 954865381221548072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315529777) (lf 129751499767816) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893331) (lf 107215269134364) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 9371846805035894243374) (lf 974919) (lf 974919)) (node (lf 17114833147) (lf 97866064740366) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 107763280150566) (lf 2483134469)) (node (lf 1026919682161262724) (lf 954870336271843392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1126004372998013082) (lf 1135007169977434140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 9372081009808703979598) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3375425) (lf 12751192120) (lf 13624270987)) (node (lf 59926403964941) (lf 1134986279256391696) (lf 59926403964941) (lf 59926403964941)) (node (lf 1614019) (lf 9297978755151535980574) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1099008065611399276) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (node (lf 7010555477762724118670) (lf 1143997876691763224) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 1135023662652096552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 878307491057238046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702322573477) (lf 9297996766251510611992) (lf 134702322573477) (lf 134702322573477)) (node (lf 729173) (lf 7379562419573154644020) (lf 729173) (lf 729173)) (node (lf 14020088513050675347548) (lf 8707664924895688933396) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3408159) (lf 11408965674) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1135023667417153620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 13825064988) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906709733) (lf 14161182740) (lf 15906709733) (lf 15906709733))) (node (node (lf 94567664820362) (lf 3359055) (lf 1071984262045827128) (lf 94567664820362)) (node (lf 130303739076749) (lf 7600842263873569800208) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893181639) (lf 9298059819944828796958) (lf 13893181639) (lf 13893181639)) (node (lf 138554371768492) (lf 8560027915313891016712) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 936845489248239752) (lf 878307490117713936) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362477609) (lf 819738698689347608) (lf 4362477609) (lf 4362477609)) (node (lf 5436465169) (lf 7379562415175108132908) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980596) (lf 8707655913298387664908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550627467) (lf 109964249595944) (lf 12550627467) (lf 12550627467)) (node (lf 93696104703966975552176150) (lf 9298113859841822457880) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 7379562420672666271798) (lf 680011) (lf 680011)) (node (lf 115457138711704186634616894) (lf 6494001601647080685604) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 1071953475719856176) (lf 22541666230281)) (node (lf 57727112224777) (lf 9371630615761105649680) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691307167) (lf 954849988058611742) (lf 106115691307167) (lf 106115691307167)) (node (lf 16577798375) (lf 1071972720931880998) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3514795) (lf 130855037943876) (lf 113809185431687)) (node (lf 61027123601455) (lf 7084387473004291375120) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754527527676485877768) (lf 819754091852234792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1076488969238724782) (lf 792708304966385672) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117110136283283) (lf 900827138058944536) (lf 117110136283283) (lf 117110136283283)) (node (lf 92484965266054652776169490) (lf 7600833261072361553944) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762089264516544363790356) (lf 7084369475098456277038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8658001977) (lf 9003074034455920082956) (lf 8658001977) (lf 8658001977))) (node (node (lf 2080612369) (lf 900815593925050414) (lf 2080612369) (lf 2080612369)) (node (lf 35737953558569) (lf 100059182333980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 9298023806540972556346) (lf 1810525) (lf 1810525)) (node (lf 1153061708850118846) (lf 1044925280483213348) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 93469628776486) (lf 1597575)) (node (lf 55528894308389) (lf 864793393975787578) (lf 55528894308389) (lf 55528894308389)) (node (lf 11585104751532957843482) (lf 954858784151683100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 113263120072776) (lf 876647) (lf 876647))) (node (node (lf 900803498022609030) (lf 3359031) (lf 9445777897618454413360) (lf 900803498022609030)) (node (lf 129205167055019) (lf 7379409277394614468624) (lf 129205167055019) (lf 129205167055019)) (node (lf 8657575999) (lf 6715425577628246376478) (lf 8657575999) (lf 8657575999)) (node (lf 15638233288) (lf 15972810835) (lf 15638233288) (lf 15638233288))) (node (node (lf 44531361898509) (lf 3506553) (lf 9445804930211334963268) (lf 44531361898509)) (node (lf 131404458762415) (lf 83565568294936) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 927847081589604392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657707057) (lf 7231979435594699227144) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671546515) (lf 548892) (lf 10671546515) (lf 10671546515)) (node (lf 29140480991253) (lf 7084369463003828371480) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 9298086850338686091310) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 104463134605326) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 134151559610406) (lf 4630814725)) (node (lf 56628540203047) (lf 1144021520621748288) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244535) (lf 927843783054671900) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925283) (lf 14161084424) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3522881) (lf 15838576696) (lf 1155085)) (node (lf 59926403915789) (lf 6715389541134645952528) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940559313576148996) (lf 102265185058846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959233624260750) (lf 6641539518842936737816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 6715425585324827770924) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566517) (lf 8707601870102859120652) (lf 8389566517) (lf 8389566517))) (node (node (lf 118757524684948) (lf 954870333990141982) (lf 118757524684948) (lf 118757524684948)) (node (lf 134152566751396) (lf 7600923333064909127704) (lf 134152566751396) (lf 134152566751396)) (node (lf 729113) (lf 9298023803242437673012) (lf 729113) (lf 729113)) (node (lf 139105067245805) (lf 1153002877057695764) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 114360618450986) (lf 4765048839)) (node (lf 57727112241189) (lf 684626310076760080) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638307647519) (lf 954876376337989660) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443613413) (lf 1062965520469164052) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3375445) (lf 1099008059235991608) (lf 25840603766799)) (node (lf 1062946280693907596) (lf 6862999522521609830416) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893165191) (lf 139648580960286) (lf 13893165191) (lf 13893165191)) (node (lf 7449927759) (lf 6494001586253917896712) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 1134986279256350736) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 10200875032) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448465) (lf 113261241024556) (lf 14027448465) (lf 14027448465)) (node (lf 1135041811574325428) (lf 1044912086343680012) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302559) (lf 810742501865848876) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 783713199668314140) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 9371810780636921724982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358985975) (lf 9445480653445977653284) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 107763951239216) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 783705503086903312) (lf 57728185999369) (lf 57728185999369)) (node (lf 105015911309471) (lf 6715389548831227346974) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 14161412144) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 3309923) (lf 130855843250256) (lf 96217938911371)) (node (lf 61026049810471) (lf 9297996761853464100880) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 12080021544) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657952877) (lf 9445525674049088651272) (lf 8657952877) (lf 8657952877))) (node (node (lf 117110136283269) (lf 1135014318682636312) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816619602099) (lf 6715398552731947221016) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330671253) (lf 9371765740242601426990) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528069060857757752) (lf 7010501416418004992014) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 4362330129) (lf 1135014320159031342) (lf 4362330129) (lf 4362330129)) (node (lf 3825655833) (lf 327708) (lf 3825655833) (lf 3825655833)) (node (lf 1810645) (lf 116560715481146) (lf 1810645) (lf 1810645)) (node (lf 8658083965) (lf 1153011673150717988) (lf 8658083965) (lf 8658083965)))))) (node (node (node (node (node (lf 90119) (lf 1056893) (lf 129753378816036) (lf 90119)) (node (lf 1297071879068254224) (lf 864790095440904244) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 3825639465) (lf 819749693805658140) (lf 3825639465) (lf 3825639465)) (node (lf 778271) (lf 109964048269376) (lf 778271) (lf 778271))) (node (node (lf 79791760605869320014209028) (lf 3178801) (lf 134152230699056) (lf 79791760605869320014209028)) (node (lf 58827831894059) (lf 9663905808) (lf 58827831894059) (lf 58827831894059)) (node (lf 105015642808479) (lf 7600833264370896437278) (lf 105015642808479) (lf 105015642808479)) (node (lf 1908841) (lf 1728568) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697607) (lf 3441009) (lf 130857722298476) (lf 113811198697607)) (node (lf 61027123585063) (lf 9371810759746200797200) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502109321) (lf 12214255656) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944113) (lf 1044909887320424456) (lf 7449944113) (lf 7449944113))) (node (node (lf 954862087250813060) (lf 94568939094044) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816619585683) (lf 7600842268271616311320) (lf 102816619585683) (lf 102816619585683)) (node (lf 9002984002601856041108) (lf 9371783754641110941742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 8781397854696597929998) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3211529) (lf 8707664934791293583398) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1135014320964337722) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911211163) (lf 12080021532) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 9372081006510169096264) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3522871) (lf 104465550524466) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 783705503087001616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12953567408) (lf 9297969747952281223198) (lf 12953567408) (lf 12953567408)) (node (lf 7181262891) (lf 1071972722542493758) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435957263) (lf 3391869) (lf 9445795942803289505896) (lf 5435957263)) (node (lf 105015105904783) (lf 837753097467166744) (lf 105015105904783) (lf 105015105904783)) (node (lf 1053955576127045770) (lf 1144024264971190312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 8781695088973470040072) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 138551552344092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325255864341) (lf 9297978751853001097240) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 100067638165556) (lf 1728663) (lf 1728663)) (node (lf 9372081034555501134010) (lf 134149948997646) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 8781695105466144456742) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 13826023502) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 927847081589604380) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 950340894765252622) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 1062953972912341048) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 9371720687753653223440) (lf 130304007577771) (lf 130304007577771)) (node (lf 954873085387358340) (lf 7379562407478526738462) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104127639725) (lf 81372987424776) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 89619861667856) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719401) (lf 86871619387416) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416656582) (lf 6863008545114027376684) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104664576181) (lf 8781397853597086302220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080612379) (lf 95668450738216) (lf 2080612379) (lf 2080612379)) (node (lf 34638441930803) (lf 9371846792941266337816) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777817) (lf 138550545711156) (lf 1777817) (lf 1777817)) (node (lf 1153060609606975724) (lf 130851816718356) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 140748897910826) (lf 10134610055)) (node (lf 57728185999399) (lf 6641512492847125954576) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405495) (lf 810734797835272222) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369543845) (lf 1062965521542905892) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723237347941498886) (lf 3359063) (lf 129755123646526) (lf 81605370723237347941498886)) (node (lf 34637904994347) (lf 9371756716550672252944) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259986953) (lf 837765192095219752) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485263) (lf 8560036922513145774088) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 1144021517400522768) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409680) (lf 6420241640352802766872) (lf 97318457409680) (lf 97318457409680)) (node (lf 1745107) (lf 6715425586424339398702) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 127552744914956) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014031999119) (lf 11544059948) (lf 105014031999119) (lf 105014031999119)) (node (lf 1107986125593821334) (lf 10603446300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 139650191573046) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 96768029491236) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 17249067261) (lf 8560145024297365651492) (lf 1138821)) (node (lf 417827) (lf 864791194952532022) (lf 417827) (lf 417827)) (node (lf 4362543129) (lf 810743593928343580) (lf 4362543129) (lf 4362543129)) (node (lf 14765719760) (lf 138551351017536) (lf 14765719760) (lf 14765719760))) (node (node (lf 84122371432581) (lf 3195187) (lf 9445615768031868780592) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 711647908646338576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9371810785588751548590) (lf 6641611579735509680158) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 860201) (lf 129756532932664) (lf 860201) (lf 860201))) (node (node (lf 7600842271574581174410) (lf 3359091) (lf 140753863966836) (lf 7600842271574581174410)) (node (lf 105015240155307) (lf 113259361976336) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107132035209) (lf 864793387331960872) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657936489) (lf 107761266884616) (lf 8657936489) (lf 8657936489))) (node (node (lf 3691175955) (lf 107214597963804) (lf 3691175955) (lf 3691175955)) (node (lf 8929043885775664726162) (lf 6862999526919656341528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729159) (lf 9371810776238875213870) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 792711603501269006) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 1062940778772758566) (lf 2483101701)) (node (lf 810742502000967812) (lf 12885450816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 855786745484361882) (lf 837769590141796380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 138552693194836) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3522875) (lf 134152364916786) (lf 13624254603)) (node (lf 59926672416811) (lf 864770297587630096) (lf 59926672416811) (lf 59926672416811)) (node (lf 17181450416) (lf 7379517371482252951582) (lf 17181450416) (lf 17181450416)) (node (lf 15906726059) (lf 1071984268823871592) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 131404458746023) (lf 927825091356753944) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 17046683688) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 78074720927756) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410069) (lf 819744752982736926) (lf 3825410069) (lf 3825410069)) (node (lf 11363716797751741530132) (lf 102264782405656) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004269683425430) (lf 102266661453876) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 14020102025499227619436) (lf 93468420816916) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 8560081977201117233194) (lf 13221666949)) (node (lf 1035927981531652258) (lf 16913031292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823350956063) (lf 13422362652) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852564549) (lf 950350790772703252) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 3457353) (lf 1044949469739221048) (lf 774698310208405636)) (node (lf 97318390243469) (lf 7084333429808762830864) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 9298023791147809767454) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 90169080578056) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936828446616682632) (lf 878300893047848976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3288703017) (lf 9371657641756916432920) (lf 3288703017) (lf 3288703017)) (node (lf 1071970524325265550) (lf 102266124582956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664330421) (lf 8707628891700623392780) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579275) (lf 107214866432040) (lf 10671579275) (lf 10671579275)) (node (lf 93694038668630720082395158) (lf 139648178307096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 102266795671606) (lf 761931) (lf 761931)) (node (lf 1153060609204256988) (lf 9445777882225291624468) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 936845484885475376) (lf 13356032135)) (node (lf 57727649128485) (lf 7379382255796850196496) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372719) (lf 900806791724859422) (lf 106115691372719) (lf 106115691372719)) (node (lf 7449927719) (lf 116009617260582) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431691) (lf 3391835) (lf 114362363281476) (lf 113809185431691)) (node (lf 26941189316623) (lf 100065222246416) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 954858784151683112) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773255855) (lf 6494019600652427411464) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83417800140907063963435012) (lf 878301993096364056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 7084324427007554584600) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9297969756748374245422) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 140746884644876) (lf 16577781943) (lf 16577781943))) (node (node (lf 104464276177038) (lf 810743601377476654) (lf 104464276177038) (lf 104464276177038)) (node (lf 31339772813353) (lf 1144001175226662940) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 105565599039546) (lf 1663131) (lf 1663131)) (node (lf 1153061709118619886) (lf 8707664933691781955620) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1138823) (lf 141304291885248) (lf 9003056033251550101540) (lf 1138823)) (node (lf 1466531) (lf 1135014320695902262) (lf 1466531) (lf 1466531)) (node (lf 11584834533905444192282) (lf 900815587817930780) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843877) (lf 9298113881832055013440) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3424565) (lf 8707908134668730171440) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 6715326490739862650896) (lf 129204361732267) (lf 129204361732267)) (node (lf 1581121) (lf 95668115193886) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 14161674320) (lf 15638249700) (lf 15638249700))) (node (node (lf 9346855575561) (lf 3424633) (lf 8707908142365311565886) (lf 9346855575561)) (node (lf 97318524477583) (lf 9298086833846011674640) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 1135009369000722472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657903697) (lf 130851011411976) (lf 8657903697) (lf 8657903697))) (node (node (lf 10671562903) (lf 109964249595932) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579237) (lf 9297969744653746339864) (lf 31339638579237) (lf 31339638579237)) (node (lf 974871) (lf 116559910174766) (lf 974871) (lf 974871)) (node (lf 16980599027) (lf 855761998687174670) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 127554489745446) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1135012670153392192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1126002723126591642) (lf 1144014369366392860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892515) (lf 950340894362599432) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3408193) (lf 13153894456) (lf 11476885643)) (node (lf 26941055082509) (lf 1143993478645350416) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630403) (lf 9371765731446508404766) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 5239505895649074839560) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 711652306692849688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967755) (lf 1144052852273938472) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679253) (lf 6493992581253686394892) (lf 7852679253) (lf 7852679253))) (node (node (lf 84122774184073) (lf 10603749406) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322573461) (lf 9371783742546483036184) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 105565196386356) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498824900700) (lf 9932570644) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1153014971685601322) (lf 1006706695)) (node (lf 26940786663461) (lf 1144030866671910996) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576082975) (lf 14227767324) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443580645) (lf 950363984912433172) (lf 16443580645) (lf 16443580645))) (node (node (lf 94567463469188) (lf 3440975) (lf 1099005860212703288) (lf 94567463469188)) (node (lf 792728653582860428) (lf 9297942718657935556624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15503794375) (lf 113260301500446) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 900809545336029200) (lf 1204243) (lf 1204243)) (node (lf 3288670225) (lf 837753097467265048) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 105564659515436) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513849524) (lf 8781442889593360089100) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 837756402512576650) (lf 113260637044776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407757334) (lf 9372080980121890029592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 105565330604086) (lf 1007699) (lf 1007699)) (node (lf 115457138711704186097745982) (lf 747687701855387684) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 1098975073886732336) (lf 40133852274697)) (node (lf 31339370061833) (lf 711647907975233552) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117039) (lf 1134993975837786142) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638257863) (lf 14161362986) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 3162467) (lf 140750642741316) (lf 96217938927759)) (node (lf 61026184060943) (lf 7379535378184181071888) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485861384) (lf 837768490630152232) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696787118) (lf 96766150443016) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516071190661) (lf 13087473688) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031319406406334308386) (lf 7822194189957278826520) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400632852) (lf 100067235512366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 6125057700878335901710) (lf 7852597305) (lf 7852597305))) (node (node (lf 4362330141) (lf 13087653934) (lf 4362330141) (lf 4362330141)) (node (lf 4362543159) (lf 102258474024988) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 9371810782835944980538) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678910) (lf 1062939679261130788) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 792724797640802342) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 878307492936286266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11585104749883086422042) (lf 1135002771930857500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 942183) (lf 116561655005256) (lf 942183) (lf 942183))) (node (node (lf 900803498022609028) (lf 3408183) (lf 8781713125362212110384) (lf 900803498022609028)) (node (lf 6862972516324592599178) (lf 86871082516496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362543153) (lf 6862999530218191224862) (lf 4362543153) (lf 4362543153)) (node (lf 1925227) (lf 15973638254) (lf 1925227) (lf 1925227))) (node (node (lf 1140973577) (lf 3539321) (lf 8707908152260916215888) (lf 1140973577)) (node (lf 131403519221903) (lf 774702701744455704) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 954868679756480552) (lf 1663051) (lf 1663051)) (node (lf 13577380159482921549904) (lf 7674701293364533772296) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 12282159251) (lf 1597468) (lf 12282159251) (lf 12282159251)) (node (lf 64324987412517) (lf 7379517368183718068248) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 9371873826633658515502) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 107761669537806) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 140748629475366) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 13423370312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244527) (lf 954865381221548060) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990851) (lf 1044951121154342920) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3547567) (lf 15972810808) (lf 24740957921293)) (node (lf 11068532859376786292748) (lf 6862963493724590800912) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 11953940565910645915652) (lf 7600896314765679738910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389501035) (lf 8559919828922833928200) (lf 8389501035) (lf 8389501035))) (node (node (lf 97316511015049) (lf 3539327) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450033) (lf 6715326495137909162008) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 6862999537914772619308) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564565) (lf 8781388846397831544844) (lf 7852564565) (lf 7852564565))) (node (node (lf 972861642219094152) (lf 1134996726899245086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566751380) (lf 7822284261949826400280) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777877) (lf 9371810779537410097204) (lf 1777877) (lf 1777877)) (node (lf 141304224719085) (lf 104463537258516) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 127554758180906) (lf 9597689991)) (node (lf 31339370061863) (lf 5829855753602429288464) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672815) (lf 1135020364117164060) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676933) (lf 950357388916310052) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3391829) (lf 1153052355081388088) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 7084360451406527102992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8486430125394151096454) (lf 9298113863140357341214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 6567788562548890320904) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 927825091356852248) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027399313) (lf 116559775957036) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1098955282677432332) (lf 2023543) (lf 2023543))) (node (node (lf 2080563215) (lf 819749701120606252) (lf 2080563215) (lf 2080563215)) (node (lf 135802505322663) (lf 810734797835190300) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 109963377180726) (lf 1810643) (lf 1810643)) (node (lf 141304358985967) (lf 6494019616045590200356) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 114361021104176) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 810727101253779472) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866551) (lf 6862963501421172195358) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911015) (lf 1062965522348212272) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3342691) (lf 129757942218856) (lf 113810124955787)) (node (lf 34637770743823) (lf 9371783738148436525072) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147913) (lf 927840484519739432) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976913) (lf 801715504221143048) (lf 7449976913) (lf 7449976913))) (node (node (lf 810731505810817156) (lf 1144021517937393688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617462112403) (lf 6862972505321892069400) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704470204565) (lf 7084387489496965791790) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528069060857626680) (lf 9445471634152094990350) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 1946361873) (lf 1144009973803499566) (lf 1946361873) (lf 1946361873)) (node (lf 35737953542185) (lf 116553870016540) (lf 35737953542185) (lf 35737953542185)) (node (lf 2072797) (lf 138550948364346) (lf 2072797) (lf 2072797)) (node (lf 70927023841345) (lf 104464611000356) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155655) (lf 8658067521) (lf 130852890460196) (lf 155655)) (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 3825639449) (lf 11543085084) (lf 3825639449) (lf 3825639449)) (node (lf 17248788689) (lf 9371846814931498893376) (lf 17248788689) (lf 17248788689))) (node (node (lf 84122371432583) (lf 3211569) (lf 140749300564016) (lf 84122371432583)) (node (lf 90067113590792198824411146) (lf 927820693310242832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833775) (lf 7822194193255813709854) (lf 140200551833775) (lf 140200551833775)) (node (lf 860263) (lf 778296) (lf 860263) (lf 860263))) (node (node (lf 113811198828687) (lf 3457393) (lf 134156257230956) (lf 113811198828687)) (node (lf 61026049777679) (lf 109960827043856) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 954863182198259752) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952849) (lf 1062924286098341896) (lf 8657952849) (lf 8657952849))) (node (node (lf 1237015) (lf 107213926793244) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 9297942723055982067736) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 105564793733166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523849851) (lf 9445480641351349747726) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 11140530214) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1144021520219095098) (lf 99517413499013) (lf 99517413499013)) (node (lf 138001528610987) (lf 954862082686615580) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 116562057658446) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3359035) (lf 127555295051826) (lf 9597722763)) (node (lf 1417261) (lf 810727101253877776) (lf 1417261) (lf 1417261)) (node (lf 17181450430) (lf 9371756724247253647390) (lf 17181450430) (lf 17181450430)) (node (lf 16040960235) (lf 1062965523690389572) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957193) (lf 3416479) (lf 9445804950002544263272) (lf 1140957193)) (node (lf 131404458746027) (lf 864774695634042904) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 13825065000) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 9445777875628221857800) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1253401) (lf 139648916504604) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 9371765728147973521432) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 9297978767246163886132) (lf 2023623) (lf 2023623)) (node (lf 2072701) (lf 9445831922122285285390) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 9003074048749571244070) (lf 11074117765)) (node (lf 100617059360903) (lf 14228414548) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823350956087) (lf 954868679756480540) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258149) (lf 14161133582) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 1071961172301299768) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 6641611572038928285712) (lf 95119232770189) (lf 95119232770189)) (node (lf 1026930679425286276) (lf 105563719991326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127590573) (lf 8707529810309797806088) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559501) (lf 774708755769425936) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622097) (lf 7600770210677578252312) (lf 35737416622097) (lf 35737416622097)) (node (lf 936862535504150670) (lf 7084369473998944649260) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134706483601589) (lf 6494019602851450667020) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3959660571) (lf 98966985670696) (lf 3959660571) (lf 3959660571)) (node (lf 31339772796967) (lf 113259898847256) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564270233) (lf 139650057355316) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975708) (lf 134150351650836) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8781505956480817807402) (lf 11208351879)) (node (lf 57727112241161) (lf 6715299469142098378768) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405487) (lf 819741997224230942) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 1071972720797663268) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590043142) (lf 3408215) (lf 130854635290686) (lf 81605370723245044590043142)) (node (lf 26941189349391) (lf 6863008529720864587792) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 864786790262095912) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485231) (lf 8707610875103090622472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 107212584484888) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 6641602569237720039448) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 6862999539014284247086) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 129751768203276) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421510402190) (lf 13087637548) (lf 87421510402190) (lf 87421510402190)) (node (lf 1107989974220062870) (lf 927828389891653660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 9298086854736732602422) (lf 2056403) (lf 2056403)) (node (lf 140204578889919) (lf 8560081973902582349860) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 8560226089090658467876) (lf 1204357)) (node (lf 1351843) (lf 878307492667850806) (lf 1351843) (lf 1351843)) (node (lf 3825541145) (lf 819750793317302300) (lf 3825541145) (lf 3825541145)) (node (lf 17181671640) (lf 139650862661696) (lf 17181671640) (lf 17181671640))) (node (node (lf 110511187370117) (lf 3227955) (lf 8560226095687728234544) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 6346391609265000529936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9371810785588751548574) (lf 6715398556030482104350) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047028777) (lf 130856044576824) (lf 7047028777) (lf 7047028777))) (node (node (lf 7600842271574581174406) (lf 3252619) (lf 7674728344649111994430) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 116557896908816) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 900822184887795752) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726417) (lf 114358336749576) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691241495) (lf 102265520603164) (lf 3691241495) (lf 3691241495)) (node (lf 8929061900174174208146) (lf 7084360455804573614104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974937) (lf 109962840309806) (lf 974937) (lf 974937)) (node (lf 8255332411) (lf 96766553096206) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 1153012772662345766) (lf 4630585349)) (node (lf 1026919682631049378) (lf 13087801408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1126004372998078634) (lf 864791188308672540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 139652204838996) (lf 1925351) (lf 1925351))) (node (node (lf 10403045515) (lf 3162431) (lf 140749434781746) (lf 10403045515)) (node (lf 24741897609229) (lf 900799095143464976) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 100066161770526) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 1153049056546455635) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 954846689523630104) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1135020364117164072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 81373255860236) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 878301993499017246) (lf 31337759285257) (lf 31337759285257)) (node (lf 11363716797751741415444) (lf 7600896311467144855576) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777753) (lf 9297996781644673400884) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619420) (lf 96766955749396) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 8707655929791062081578) (lf 13221798021)) (node (lf 1035923583015338118) (lf 17046986878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 34638576148527) (lf 954873077803057180) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852564517) (lf 950357387842568212) (lf 7852564517) (lf 7852564517))) (node (node (lf 79174300680324) (lf 3490121) (lf 1062963868517138488) (lf 79174300680324)) (node (lf 130304007577765) (lf 7379481334988652527632) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302198343) (lf 9371810767442782191646) (lf 5302198343) (lf 5302198343)) (node (lf 138554371817644) (lf 7010501413119470108680) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 936845489248256140) (lf 837759150552727568) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477613) (lf 783709901133512728) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 7600896322462261133356) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 96766418878476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550660251) (lf 105564055535656) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855654) (lf 9298086838244058185752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007709) (lf 9297996782744185028662) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 9003074038853966594068) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 1044931877552980016) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 83572547584016) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691372703) (lf 10603528222) (lf 106115691372703) (lf 106115691372703)) (node (lf 6912794663) (lf 14161330214) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 3490139) (lf 127556503011396) (lf 87420906365063)) (node (lf 61026184060967) (lf 9297978747454954586128) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485877828) (lf 1135002771930857512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712696983758) (lf 93467615510536) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516071190675) (lf 878304192119652376) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439284441139) (lf 7379472332187444281368) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 9371756733043346669614) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365750) (lf 8781505939988143390732) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 855771350710796430) (lf 819750800632234030) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772813337) (lf 95660598951964) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056347) (lf 7600923351756606799930) (lf 2056347) (lf 2056347)) (node (lf 1153061709118619838) (lf 11006312484) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 9445777891021384646692) (lf 1204359)) (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 11585104751532957909034) (lf 11677319196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 9371900858127027437632) (lf 942181) (lf 942181))) (node (node (lf 900799099506311300) (lf 3506485) (lf 8781695110963702595632) (lf 900799099506311300)) (node (lf 102815948431499) (lf 6862900443329807499280) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362592313) (lf 9297942726354516951070) (lf 4362592313) (lf 4362592313)) (node (lf 128108541542600) (lf 15570985064) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973581) (lf 3449251) (lf 9445804926912800079934) (lf 1140973581)) (node (lf 131403519221927) (lf 9372080975723843518480) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 1144016568389681192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8657903665) (lf 134149546344456) (lf 8657903665) (lf 8657903665))) (node (node (lf 10268893319) (lf 286748) (lf 10268893319) (lf 10268893319)) (node (lf 31339638579221) (lf 9371756720948718764056) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038938879508502) (lf 138550143057966) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980599019) (lf 1044913185855307790) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 129753513033766) (lf 2483200005)) (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 9224227823600260169882) (lf 864793387331960860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 950350789967396872) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3440961) (lf 13959299128) (lf 13624500363)) (node (lf 59926672416805) (lf 6420241635954756255760) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663171) (lf 7084387480700872769566) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 6346391613663047041048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 7084333445201925619756) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679221) (lf 90169349013516) (lf 7852679221) (lf 7852679221))) (node (node (lf 84122707067016) (lf 13087522846) (lf 84122707067016) (lf 84122707067016)) (node (lf 134702322458773) (lf 7379562404179991855128) (lf 134702322458773) (lf 134702322458773)) (node (lf 729161) (lf 7600923348458071916596) (lf 729161) (lf 729161)) (node (lf 141304224768245) (lf 1062930883168108564) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 104465013653546) (lf 2617319431)) (node (lf 31338833174565) (lf 1144052854756982908) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705583) (lf 16912449564) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241477) (lf 950367283447365652) (lf 15638241477) (lf 15638241477))) (node (node (lf 94567664820356) (lf 3457359) (lf 1153049056546455608) (lf 94567664820356)) (node (lf 1062946280693907620) (lf 9371729694952907980816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13490512007) (lf 116558836432926) (lf 13490512007) (lf 13490512007)) (node (lf 7449960527) (lf 9445471630853560107016) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 3422724115) (lf 3422724115)) (node (lf 4362477585) (lf 864774695634141208) (lf 4362477585) (lf 4362477585)) (node (lf 14027448521) (lf 9371810775139363586092) (lf 14027448521) (lf 14027448521)) (node (lf 1103514964915290292) (lf 97865930522636) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1946329101) (lf 138551552344104) (lf 1946329101) (lf 1946329101)) (node (lf 105015642841255) (lf 86864103194652) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 7600923349557583544374) (lf 1007691) (lf 1007691)) (node (lf 115457138711701987074490430) (lf 91270471270436) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 1153018270220484656) (lf 40134926016521)) (node (lf 57728186064937) (lf 79167521783824) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117023) (lf 1144001175226744862) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257831) (lf 950357389721616432) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3195235) (lf 127557308317776) (lf 113810124972175)) (node (lf 34637770743847) (lf 102264245534736) (lf 34637770743847) (lf 34637770743847)) (node (lf 110514274869385) (lf 864790088797028392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712428351662) (lf 7010555456314998652936) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117108257235077) (lf 927848735823216664) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 9371720692151699734552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974708232082422267924) (lf 7600878309163263246382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8657903673) (lf 738668407972724750) (lf 8657903673) (lf 8657903673))) (node (node (lf 2080579601) (lf 954870335063883822) (lf 2080579601) (lf 2080579601)) (node (lf 31339772715033) (lf 105557411561500) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 9298059835337991585850) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 1071946878650089508) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 96768163708966) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 900822190994817082) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94905178124557991190806554) (lf 1144009971319816220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942187) (lf 138551887888456) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3424567) (lf 9445804919216218685488) (lf 1006739467)) (node (lf 8633913991695816810658) (lf 7600770206279531741200) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8657575985) (lf 7084360459103108497438) (lf 8657575985) (lf 8657575985)) (node (lf 7315742763) (lf 16376291444) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 3187075) (lf 8781695128555888640080) (lf 26939175854089)) (node (lf 105015105904807) (lf 783709901133414424) (lf 105015105904807) (lf 105015105904807)) (node (lf 12175328513094792527882) (lf 1135012667535654952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380159482921353264) (lf 8560145008904202862600) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10671546503) (lf 113262784528412) (lf 10671546503) (lf 10671546503)) (node (lf 64324987412501) (lf 100065759117336) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 9371900848231422787630) (lf 1777815) (lf 1777815)) (node (lf 17114816699) (lf 127552879132686) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 8560226090190170095654) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 954873085252239432) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244511) (lf 1135009369000722460) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990819) (lf 1071972718918615048) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888517) (lf 3178821) (lf 16375513144) (lf 24740957888517)) (node (lf 11068532859376786243596) (lf 7084324422609508073488) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 125908377215173) (lf 7822257243650597011486) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389501029) (lf 6493893499862860808200) (lf 8389501029) (lf 8389501029))) (node (node (lf 114908697059465) (lf 878285499884830736) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288719405) (lf 6862900447727854010392) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 98967589650476) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852433461) (lf 91268860657676) (lf 7852433461) (lf 7852433461))) (node (node (lf 118757524684936) (lf 1135014319085289502) (lf 118757524684936) (lf 118757524684936)) (node (lf 1098977826827436180) (lf 9298023787849274884120) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368585) (lf 109963242962996) (lf 14564368585) (lf 14564368585)) (node (lf 141304224653533) (lf 107762072190996) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 129753781469226) (lf 10134560903)) (node (lf 26940786663433) (lf 684626310882066448) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 1144027563506122780) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676901) (lf 116009483042852) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863553039) (lf 3424597) (lf 1153055653616320568) (lf 43433863553039)) (node (lf 1062946280693858444) (lf 7379508356586416799760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646665) (lf 9372080983420424912926) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 747672308692598792) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1134986279256612880) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783057) (lf 954846689523728408) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912791167120) (lf 138550008840236) (lf 114912791167120) (lf 114912791167120)) (node (lf 1040503) (lf 104463000387596) (lf 1040503) (lf 1040503))) (node (node (lf 4228112399) (lf 837764099630121004) (lf 4228112399) (lf 4228112399)) (node (lf 855784546461073558) (lf 819741997224149020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 9298059833138968330294) (lf 1810635) (lf 1810635)) (node (lf 141304358985919) (lf 93469494558756) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 79791760605864921497911300) (lf 3326251) (lf 127555160834096) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 819734300642738192) (lf 1400875) (lf 1400875)) (node (lf 105015911243935) (lf 7084324430306089467934) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577781927) (lf 14161428530) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198697611) (lf 3244397) (lf 130857453863016) (lf 113811198697611)) (node (lf 61027123585067) (lf 105562780467216) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013061) (lf 1135006070465789992) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976881) (lf 97865662087176) (lf 7449976881) (lf 7449976881))) (node (node (lf 954846693886673028) (lf 107212987154460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133602945179827) (lf 7084333434206809341976) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406084) (lf 102266258800686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872483031964266987576) (lf 6494001589552452780046) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 4362313753) (lf 1144021519413788718) (lf 4362313753) (lf 4362313753)) (node (lf 35737953542169) (lf 138546786926620) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 139650460008506) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 107763145932836) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8658067521) (lf 134151425392676) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1144013272338382900) (lf 319523) (lf 319523)) (node (lf 35737953443865) (lf 954857684640038940) (lf 35737953443865) (lf 35737953443865)) (node (lf 17248755921) (lf 113262583201856) (lf 17248755921) (lf 17248755921))) (node (node (lf 110510650499207) (lf 3244337) (lf 8707718983484380266544) (lf 110510650499207)) (node (lf 90068884532267570048622626) (lf 1134986279256293392) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551833759) (lf 9297933719155262193694) (lf 140200551833759) (lf 140200551833759)) (node (lf 860261) (lf 116011227922488) (lf 860261) (lf 860261))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 140753327095916) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 9298059812248247402512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668971721) (lf 1135007169977434152) (lf 128107668971721) (lf 128107668971721)) (node (lf 8657952817) (lf 1152996279987929096) (lf 8657952817) (lf 8657952817))) (node (node (lf 2080579607) (lf 98966985670684) (lf 2080579607) (lf 2080579607)) (node (lf 6863008549520194945170) (lf 9371729699350954491928) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729171) (lf 7600923345159537033262) (lf 729171) (lf 729171)) (node (lf 8389615731) (lf 6494019603950962294798) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1089541) (lf 3293449) (lf 855775192826708006) (lf 1089541)) (node (lf 125906229502117) (lf 12885426211) (lf 125906229502117) (lf 125906229502117)) (node (lf 102816351084699) (lf 1135006070465789980) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 138552290541646) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 3391803) (lf 129754318340146) (lf 10403029131)) (node (lf 26941055131685) (lf 819734300642836496) (lf 26941055131685) (lf 26941055131685)) (node (lf 140750441922736) (lf 6863008537417445982238) (lf 140750441922736) (lf 140750441922736)) (node (lf 16846266603) (lf 1062977069569114216) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 3441021) (lf 9445831971600308535400) (lf 26939175837705)) (node (lf 131403384971407) (lf 900803493189877784) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 14227767336) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 9445804897225986129928) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910025) (lf 139651063988252) (lf 1677910025) (lf 1677910025)) (node (lf 11363446580124630417428) (lf 7084387477402337886232) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1630359) (lf 9371765743541136310324) (lf 1630359) (lf 1630359)) (node (lf 70926889558125) (lf 90169885884436) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 9445804913718660546598) (lf 13221601413)) (node (lf 127005875364007) (lf 14228676692) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356146207) (lf 1135012667535654940) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693637) (lf 1071972719321268238) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 3408201) (lf 1098982770468175928) (lf 95117487743115)) (node (lf 130303739125925) (lf 6715398548333900709904) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 7600923336363444011038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138554371817700) (lf 6125057697579801018376) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114910844559497) (lf 878296495001272336) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477615) (lf 7822131139562495524888) (lf 4362477615) (lf 4362477615)) (node (lf 1071971074416656526) (lf 100067101294636) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104664461525) (lf 765688906225369100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959676955) (lf 107214597963816) (lf 3959676955) (lf 3959676955)) (node (lf 34638441930791) (lf 116558433779736) (lf 34638441930791) (lf 34638441930791)) (node (lf 778333) (lf 9372080995515052818484) (lf 778333) (lf 778333)) (node (lf 1153060609606910172) (lf 140747421515796) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 9445804915917683802154) (lf 13355835527)) (node (lf 31339370061861) (lf 6862873421732043227152) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691405471) (lf 837756396002148382) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449944167) (lf 950356289538883622) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3424599) (lf 134153170223166) (lf 87420906365067)) (node (lf 61026184060971) (lf 7084369458605781860368) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120437257) (lf 900815587817930792) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452495) (lf 8781397851398063046664) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 107212584583192) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995960976) (lf 6715389545532692463640) (lf 105564995960976) (lf 105564995960976)) (node (lf 1990867) (lf 7084360467899201519662) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 130851279847436) (lf 17114783975) (lf 17114783975))) (node (node (lf 104464276209814) (lf 1144008874291871788) (lf 104464276209814) (lf 104464276209814)) (node (lf 9076653868811560468630) (lf 954849988058529820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9372080996614564446262) (lf 1728667) (lf 1728667)) (node (lf 140204578824383) (lf 8707655926492527198244) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335429) (lf 17249067201) (lf 8707908128071660404772) (lf 1335429)) (node (lf 1368227) (lf 900827140072210486) (lf 1368227) (lf 1368227)) (node (lf 1531963) (lf 837765192095219740) (lf 1531963) (lf 1531963)) (node (lf 17181671632) (lf 9298086860234290741312) (lf 17181671632) (lf 17181671632))) (node (node (lf 110511187435657) (lf 3309875) (lf 8707800048277673082928) (lf 110511187435657)) (node (lf 102816082665643) (lf 6420178585559972954128) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371810785588751483038) (lf 6862972508620426952734) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047028777) (lf 14161526846) (lf 7047028777) (lf 7047028777))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 8560172060188781084734) (lf 7600842271574514024582)) (node (lf 131403519221931) (lf 138548129792016) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769540) (lf 12482723880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726385) (lf 127552476479496) (lf 7315726385) (lf 7315726385))) (node (node (lf 3691175943) (lf 107214866432028) (lf 3691175943) (lf 3691175943)) (node (lf 8929061901273685835922) (lf 7379508360984463310872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 9298059828740921819182) (lf 729111) (lf 729111)) (node (lf 8255266875) (lf 8781442890692871716878) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 104464745218086) (lf 1409392645)) (node (lf 1026915284114751620) (lf 927847087293972544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1126004372998078618) (lf 12214255644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 139654889193596) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3350935) (lf 9003074055346641010738) (lf 11476787339)) (node (lf 59926403964965) (lf 9664004112) (lf 59926403964965) (lf 59926403964965)) (node (lf 614467) (lf 7600878300367170224158) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1071986467847127148) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (node (lf 131404458745999) (lf 1134990677302804504) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 1144027563506122792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 9445399575458545303564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410057) (lf 864780749256523806) (lf 3825410057) (lf 3825410057)) (node (lf 99517816152213) (lf 7822257240352062128152) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 9371783757939645825076) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227553884) (lf 97866467393556) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 97867943788586) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 17047249022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 1135017065582231580) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778560549) (lf 116008409301012) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 3244363) (lf 1062977062656868408) (lf 774698310208405636)) (node (lf 130304007577741) (lf 95667175669776) (lf 130304007577741) (lf 130304007577741)) (node (lf 6912811079) (lf 109961766567966) (lf 6912811079) (lf 6912811079)) (node (lf 1135037413930598572) (lf 7231862342004387381256) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936845489248256136) (lf 878304191582781456) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288702993) (lf 810731499300388888) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9371783753541599313964) (lf 5436465225) (lf 5436465225)) (node (lf 1135041812513980628) (lf 8560081960708442816524) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627475) (lf 109962102112296) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 9371873814539030609944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 9371783759039157452854) (lf 761883) (lf 761883)) (node (lf 115457138711704186634747998) (lf 9445804903823055896596) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1122313) (lf 3309863) (lf 1062946276330897456) (lf 1122313)) (node (lf 57728185999397) (lf 9297843639466133225488) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117047) (lf 927828389891735582) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040927463) (lf 1044951123167608870) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3318163) (lf 129755526299716) (lf 96216999387271)) (node (lf 34637904994319) (lf 9371765723749927010320) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135754491495030974873608) (lf 1144009971319816232) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1144045712696983726) (lf 7010528434717234380808) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235091) (lf 878307490654584856) (lf 117108257235091) (lf 117108257235091)) (node (lf 63225610018867) (lf 94568200896536) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762974726248130400632900) (lf 6863008546213539004462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8658002025) (lf 9003056020057410568204) (lf 8658002025) (lf 8658002025))) (node (node (lf 2080612377) (lf 837765199141748782) (lf 2080612377) (lf 2080612377)) (node (lf 3825655861) (lf 98959536488476) (lf 3825655861) (lf 3825655861)) (node (lf 1126020867216195738) (lf 7822284280641524072506) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1153061709118554302) (lf 855774093315080228) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 9445804912619148918820) (lf 1335431)) (node (lf 29140078370853) (lf 1144021519950659638) (lf 29140078370853) (lf 29140078370853)) (node (lf 11585104751532957909018) (lf 927837185984806940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 827459) (lf 9372081002112122585152) (lf 827459) (lf 827459))) (node (node (lf 900803497552822404) (lf 3522869) (lf 9003056039848619868208) (lf 900803497552822404)) (node (lf 102816082649227) (lf 7084261372214724771856) (lf 102816082649227) (lf 102816082649227)) (node (lf 4362592305) (lf 9371729702649489375262) (lf 4362592305) (lf 4362592305)) (node (lf 15638249672) (lf 15839420524) (lf 15638249672) (lf 15638249672))) (node (node (lf 26939175854093) (lf 3473785) (lf 9445831948510564352062) (lf 26939175854093)) (node (lf 105015240155279) (lf 711652306021744664) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 12885426216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047094321) (lf 140746616209416) (lf 7047094321) (lf 7047094321))) (node (node (lf 12282175639) (lf 1335324) (lf 12282175639) (lf 12282175639)) (node (lf 64325255864371) (lf 6863008534118911098904) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777875) (lf 139649654702126) (lf 1777875) (lf 1777875)) (node (lf 16980598971) (lf 1152999578522812430) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 130853024677926) (lf 4630683653)) (node (lf 30239724216359) (lf 1144019869408149568) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 12482723868) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 116007603994632) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 15570108472) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 6641602564839673528336) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 7379535385880762466334) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 76974940848136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015053) (lf 3473791) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 6420178589958019465240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 95669054717996) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566549) (lf 7231862344203410636812) (lf 8389566549) (lf 8389566549))) (node (node (lf 972861642219094152) (lf 927831144039825438) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99517749035156) (lf 105563317338136) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973286937) (lf 7822284277342989189172) (lf 5973286937) (lf 5973286937)) (node (lf 141304224768237) (lf 1098959680723943444) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 107763548586026) (lf 2617368583)) (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705567) (lf 17046683676) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241445) (lf 1044951121959649300) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3490127) (lf 1071986461069115448) (lf 1171471)) (node (lf 8707655931444491223180) (lf 6715425569931664982032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503843527) (lf 138549069316126) (lf 15503843527) (lf 15503843527)) (node (lf 8523735143) (lf 6272640657369000624136) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 900803493189976088) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858284177) (lf 109962706092076) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298262528114529304756) (lf 9395699724) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 139651063988264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100617327796375) (lf 774706000279355420) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007643) (lf 9298023804341949300790) (lf 1007643) (lf 1007643)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 104465416306736) (lf 40134926082057)) (node (lf 57727649128457) (lf 774698303697944592) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309487) (lf 6641602572536254922782) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577847527) (lf 116010288349232) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198713999) (lf 3228003) (lf 129756331606096) (lf 113811198713999)) (node (lf 25841409253391) (lf 7600896307069098344464) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 900818886352863272) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976937) (lf 8560081958509419560968) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136316053) (lf 954870333587488792) (lf 117110136316053) (lf 117110136316053)) (node (lf 92487031319405306755432466) (lf 6641611576436974796824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704738771141) (lf 9297978763947629002798) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528069060857757784) (lf 90169483231246) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 4362330137) (lf 1135002774548742190) (lf 4362330137) (lf 4362330137)) (node (lf 3825655849) (lf 109955994943516) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 113262180548666) (lf 8389369885) (lf 8389369885)) (node (lf 8658083965) (lf 1098968476816965668) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 7674638259462424887334) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 13087752250) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911276715) (lf 837768490630152220) (lf 105015911276715) (lf 105015911276715)) (node (lf 942147) (lf 139651399532616) (lf 942147) (lf 942147))) (node (node (lf 2885787659) (lf 3473719) (lf 11945836594) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 9297870661063897497616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11806492703664705568816) (lf 98966650126366) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7449960491) (lf 17181597824) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 3219847) (lf 8781713142954398154832) (lf 44531361898505)) (node (lf 96218744414351) (lf 810731499300290584) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772278987) (lf 13422362664) (lf 15772278987) (lf 15772278987)) (node (lf 13577380159482652917808) (lf 8781505937789120135176) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 12282224791) (lf 116559171977244) (lf 12282224791) (lf 12282224791)) (node (lf 31339638464533) (lf 7600878297068635340824) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 9372080992216517935150) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 129751902421006) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 8707800042780114944038) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1135017070347386952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 1144016568389681180) (lf 69823350956091) (lf 69823350956091)) (node (lf 8929278100447367282850) (lf 14161117196) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 17180917816) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 94567664025616) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111478853765) (lf 9297996769550045495326) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389500973) (lf 78074452492296) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559503) (lf 89619861569552) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416622121) (lf 7084261376612771282968) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405532717199) (lf 7822230229749414133804) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 8560036924712169029644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118757524668552) (lf 1144001175226703902) (lf 118757524668552) (lf 118757524668552)) (node (lf 134152566636692) (lf 9371810764144247308312) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368537) (lf 113261777895476) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527069) (lf 127553281785876) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 130853293113386) (lf 11208302727)) (node (lf 57727649128487) (lf 6346364587667236257808) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216607263) (lf 1144052852273938460) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547845) (lf 14161313828) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3490133) (lf 107764890763326) (lf 43433863667727)) (node (lf 1433647) (lf 98965710602256) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 11543085096) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 91268592222216) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1134990677302902808) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 139649520484396) (lf 696403) (lf 696403)) (node (lf 974903) (lf 107761535320076) (lf 974903) (lf 974903))) (node (node (lf 86441664369572064459407374) (lf 878304193461829676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107989974220161190) (lf 837756396002066460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 116560447045686) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 8707628904894762926116) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 79791760605869319544422404) (lf 3457325) (lf 129754184122416) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 837748699420655632) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551866543) (lf 7379472335485979164702) (lf 140200551866543) (lf 140200551866543)) (node (lf 15503777959) (lf 1071972721737187378) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3285391) (lf 134155988795496) (lf 96217938911367)) (node (lf 61026049810447) (lf 7600923328666862616592) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 837769590141796392) (lf 128107132035269) (lf 128107132035269)) (node (lf 8657952873) (lf 9127264264) (lf 8657952873) (lf 8657952873))) (node (node (lf 954862087250813074) (lf 10939072540) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816485367955) (lf 7379481339386699038744) (lf 102816485367955) (lf 102816485367955)) (node (lf 8117540287063797563540) (lf 7600896323561772761134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528069060052320312) (lf 91268994875406) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 4362313745) (lf 819754099167117364) (lf 4362313745) (lf 4362313745)) (node (lf 4362543157) (lf 139646432772124) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 9298086856935755857978) (lf 778319) (lf 778319)) (node (lf 8658083905) (lf 114360215797796) (lf 8658083905) (lf 8658083905)))))))
set_option maxRecDepth 524288 in
private def p37935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238c2ca52ab8ec61d9c31f52a98b82182245cc8bb11714a9e49b88d5920e2352952c7910fd94a8e3a585fd0f8944d63af83ef22694a862fb929f8e6e1eb294ec7ed253716a40f3529990224a3a94bc36d037d4a56384907ea527120489c529190164a3e2fd860c8b0305dc2c0528d8b6a1a243bf52518c02117c928528b86f20eea944c6750d294a1e8968024a50b1e4c3e252838cae08b2940c46d2502016c0f5528188da493490d81c9004949fe2339138a31b158c8c6527d8396079242cc8bb10b149ee0f29279827a06f293bc915113949d63cb87c4a44b4894497527388ea49c63f685ed03cd49be3cd87990c7d49b6021817b0036034a935c5670f321cba934c2ff2101499e3ce84810fe549962b18580a4c71944364457d8ac615f2930c6a52409026e0ad838681330264004809aa4bf17ec3e2525d8ca21a5292dc6e50dd218fa92cc3790855495e3c487aca4ab0db4851525386f210ba928c6dd0fa5493e1f683cea49b11b4925c19f03cd49260e580e703c9228e45d88a2a48f48b446d52458d560a7a921c931125d49061bc83e0a47f18043b084450fa148f6300876108ba1f4291dc4d10a2d48e64928922a46f249c91a857291bb23743d68915124d231e46d8925118d48d648a88dca46711e40cf9138a46318043c287fb24421f44917c923245b2494499522b832606e2914c66f0fd5489e0cb81b890af23c442b4849924a2122912c9311161488e0cb876907c148863fd921f8f0a1eb290ec1932271486e0e581e6843f00e410f52198a42451a8bec0a9064245f290bc07d10d321a448e88208cff19fc33e85aaa42b1ac437752138f3a48463b487eca39f083c33f91cea41f010c069520d852618fa422c8f11089482e05480caa413194434952078ca61a4a902c6510d95480e1619194a4031aac05482c9054147a61e3866b23d147fe32c86cea3fb02cc2f751d586161aac14e51878152461a06ac21323a90346068800b01a9464633d86b1232209428fdcaa503f62fba8fcc5a9037547b610991eca3ef197c3a851f58cf215128f9c69f05fe028414451f1862619d48d751ef83e22c928f6c15b076646228f5c0a105ee0a228f4c20504aa0c0c11e51e7801205ea8efc0af23bd47963398510897712b425d51e3a25a034a8f0c87510b9230e47788c2a3bf0c3414f51dda35621728edc04302f547662bc8180a3af084c316863504a200541c751d58026006c128862f071d474e2de85aaa3a3056c025857b0301473e035824e8d5f012c35751cd83a2073c012482d923e20b28e5c879102e45ea8e4c12b06ad471e31a86eea38b0c7c032829f0c5a09428e1c11706ad46ce33791b2a38321a448e888306ad46fe32e86c883c7078c08351bd808a034a8ddc6b30bdd2226256864b0ada12ea423c0a901a5207e48e88888f97207c42347c38f86177c3e551b9825602fa8dbc06b0b5546d6358866f064a46ce3f186ee899312c426451b1822203328d7c065049946b6124824b002618b415148f58c4221ac48f88f4a357247443451a9841a0134331823090db19bc3494817902e21b2143c2870d3a23ee43e881b8c42206c47d485b91fe216a2a0c4b300ce150433c84da850f1a7414351a78d8e469635386a90bdd468e10686610e5608cc006838aa34321ac43bc91f10ed464e1068309233e08bc31186252325467e004800b049a18b414f519d86120a721b8c15506e1466e258804d0cc613128ccc4b1009a198c26351978962013433184c890eb247443a51958d561b2a445c91f11150016105800500a20dd41e0824ea32709348c8c013053d463e2ce83e4906323bc418518d8bf216028c5c82f1183243446051898e560e328c3c30b05354616106804d0cc608ba8c1c045019521864868860a30307cc60246498c9200d4111517f8d6a02d415048f7902e23dc310517d8d620a7a368c5f90b76182a366c6cd0c4a1b428bdc20900ae0bdc11f484f9262213a086c65b0f81042e085801302193bbe8bd85531ddd45ee77785511c3145e620483f308162d428bbc3f7081a2e6277acef50ee61dbc86d4ef5a24a1dc48684eef9616153c5824eeb80aa19a411f4ed79dea3b5c77582e91ddd3bd677a8ee105c63b6277ac2f505c23bd28bac0b50bdd45ce05885eea2e302bc35582a2a2df244c48a88b4a2db1a243458c6aa2d7245c465c907119545a62e0855b0c151a663448b408d2f1a643118696a2cf158c2dd85aaa2cb0c848b1c6b10de1458620f838f0c6a0a8a8afc6b3053d45768ae87170e22433a8aed06d0e1a41ba8adc4330f421e7c31f5159a28207b428cc1cb0049144e28c85990a251abe258857b0cbe1322356c6af0d5a17ba8abc5c5037545562e281bca2a7249446d51518a42152a40ec81d11ad452e2e08555228e452c2ee87e30c11453e3cb914d851e10c28a5c555229313442a4514789a215542a251458f3a1fba8a1c7970f911bd676c8ef104c63bda379c6b1054510b637a862d0de506fe0e28416836b06fc2ce81b4885710b42f6842aa28306640e481eca27f0cb4128513d8ca61a4289dc6c30d8a18fa89cc1cd03cd44de1f48439226b0db41e7513386da0eaa898c5b907f21dea897c7010df643ea2e3c55f0b12171c2b9512d814e02ac2f74f3782b60e2a767c205043d3ae6767803100563ae2767cf3700523b3a895c0430199) (ReplayFast.packedGroup 6 0x239c2ca48cf91d2165240ac8e50b291476467851c800f2054003536f8cd209061038240a6db107c14e86350536006c1c6536b8326079a3eac6010fa944c63af9130a63b171498e409b8426026a444c037111147ce10491f2a3bf08448ef51af841e46ba8bec21122f945c61089170a313084c8c451a38762468a8b2c67b22c9457e108915e8de708443794233841a08ca118c20d0461130625884c0898f12c4263472f8ace1cba0afc56902bd08b6106822c845f0834117422b841a08aa127c20f049d094610782508537084414d424d841e0932125c20f0495092610782488b0b158c2c2457f8ac615fa2c1c5630b05148e25a8522898712c42615369814e44aa262c4b10989136e25984da85470844151429d84220a72150c21105410a7e108829e871b084c1c6438f84260e3a1c5c21307150e1e10983868713084c1c44f3784263cda975c47925d54b7e23792dea4d71d8c9355201842248028f8c20f23e145fe108917ea3270afc8c95367832206da9b2c5c10c194d8e020809089a7134c2d5536181e64d7e0e6847d03d14d76957877aa6b700ec0485359890e4b329abc6530e9e4d563178692a6a706241e952298ece48a29a8c791261d4d3e2d481b8a69b13442d5534b87460e947f65349837206f40b792c4a68f01bc25b8510a46f1cfc91b534586a61c7a9a1c08f0326455293cc71f119349e446452378abe17dc91b534191be24aa99fc6570d2948de3d68169246d4cf62dc873725a64cee963877ca673039c0768024a5a716e42fb92d2a66f0fdc3af877aa66b204c30653298eba1fdc3c285f70e724bc43d6530792221dda491c75d0fee1e142d887370ef624444928923254124be0bb92dc9133354c66f8899125e0d442cd879110161704404868b0fda1fac34b930721314c7e8b7849ea5070834941492fa52222666a9889919be4ca4204931f03fa2dd43ff892ea66707f45ba53298b86354c66f840926514cc62fd9168a65f22e424f5225a44a127a994cd532652337c94787f51abe24be3c5843f265624bc49888b1265b0d4424f532b8c021d743e853299132352a993c7950f2618fa992c5e10bda1f22991c91511914c860ff81fd14bd4c7e0fe8b68a63b064c04781b6a6371dfc48789310c0224bc3e8488d921a2232916c78b0c0211443b087d0914f48b445353198f16114494b5317829e0794042808b0392146298ac80b26114c4e1fb93118ebe1dfa2c0c5bf0b014c3e2439210a61b04148a445718abe15c2984c5fb16d9226644c81f31aa54c1e18c8360a5ff133427852fb922649e648a8902a4a7155434b5245841a0ee2641c3b919060eea40cc00711de2062773c47b25f509161bc8477113a073c0e882448b031d2c2c04ed78ca218fa641c049045d31f62d381b69133226463e8c831aa1355607b91469907226466f8d550d1631f41a8880b19121fd420485fb190607fc5464c838b861d748b4860b18fe15342ac85b519063b4e3bf86db25fe245a6aac89918fa17ec5b68d5183fa2cd246fc8f111bd2db62e1860c956b019c08449e19e463b4c12c8ee691a324c4468489993c2337c20489e119be2ad444c489d8f2e494a44cc1cd0bf607fc0fe923314be2d9c8b4875f16da1a3c2da8899227207a42ce818501ae03cc07a92910c162d8c5b88b750a9a112455e86e1113922669198b670ebe073421b848108fa2dd45b186010ffe1dfc4878931113224bc55e87d5030a1b840f280f516e12ad64f081cd0bf6337c2e18193243a182c948860d03ca10dc23e854d0fea0d446a281ff156935160c99278956b2ad43458ac31a6b18043ae930696d7084492249e18bf61e5c66f930916d635144f04abd88b64bda4f0c9e1039a337c0fd8d55246644e40f48abd0b3a06748b480f30c1609246a88d35027e04f403b8ed69aab27840e681fb227207a455e85a301e6039c2f786b5053d35169848b6b081a16e42fd8797086e120423c847d1aaa351469a875d031208dc1e988991262243c0fd8abd22d23544347877f0efa1fd4985c7310f894c262fd85c324664874948860b0c1a351421b847d1aaa15343fa875f1a6a18041a1868b260f1b7438f87d5260b490c48053038b1e16341e953018abe16c40b4873d0bea15ca97fc71f120b241c48252fd8d161dfa97dc37924454be6240921c8b03158c2fe858091af064c0f281bd0372039c46b46f5a04209e437a48d782da4b1244ec60111422274478891511ae24d429785d50fad4bde11b83d2a5eb24dc440c90711014bce2b18580a5e31dec973d2e712454bbe2dc85f70abe059439b857325db4b1c3bd52d38abe059496952eb833e4ba60e681ec848b065c1ee83e10b364b1412281bb02e6009246dc5f311b54b9e492891087bf0c241eec3dd0b520f7a972c84d11e224aa46dc7850eba157c2d8873711b54b8e3c492e18e721eb296fc76925b14b760cb92db8b7e06e296cc80d25494b5e2ef85e1085d4b562af92d38e6e15ca968c6890e3d484e23d9212a59f14ec08552cd8bc2492a965c47b24814b26047915491b715cc46d88df124a23c4488893312561ddc3e786f70f514b1e8a98910a58b022c0428024a5871cf43bd52c18eba48c295fc5c503714af61e792bb882e226e44d92b9924a229a95bc78524794ad601d80cea56724c444c52b18dca4aaa957d243121d4ab626688e39262)) (q (ReplayFast.packedGroup 6 0x4f9a89ac18d226951d631a86caa8e7148c2f7547181be215642a81dea26b113c89a546f8bb224aaa36c75f288922562b983ab912a0eaaa35c861105d44ce44a9132a8d31d7c3ae8de6a8cf167430652f18e724bc2a30d46128d2519c8245469854e0acc7a45467855a3d32a30cfe328c23f72a32c2a7056a4172a31c2af20fd51861548f348347055c0d1545f809251763308232a8b7516c22f8455194d516e64684571add5066271845108ba323a3e5c6891579138e22c844d08b63302270c55f09c22364470915311c61f2c48881b109c61df22e3c7930f8d15d602584c88a0f4abc3bf44e18abe171c2ba84e10362210c3e588e312365062270c4e109d2238c487877c89ef141c27b85aa8ce719cc33885aaa8b31bb419a54578a8a0cbc2a154558ffa2e52a16c6532859514e3ae875f15dd51469a0921ea89f07d4587544d8e7a2b829aec78526ba1f42a25c75d0ebe2e92a24c00b053d511e05082e505092dae1648b6aa29b11948a648a3914624eaa22c5b10e6e17cc9df489591be22525e8c73d0e722f42a21d13128834abc916543f8e6e3692a1ed24324594bc697892e291370db422887612632226c1e7543b90ee2212a0fd41f0a1d50e63c28457250248bc3e8418388c60de496b417f830600340bf54378e6e1deaa1ad2390f5950ce36e87d4a8630d2436e871ea85f02bc012451d91ee1472485c0af121550b632887c2a85711b40e692eb06f20f74215842f063e02bc8af54298f0a48da8dfc6ab237d215642a8530a84f177430454258f1611543e8542391ca44c2a10c0a9053d507e02084c8a83b12d42f7541b8cc21d3aa0cc4df0ef9505e2cc8542a82b1cfc92b54138cde194c31f541188aa4e92920c59d0b36118c920489d839a2272a07c045046550363ae877aa8171964a04c6a50c7d239e23987ec9187239c46184b8a80f1e742175405881a1a2c3c05403918212e2a00c67527ff00241274867915e219a371c6e70dc618fa9fec65b09894fee0e580fb03c94fe6466892aa7ef1b6c3c29243278e1f4c06b843703d54fd68c881b4a7e7136c2d553f182d23f1a9f7c5c303714fb62b793eba58e1dda9f4c8d3126a4e6a9edd3230b2a13c40c293daa7cf233c48c53e58ca644f49f1c62f0ea14f8620b88ab915624b2394c7290ea14f7e1f7877aa7bb1e743f953db80de06f29ecc4d10a854f5e0cb81bca7ab1a2c2018780a3d7239499191eaa7a70c9c8b151f98b3647e2078c0f100494f4607c80ff004922ee03288baa79f1a3c989472f870a1cba63ec59918f94f363b09380a79716a40de53c9832606f29e3d24311a21e1436d87cf0b2214c29e2c6a50d954f0e25b87310af94d464059350a783121c0f353bfa5da15ca9dec04709894eee9a087a8a77318040c48761119e24e43e752a78a564a9c3e753b7814a033a9dac5c10c154ece0cf8769090e0f82049c04101254ec63b484870fe54ebe4018785273f1d749cf53ad89024e9a9d5c093275300540bd53a78f3a1fb242ac8d510a94e9636e87d2a7471e143e753a18b261dea9cfc6db0f9d4e7602180caa73714ac9ccc5d50f9d45862dd9160a72f24cc91c9280a72b16e49ca47a18f42477a9cac40526514e4e3c2875d0f9d20562af85170a26132c25b881522a615ba356c01b02f514fe356853f0a454c461fc9310a7230104261538f8b4e1512775c1a11dd54e3647293230efe06bc278538b83523c129c4d2b32269242629892a70fa5207640e8908a70f05640f25385833200929c1c75d27031e143e8537f8bd6152a9bec1eb26f707940e6848a8eb3197c26247538eb2189c3a953798c8a3b3a9bbc19902bd4dd640c88e6a6e71e2c3e851ef901647ba9b8c80b24254d2632a84c4a50317dc92b51eba3d61dda910c04d0cc608ca8f7c769254947ae2c884eca3ab1e443f551c586f20f728d6c8d10a55467e02584c4a33b1b7422d87d4a32300f4020857ea30f06848bbc0610b5545862fc8608a27f01242c14eeb8336009269ac5bf26910a1e1048286957b1ff469a4931833e4a02002c20f000924963b08abc91b71ff446d491f83ea47ba48ec21322c124561f49132843f193c10f49138bee4882486c2112359242e10891c4920f0b048c348ff8422475247cc20723d523ce32384ba91e308448c848ef881245da1b8c20b06e123b61328eea91d708448cf48e9841e4672324c2050c9108ee103823a9177083c89f437584160dd21b9c20b06e50dde1058376847f081c11f4243840e090a11ec20704790a261048288850b0824142428b84120a2a146c209051912e625684b88aeb157c2ba421d840a0872111c205044514b62ff852c8ae7157c2b9456f8abe15ba3e8c6010fa1077e30181de8fa718043e947cf8c021f3a3ebc6010fad14c62ff85308a5717fc295452f8bfe14ba110c2050441086e102821a915722ec45548979176225a2ecc8f10bb1233e47888ce909b23c442648cd91e22332003c90d000d20fe486883e904b243441248bf923e22fa42fc91f10bd21fe483887e90e7241c4394595922a1652472c9151225224e48a8892918b24944724891924a2242392c9310e49229649888a4915f22bc462483d91de20f2413c8ef104d210647f88408c43247431048ad923a22b241ac91d10691c9648587248c4323cc31048e791f218822ecc8ed0bb1239647585d88b2b) (q (ReplayFast.packedGroup 6 0x65c2d548c98a9e4bfc4648720a77717cc9dd85729d8f3b1ca9795e51fe209cc76855e5aa5e3f9291fc28f05aa0ec421545d78bf215fa2bdc0bb1901131e2bd84c6882b1fec91f4413882a175c20947b3869e57923d5c7ab0b9a1ecaaf2c6bf0e39558605786b12ac1578e3fa84aaa88316e4a209310819f002400980ceabc3011caefc65b0991346e68d87371a39577657d844f15dd576e2298c88abb30a6c14e800b2b9d2dae0548b6a91db1adc31f4207840e23b2aebc05f0121575610882a10c6e0092ae9c00f01a5574632b822e93b701144ed55cf8c4a08baae6c0a90535572e32b95c9808a08baae3d1e12ad9571633a824aab87209443c55c18cae56fe01f822eab7b01f44138864ab7718b436555b98cea4822adbc1ef137956d62858094ab6711ac25155b18cea093aad7c05f00b60cd2ac3d587199956b622b8dc8ab5718541ba55a98cea569e02f824eab4b1a7414455a38db63662ad0c67b0495567e0328248ab3b361c06d8acaab3700f404a559980be0932acbc05f0491565633a824cab27044c0298078a8df51bc63a84591a1151be22f845b18c91ec61af84a28d431a84351946f0f6156468ee957eab1f112c222843f194d51aea3580beab1b11742288cb4ab170774070558980aa55daac3c44f1be5561633d824cab070f1c11e424180aa0902ac0c69f051155fe02b83052aed55f602f8024aaf7338c677845718c155e60d78078aaef19ac11f557594d22a5c0f78a80aae7015c334823eaae302bc379543ba8760d5aab7c67b235d55b6018821aa0171a2c1a183f720d93b361cf9006879b0f34137826d1e39164e22a845f18f50f3680582791d990f2e1e68593079506ce0d981a2aad702bc18f829eaad300cc25c918b0181559e0158eceaacb1aac16191deaac714048cd543ba8760a22ab0c327053d557e03e8829915e20a2aaec09f05c20a22a44c4712911556e5238a45004955663ae87fd0f9d555e1ae84a2a9c71cac1c548e78c6e537447386eca14300ec09a94e29fd742841cf83951fd542867f983992141555635286c6aa4301740d99520a7071fdc9c155538da6152aaa8c5050caa0104263554f82b202b401254118f165042aa6c06529a9552e0cf846d03d555263af868f0ef947ae2da868923d5551e2df808b02ea06daaa2cf4d1fc60ae483f5543853a0a8c05482dcaa83010432a8505098941ae866906b0e1e432aa9fc6ab0cba0b1c36551bd858a46f2a9ec689132554ee11b845b204d54e620183ef080a2d42a5ac75d296954de34583f7046e40a2a9ac30f053d54ce1ac84a6aa6354bc7f88fd704c23b42a97d52f04aa09b4771552f9e06095c814552d8bfa1322a7bc4dd0d213b6632d865f0f853b263458bf699ef1a2467b4ec79d9209ac12f82771d8d3b26764827104b23b62764d4f71d9154ae00680ccaa53416c80082a720f9549e3589420aa4b40047b182b320f9548e3458cdeaa4300f404b551f9fd2413c1568f54aa3b3ffc1568f60aa370efc0ad838eaa07546ca818f49055e3cd2a81c2b12a05546e7b29003055a4172a8cc00b003605f2a87c009002a05f2372c7670496093c372950eaa2f096412f8fe2aa2b007c00880d2aa27438c82a82b11eb954460e985eeaa1f005c00c92aaaa1b00fc4edc65d045d27664ed89d8aa173d5c3ba8f6a93bb0c8412549db93b60db44ee55099ed60ab483155078cc208b2a82cc3701762bd244bc73d112d50b6a168692aa070ae47ee5501808a08aaa7fc4111eb953f600780ca91c30c84a7c410d8bfa1d1c086857c912f4c040b488e1112e0eb2a7dc30f29f31ac414e54f784ca3f4296cd2d90b364a62a7ac01b030153ce32e822ca9e3010c0c048bb8cf622eaa77c5f90b761832a76c6710ed953ae3e6944aa9d31ce45d847a1839a10bc21587a103d1539e0258024a6e71d749b940fb820203ec01254e5808e538e05280cca9c302a406654df809201342bf54dd8c6218dc37854db8c56003c31e817b0ea24992a6cc66f0d22535e31286f0a9ab09443b3867b0fe5534e6e186bf1a7953462e8852aa99f084c108842b14014e6e36d84cd273553362ea852aa99707ac2f585a70a955326472928ca98316ec2fc94bf0e563cdca6054c78e56531632c8750a98716ec2fc94bd8afa52f493254c18ea2197c2bf54bfa4ca15f40ad94bd809605eaa5dc5df0bc210c2a5cc28f05a952de3fb8785296b1dec95787cea967002406654b18a420092433c867044152be3168690a95b010c023857ea673527499c8519a93a07ac0f4819d0a3152ae07480ef004952a60528108a5631fb495887eea94f189c1c454a5839a07a2a51c59d0b4e1452a50c6350ea9527e3af92f0a93b07240cc81e6a6ef07249bb549b838e1e2495d5135889e063489a81c71142215c0ef549988ce07a2a4bc19924fd52563bd92e70f6544ce98081692265524e98c88a7245952460e485eea91f00ec066548d851e10aaa45c72d07154e160ce9384a91303cc0f452bb86da113c95d9134a90f15643075273901e49caa42c75f0eba30caa41c47101e607aa939d29b0c1a166c2ce9272a7cf4f9c3bf54818b82156c28b547f8ffa520294dc5e10bbe11d494d947ea903200c58a547f88ea1fb2956c5ff25594cf63af933ca8fb200c977547b8b82156c308533b8b624cec2b95479820a07a2a3bc5ff099a) (ReplayFast.packedGroup 6 0x243c921919cad6f02d415156b589aa474aa3ac62728e95ace35582a0ad63083410882d2a7173b149c556af901a59ba5d0cba1081a0fe46825669901e59a2b56c34915795aae957928c99ef1a2c67b534989fe4d22217c15b085d3c8eb478f22ad5316c496a45358a6a17bab53cb7f2c362e0ab52c65d04615a8e35586c6ad43194c9f18692ad3f1944348969d8c5a1b1aad9c3592b652e865ae83f717415a6e2ac8522ad33189431a8750ad2f59fca6255ddabba115c22e8ae4ad2b016c0484ff58f0a3fd2908c80f08de4842b49c75f0eba3422b48c6250c6a1d3ab47c7890f0a3452b46c661059657227f9d0cf1fe609c47824ec5835606bc762568b83563f02b44c3d5071d066e1ee83e503360e3286bd06f219e1c0c86b5687acfe59cab42c7690fe141d683a90db0e0643527facff527055a0e16786ccad031cacb30567f8c4e18d4363538ba7163ed27dccfb903523c1ab3ec3ef25e159ee355829c81e3197411940eb81d603c2b3cc295086159de35c82d8aceb19841185423a846249ab39c6590e9d59c626c854aacdf1e443e3566d89a2474a081c103004959ae2349144a31f166c8c7566988d21292b33c45726e54e9e23493a6accb196c2ba53df8ebe4f7ab31c05f012959863308750acbf1e748ba8430a9431894a50565d841a0edab2dc46b2aad596623992d8acaf09fc20c56559e6e538c31386350d961f22b29d191036d5946973858cac9f0d1c21d86df093e1c7c48288b6ac9b0d1c1a68b62ac971a249ed56498d121a2c556558f888610f46e75549ab1e552466056478012002c083523b8b82155491d564586a20d3466f56438ed6135c8b351ef890a47ba952c80b254959063bb87a9a5ce1ea22a4c60b0b321522b1fc75f0eba3762b1dd63b2c7b1ce439b8db6ac7736e439e8e129cf739ec75387031d5d516631982110c725162b1cd0e320ba10448535637854218941195635896615942d55633818e032401253678b7e05bc9b35631a4121944add562d86fe58b2b17c5970b4606dab16c19102bd58ae2cb85a303714d3e2cd934eac53084c10783e2ac4b589424b9627a0f2420c2b68facac4b3eec86f856d21cd588e85f849b21095846b088495093641dab08d0b1092e41a2864d0dd1f7215b48645549887a552228bc5170a224b0e32a84c8a35b16c49614ed392664ae420b499f933e2684012498b931626240124ec98d123b223bcc6db03b61c7c2c591ad1201076e3ae8ed281071d7446881db2c2102060408001010516363bc858d0f013c8e2d88f22935b0efc1db872b071d26ae4d589ad004926ee4dd89bd004958860ca8089036d32ee36d8cbaa4634a3c2cd9230ac3f11f489c546783d207ac2f09466a4631e4424487ec8a5b1d74225923083b7076c296561d869a127ab0dc5c10aaa182ab0cc1eb03d216742f0860aac2f10fc21c8c32ac2b067c24181eaac2703dc3758548a2d749942eb8731096e1e048b584ecac17582c57d844515c923d647a823eac23180492188e30ba64caab07c5590c1616642ce85450bd60792b06c633041e084431c86ed0665582e21c843f15dd5636345868916ad552621c843f196545761fb9548a0d7457483554b78eba52da95dc1c725754f1e3fc93c6a80b16e4a02453f8bba14faaaec4452b1954d6154955c8dcb1da437254638ca621b28cec7612339516e0cc81e49d9b0e8c7665419854e518a988d45b0f9a5062392c5b9262115862b08724923f07e448f526b8ffe49aa263c65f098d10563c2841493bb19ec4ee41b380ba06ca9e0c6b12a6946f605491bc913b00fc1154479833e4f0210fc47911390816102821e920f084448348ff858623fa479c03311e523c619088f091b7180446d5609832649fa2ebc5bb0bad581e2e19298a8bf0ed4a2f526b8f1610fc9954381870249aab02c19727dd580e36d94cd0fa552c62a4854709b252c28e9c56323a54bb639b92ed0add58062f7853f816214fa965c769259513d603084f509b557fe1df83b70e561d3aafec1cd03c957ee0c981bd24924b12afcc81129dd449e85c91050742400a88ec9e51495237639f88dd0ae53fd649992390f513aa64999239243d069e7fa88e7224e203c318863712ce1bb4314955b0d22180c5258a3b149e290c344875d0b6a153c36d84cd275e3aa488e89350c0e4c8c9ed859525fe069c4b955f78b7617e42be4967896a18dc25986310ab2259c2a2555b896212cc31886290b82156c349850ea24f18ec318862929de51ec3a7869114960044011801f0032556c51d88030d121cdc89349e58d7e27927fac99b03e2255a4f0c70b220526764f0899d04f209c47fa53bb896218ec31485bf0afe15f40bb8750a0234d043d54f238e6e4eea4bad11b211a1bf488e496781ee1bbc2a1493d8dde152a473c8110bf62db4307893d0ab225d494c85c10b36004431b86310c520064348901111ce1bb4af784ab06ba051c4b3822f049a3c8aafac81108c61292473c6310f22239c3f5501192e207bca9e49718d1225c24b3c96703de2602791c99d13fb1b7c36d89fc933b3c8c8218257202124f649e896503ea250249ec1ef03e224f24bac99d03de25d2af9ced104c23fc2af8d4a322a95476a8e9058abdf0d7c25555ed842a540a211c4230bdd550eaa182d4abd71e5c3e355e98aca12ccaf2c7692bc9579e3cb85eeabcb)))) (q (q (ReplayFast.packedGroup 6 0x15342fc85bb125e05dc68b8dd307ee45aa8c6c5bb0e621ce48c681771b654bee36992faa7eb17e42dd817727ea5afabb8c19725914fb69f6890f096e238c2658510aedf02e40eb576d80ca093a9b3d36700494bde0c6845925ed5dae32d86590af95da639c93deaecf153c26680df2ecb1b7c40e576183de5d8242ac54f099a037c42a56418f0a1d74b20576193323102ba1c5b907f21d7c9f3571788a6362ab80c18d03bd5aa649a943791ca1dda863c403218d491e9c19247235923762f988dc91eb1afc47a53358d12163242ac4530dbe21528fcc5f32e0131f695b9435126526660878998989b016c012452d8bf24cd2087c10f2e2e24cc8a987cd03ee07cc24996fb0a5a31340b091ad18a531362e19717126a23943ae92272e6e314c336c5b1286d14b62968b2c821f07cc0fc8a832e7e5aa40f9866d2e863134b9f85c309260764bb0947b22d2156c04796210bba17e48fc8c7d2902144428b86550016011c0a588130d2619bc9ec93dd08fe043abb0c1f32d525cdc301976118ae3b24617875f088606345fc8c4b18a616d4946855f27ce243c26584cd256631441e985592c265d8e11b8c14aec35cfcb5f975d811606d2626d73f2d5207cc3368c4d2e8705840bb9737185e1d7ca228c52989b07ccb54973f2eba170c24981d92e865d84626947b22d2156c04796210bba177c8fc8c7d2902144428b86550016011c0a8814b10261a4c33793d90fe60c5c0874c4dae6e3b24626573788120fcc5f84c4dae6e127c6178737116a1d7ca648c4caec3170c36885f90bae499432f975fad7a06d2baec43d088630aaba1c1f32e855d6e2d885f30e6e1dec9739256a79f16d49e756a983e619b4b9f8c57125e3b9cb548c52aeb3061c0c68ba2851b0bfc146562d805608820e7c1cf2c595d5e20483f31a0d5d561a3835515a55d4e0b981b4ab9f011405482c52b9e0a7aba8cd9901b62b4aba7c73724ad111e2238d6ead531cdc2f985c3244e0584b549235124e495c61b574d8b4e06f2296c5f30e6e14b2ba5c64f044511de23b948cae931afc3d5574780ca041aba2d4ad0199013e25f9191295a537c02757098d162d4a92dd25b2e115d061aa834714c119b633681f3184546b62f996a8a18f1a3c2c64fa390262db2336c999092619b4b7d873903e6315c62985f30a59231e2f984cd0b6a06e40de816100de5aa446384f08cdb07cc611866d133307cc62a49958a9e1c7a336cfa3218e19b248dc5b50d1213342af93e68cdb07cc33648f5a5ce1eaa336c73907fe180c61789951332314c3af8443031a157c2d885f3235a5254976890f1236191c35d92b311c622e41e983cf2e82127c336805906de0d4447a50c7ae7e3e8c0f981f915061b442a685f90b8645a42ac873907fe30bc6258c5108861e04863573f83ee07cc5945737a63e1632b82c5f324ad431e26688b511a6249c24f85cb2e0a1eaa7d1c73907fe07ccb9b8fa3218e30dcba088b3116a48e447292572e5e17cc69350c787fe1ce4b9b8fa30ea607cc60a8485186e10f48734fa38ea611ec7d18447218d3e8e23d87690f3a1fcc3a981f3182a439c0ee84971f455cf634586891a3d5cde1ff81f703e607e436885bb0bf21534b9e973f116a5cdc61b843d093e5d0e1a88bf8ae83111c1a3849eae7f1e04625573d8da2156c541573788f65cdc594573b8ab61b42b9cc5c30c15172e2ea85cb25c1207638f881d0a615cde2dd86d10ac61da40cb853727ba459c33c84db230e06f29d0c58f274114de3b4819727ba14dc2d551f78afe47dc93257158b1e5c52b9ac5410b551e0634485b511ca1e042c8928ca57f058495f4fa3a1060c6c7d15733851e52eab98c3f307fe102c5c4572f88065c72b96c43d08863682ad6c45d2b595cae56d83ef15cd34363458d0c89a71dac2695729858a482ab93c76908f64f72b92c3d30b1a097c24f57238ebe52523a4c7490e8618fa9f6c5b127d95c863ae81c708ae1e2cb6e932b126624d495c88e50eee0e5c20b571f8b821554304571d8d161632b8dc4312e331ad4291571788964e0ab8ac8e527415c4e22190e2ae230fcc946570f86922df2b86c6d117755c2e3448724adef188c378541f8b7646329e1d3272ded48ee2aa84d10b82507c91d478191ca4c8c3c093c309d95c263b484850fe55c1e3448720ae0b1bf429557038ab21b42b80c16711b95bfe1539008adfb051409c8336adf7204ca77477b8ebe0fcc3bd56f9840e015490b55ff877e1964aff56f78f8e1f143a0913aa5f7163497d871aadeb18ac31e8750ade7054429d8148a7c7188c9f156f19fda427c1cc8fb2a7c34f8492b56ef8c5218ec3a8569d8c465a72b76c6310c761db4b1a5459841e5162b75c6290c621a42339c6730d2124f631884b30c6e12d449e56e98c5618cc34953bf8b624efab73c05b020d5b961f283dd0eca0e32b71c68b2db95b8603b8f24adbf3b6426056dd8eba1e2c22b931aa85b48a4a1656db8c4a18b434956d9809208c2b6bc65924055b562858696ada70824105841ca2e30c8c8b840f1809203c2a8dd51b07715b460528106ad9f189431387a2ad9b056c1c656cb8c5618e436556ad8d125ab2b64d19b2bed5b1eafb96c58e4e1d44b61c6230ed95b06124824b00d219fab5fc5bb231a1d642eb4f95a18207747ca56bd8a02464426256bba1b241cc38790d2ad73) (q (ReplayFast.packedGroup 6 0x2c1268291045d21c6438887d000708fc0018288aff753948508510a553156c954547988e251e2bfcc47525b14e6692188d10db64e640ee9602afef0584b0257f5832606f4afd97f3827a07240f257f18b86235abf7c1052c2915162ac8544afdb065407681e4afd706d4b5e86d0afd305540b550ada0123f1c1cc90acafcf0ecc79b451f8a3e152abf2c01500360422bf1cd291a4e236c69557e182b2074abd9c4652f655f7e047835f2fbe156c0a857df811e45540ca81912fbe556cb1957dfae7618ac319800f0992023c34995f0afbb02bc15157db80be094230dc61b06e920a632184e9010220a425c57d98eba1d7c6d357d783ce553e0de81b900b600f4aa757d5807e195c11857d3815e0a6abe8c5690ac60602be7c63b00220e340c0934f07c1594e2df81752ca55f363958388a62f064c98b57cb838e063422781deadb30ed4b6c57918c86081cb52c4b9117e21aa8b8d6a505ba45c416956a580925a9411882d90c4a02bc19182a2aa9b002c0845545aa8a5e423bec7370ef95356a6a954d033a07b2979c5bf25e5013e2de804eab07096cac146b38d660a82be4d0ab200e0e4c85e539991a2490c9cc57c788da1292be2c80f29dd5f0e11b83068a8f150c2a384d9020d5f0601f8230af7f015c175823eaf7b017c04b4fe19fc23fc412f8fd2aa8b5ef4aa282b31ec95ef615c82b51e995e4680197912a895eee33f93f2af731e442fd880b0f895ede3b083d2af6b1acc14e57b386b2128abd8c15902f55ebe2249432a6f7064c9bd97acac1f1d7c1fb92f6a73314c429785912731151607a960f0bba17842a285a703c95eb60c981eaaf5713a425c57a987aa22eabd3c1691e595e961008d5291af235cbd1c1c92bf51ad635a829eaf430f74bcfc3e10ed65e72a0dd41b07755e76acc81bcaf37065c8aa808d12615e6640784a4af2f4a9c2e893da834306841f056b7a4de496aaa4c013054548c64059230944f289caa4515d8b6a457229fc5eb0a7d58862e29620a8b70724a2d51d78d6a5ada06ac3d5063a107c06a91d705454f6e2da93da89c316dc27046a18d3a1a82a6dc02129b54fde3fc93f6af2b0fec83443fd87fa0fb46eb579388fe4f72bc8c2b71e695e3e39f9748af1b0124119578ba8be03c43e447578cb21d5abc4c7850f5d5e1e2b485670715580e3ea85912c055e161fa8924af07369c22f8d628cef19dc3b65729808a5ca2bc0cdeb25c636cabbfc45f270550762b2941caefb1024b8e541ba8360eda38dc6890e355dee88290610556420abbcc5670ea95976109965caeeb1e24bb0c6bf0f5d2c4e229844f158d040e06f8b1281fb03f4081564b8e6e1dda958c47f25611fc63b4846f0fe14fae3458d06a58f1cf498092c70b194fa6a558148a7cf1cc48a153dfa7be24ca9cdd3eb0ae508669f380830432180c9cd97610b6a38242fd85c3262a182c2af8e0d0a9a15643ae8e07099a1b6cb2593e8aec3020c10c85fb2ee54a1e2d18195250d4e6e10c808327ce5d842df85fd2eea345c98a86d1080638342a685590eba1e0470388d3126a4e6abbbc343157952e61ad94b8aeeb086404185fd2ee745a470157618b0236cab2ac68f08061dfa28bc1b5037a169c28b804b0a21584e1ad8d52ab1f1e2c98d54818d164c4aa1ac19102da06da9f6c6db18854f9e0418bb703de020c6204585a4ca16142de919aa7bf4ae420c53d5a7aa2d542018b8ca7ab10142068cf48f8348a492e913d0f81131e02584c6a7971534368518d82b65952223c443088d412e2cd93ca810707cc04145d58afe1d64932454982c24d3a041cbf903e64f548c68549043217ec2e1860b0a9a15640414287850e0a3c1ad904a8107102434785b518ae1d74225931b0efe17544878c510b6a1334041531b8eba4c6a9eac549262a0862952c04904552cae266854f103915260f981f7163207dc0f9918d043217ec95285b50d1e1024598875d08961dfc48792430faa1b4c36e86db163a2cac2ac80f70a914a968c6821903e6202c26e869727aa4a9486a53d589ba3b2296ac3ff0812102c5a752a58812102c58c518d843217ec8b481f31895073e0b681cea2d702c40a450c78b8a05d40274a2b8426083c1f34a278896563a4ccc74b283d11de1bc847691e711fc463d2910b364a92397c7410e5d213e12e9588902b1a2c1a8871e8d77084c108842a8433266470597611332180c10c8bb71c12170c2af87370b621aec7018689102a374c0c6875f0eee243c427924311c64adc26584cd1c1a381c2ac96130c1636142ee84590a8a310406b81c303bd205634487370b86065c68b88150c22204c62088c71b664c0496390c6918f16c439b85f3244e3b9c0b08deb25aa4d0494048158b8615342ac88c71c0d1aee39b85f30d765dc46e946bb811e156c2d8855f0b86180c0c6875f102a1aec34193ec8d77023c3bb86832592169ca4045c988064ca21d6c8cb25fd0866bb089990c061b442ad8559176e380c70386890b6a13348c6916b1b6608646e9818d0ebe4f7c1f793e71222174c2e49434843345ac6d9918d0da2156c70185591c0e13342da8689144e28ac2a6856b032e551c68b8c412d7e4f5420181c30bee058448889171092224491c88cb120a075c1d687ab0f5a13b427888f3043209a435d8787117a1c7c36c8620a2d71b442ad8e030ab2381c26685b50d12) (ReplayFast.packedGroup 6 0x5176a6f945cb1d329dcc73c1ef14bd5eee0f78c0298ff1a2463f51b7a36e5eeac72c1f31519638e0ff8d52b1c3301464081f1157d637e5b78c0531bb07bc6405319861a5f4a453c7610f164c6445387d6afcf1cacbf358db8bbe1adac6cc46b09515e160c49784b1af11c425458d58c5e1dac1c683e0a75700f49d5581b814a44aa899c73d07de44ca1d5d30102d20eaaa73c08f2592606c0da819129cd5eae01697aab1a740a4135901ab1a3611476f58cfa03a3e3417b9048b19b012c26158cb83e63222c57d8af1801632645088572f95631e12595a10ece4752c62c24b2b3e092431880090a31630e00f802303a65072c60c1fb161962fe0fd8abeb17b1ff46af58bba9e6541c3e158b382c662cac5cc1f514ed62de0f88a5eb16b07ec60458b382ca34fac58c43924a962be0b38163180d62b63fa8b6ca2f70bdc02b917b3157038441e886eb153078405685478a8e042ac53c14501a1629632a93bcb1470c54ac258a18b7e15f2bc8c4e9005a5e42c4fc3c1071d5fc602093fcaf4700a4bd5572582522c129d0cb29017629b2526c56d178d24b6bd181e48ac3315c2b081f319b115862b093a08e6b4f448ac456198ae24b4c4f436f8ebe1cd41b78560925b24b471785fb0b86182c5278a4d2fe924b662b892d03fa2f2a496c5f7100a1e94b928dc50e7224b46fe92e3124e34ac472977cae4b1e940878cd9149e29340ff97f1162124b6717873907fe24b40878de3246633629d0cbcb03fa315a496cd2b0f4a043c66c8805125a62846fe492d8ebe201494084391242249c49692b311ca22e49d09724b1431d7c0c9921d2c3e10dc6cb833f046e127c45888b5256623949d083d2b13f07fc588589d8d1642daba3c3132e8d509e2e08555284e4f62c4dc809043162662de8098a76311e42f693b0b12f03ccb0a58958ed20f92484c6e11211624e93b9302a6bb1cdc3ae935c9ceb39dc73a83c51ccd624637e870f1d55623e2e1922ab11b11f490e588b82ca15c2c44c7f529dd580694984810f3a16a4b0081e8b10f07342f7404f82f2013ac42c0130199620e408860eb10317f42f752e5a5ca075ac3fc35d0951595e22a89332572595abf9c19324925fcc962587d830a06e2c3dc2b71e2161e62509062b0ef14ec2165875b0ea114c22a8c74b0eb319c22f8d14b0e7198421583b10e561d42bebc1932fad5b6633096d8b0e31ff4559586f8b5613ec0de586d8426083c1ee586b97e62ffc5f6845f08b62f549198bf0af57190cbd55869839a1e742408430800719ac34f82f9000523e68d5887522f6186447c51199e4e44942749118b0cf1ffc3ae87d49d7300b475c5865891204143f985e90bda152c2d381ecb0c71cf49df52c18be61cdc96058618f4a043ac2fd46105a6354ac2ec73d080a4efac1bc37908c64714c1b842aa2ff45fc35591fd0541616e3a585fd102257dc3e187c50cb61e5436553458d164d12c2cc55103b5615e40884a4b0ab005c00e8108b09b336cc2644358426084421a4ddd8d123772c29c05f2b355d960c981e4ae2b0374bb253898692362295ecaed021e2a4a2e7c7890e720ffc1b6875f257a173c97092f11242163c9c452bd8ebe105c95e9715115161461a98afcac8b59146a9834b069e2aaac26d84d1945613e058810899b71ce439e8cda888f111cc278ca708763232c27c4390882323a8c5d18b01893ad608d81151d69613639b8ca0a2ef06548bb4447887a111a7edc2b11fb558b6b4891fea89b513458644db89f2018426d4f298c9a58b275ecebd024a3ca2c25cd7b1922113c6b8528783224a1aa26c737289914d60f08534abf7012ca7787bb283d43e687c912fa25e43d437b90f6a1f343e487e870d2205519609b81e4a83357eca329419209157ee7f1900305563f729a0c73725024d048d6503ba17e402412a903aa70f064c0de95fb02764e1ac24c75d2d52599ac23c00d071d43fec2387750ee243fac23d10b0ee64402c22c26d04c23f52a16c7912859610e20f967aa6974d2c7d9439da17a0e747d9439b87360e5c1d08fe887373fb41cd909ea6974d2c85e584182b63cdc231838cb07f11a496c5679804a4734b3c583d832657f2c1dc19707c160e6369966aaec317dcbb0577f9d525dfac1bc3b9306b464c251583388c60de421591c50612128ac18c03d030160be1fc928ca8e31334a38554f833e11ac9b5954f094560b633786ef0c4a1a4aaa7c1eb2a9e0c4c2cd83e4b057177c5b64ed386da3b4c9165657838a595ac14c7892cad609e3c481bea74b1e149d2514f839a453ac12d30f304717b423c514f88fa453ab00d6010fe560861a387caafaf170c55ad7d72f5914e62e1819f0ed2121c23c93592f5a486c2f3860b0b5614e455a581f80d609329f0c78927c160763c4836d27c1606e0ca808922a960668839009055e418a8c1c0a92305605e2fc91912d7d60563c287f90f9d563e22a958e918712b44615813853e119415051cba39623e2c08c31f0cea46ba476c5650ace178c2f288ecb01f170c308580d854a1b2ac05c4f70d2d134e0cb85c509a5602633a9807a39e093c03485aab00b1194a465591ab220882087c805021d600e009800b01293ebe7d78fa7200e0e747f44fafb0063ebc1cd8fc4b0070e941cc90aab003004c0058090afff19341d2803504415ff605091f301c620f443d487d8026))) (q (ReplayFast.packedGroup 6 0x22662a28c8311320444233846d08e211d421b8493085a30646b78d791aea1e2c30087f90db61f4c499893511ca27ec2508c0d24724ae42fb81c52ec2106474c90bb2102231435180a3081a50ea60cc545190622642388475086e30640c483f910061d7c9778ceb1b3636742ff973b1b2213343448e812e8533ae3af83f910064bbc2dc84370f0a4c6c345868919ce5cec6754c19983a1fe43b093cd126a23942dc83f9251a4d74609973b1831320e23884751b2e1ff423384711afa1e2c44c846d08e210dc2dc932b126a23944fd88111aee520467649fba8f635ccb858d8c913311c444c8b8093e3491464149c38356491a44cc9c3032611b423a85c32dda22624e1c1932592119c236847108ea27ec4f689ef13e21ff4916893511ca4f3c4e14d4d8fee4d7244cc19327de170c9c381930b8606f404593ef2c0e119c238889911ae04d48b886cd1a6e08acaa24c07a94e08c2600cecb04ba3f525b8cb711f6606bc7614b71835606a477f49e78b8606f244cd7f5270e4c5a270c4510ec2493c91640839aba138444c8083180a15242fd91693166279c40592730f82354c1f9868921a9279e2a289e716e2170c2d6859d0a9230046a994831a6e352c6af86893166563c1fc8b6e98031d7c1f98c01180e353a600c75f087230049994b71a532354c948875f0a920fcc5b88c07888a30062da98b3251a1a24487931b11a2490c3c591191a992dc62b08d5293cf15242fd936118f234dc6438d5313ce182c2a698210ac1279e6438d5326c234dc63c85490a8a07642ce85c32bfa035cc5989e703fa2dc2041c89909c2020c6ae8c051802301c643d2990b3a49fa603cc0118f215242fd8d53180e170cc46860b1a6e15340ff9821158531e624088c6980330041fb8cde9803152463c92731022581c94c875f29de16b464381fb31662da45ba84511801321ec598abb1586297c58684510c021e2c91681890abe17d498d89331272233c8a984df311531e62a498b31aa616d499081ff262a2aec561960b18031e2c4f4c689263522660418d4689c313846ae80833166226463c82192c0e5eec5b348999aba138464085490bf662cc10c88112c0e521ca778b6f0d12063430198b31ab2356c266979a89c3357427096071aa663940fc81ff17ad13862708bd7166a07ec54644e1b1d207c464340839aba138444c8d5f25be202c3c8930f13d2354c69b85fb31660d1c2a484dd0d121f0484c808306c91f063c887c093d3354c5eb93151aa1279e6b083470d121b7c5954899a3de30244f389e91132300424198972fae4c82600d1ef1812632c44cd1ef1aa6581c5ba81ef03f63224c4b8ac289c335742708899213a63746005119899a153c36d94cd2ab1226684e8899312e4454603509d98024274c4b8a770402354c88ac8112f8d42766008bd703ea07dc53b8d5306ba2044c6c506782c617d4c2e4c0191322c6c6008d5320ce297cc4b81f31669419e44c8b1b31c6300644c881120ce297c60097c71669419e235987e98032264c77498584aa41b244cd6071aa622640fc8c01130a260c6428bd698032264b0398e29133300444c8947128a2a34642c4832fad2266b03989711322f5a600d60731660864b038d5303e629da270cd5d09c23002603d3211aa5300669b85fb16de581c2e18c011aa52dc65b8854898031524305854d30412dc659a98210a8a153c5b844e189c2152469b844931661b7484e44e19aba419c0d28d5310221384c2d84ab190a3004c5c8c80980320442fd860f0a9234dc3e698b30ab2051c36e842d2dbe1a5c88c44e19aba354c408854929de1804c578c81030e07bc6008c070eba1cf420284e0a0cf34dcc5986dd20ce44546a98449213a152288ac81108da519a833cd3720ce153436e85fb3166152430788111aa6112484ec75d08165aacc3350679a6e1b743e685fb3166152491997d331c2354c408846d0c1e61dc88a906705c60bd484e90470d1247c489258e18a9260862249820a49f228c927579b8abe5d0a927c18906da493ab01c1770b054c36244918181e65eb26abd24311a21b6c2a89602957f0c6c1b245499aae4c342a4979b1aa62afc0ff8c04957f5e6c6a9918119024d0c55f579bac12320428b8abf13c707c460245499aae4c34c758c0531c263c46a581f12c0e62cc2a485f90da24eecb0d854d13c635746af8c811ab2064cbcd86db27ee351c4908451114e4a0469e98f38e624bca2a4c1f10a9207c4b0398b31aba357c6408d5b1ab21e240c9855127ee24849504549ac0e170cc59961b0bb635746408d5b03264d042a4934c8a2f5cec28b58f1b1e25cec55f58f1957e145e2e1855b011e145ac70c80f24e651ecc7058eb9aae4c3460298eb1aa607fc55f58ebb16608649a18c80a61b4c345b757238b621cdcb91530da61a354c0fe8c04a61b355c6028c85261a2dbac5fc31b09514c369398d5f0b824a646ae98b3317e4ebc9c98d590da61b742aa930d1a6d62fe2e092991aba24cc8a992d31ab65cecc5f4c85990a3012643c1f5163532165b781fb03de2a34642947b101e3222642c5c125322a34643973b190a62f60b288dab16763acc5e58afb16662bac72d8e514ed63be0f88b1aad0b121cb4258edb19a4e440da58eb900663ac6ae56f78d4a5bdc9e258eb8fea4a3c2cd91d50bf61e44bdc87c70cb24f12c5cc1ef3171) (q (ReplayFast.packedGroup 6 0x43224bbd38712ed26e64da86e10b5207344eb86370c6218a424093dd03d21bc436389b9063644744fc84950936421a4fcd06f092e430a4b7c8050ffe295a370c9b525261b824b5c40b07e625aa370c9b5039a275c7e596ed0b5a16ec370927f227225bc51a8a0d146228e421b8cea8a63153c29846e1936a5bb42dd85c10b5a07344eb8fcb1486587c89c84370dc220144fc8a1112d6285c205935c93f310dc2498a5307e620140088023003e00649ae897703fa267a370c5ff12f2294450989f928d228fc52b855f03121b842668595126a619a7e5c9b50326287ca0e85c31f9550764da92f9143f12ec50f540591a624d488c530f8afa0ed42bf52e7aa8a337a96dc4b125ce15fc1d992db08554b9ea5d92db861a128a968c4b10022008c0bd96ef0b053f2e91996ec9adb17f49994a5394725b1c4d34a419356499a51dd3ad135716a494949138e6e20143ae89ab1225219e37687fd10cd275e25a85650bf6579a4eac6db0ec21f3a4dec68d25fd26e623f879d096a1594b9985ee92fb1eecaa2497b839a52624b8c78b273d12ee25d897112f6103c40187fd12fa268c96889a692fb1ff4207897d25a2293a4bec7fd100625e452b92732b6d25ee3fa85c32c0e2db451d8803137925c64cd8a43097625c431b86311372275c376897b14a2294c4088d6c92f7275c4dc8a43097625c44be897b0b7212c4afb89f50e62295ca0e86db296a10344ea49d79372290c25d897112fa25ec207927325a256da4dcca43097625c44be897b13ae49ccbe281ef1371275e3c4897b0962291cafb873125022484493924311ca4e7ca0289d692fb581c84b8a4692f712c44bb89652bee27d4398897925021e244909243273e5f144bd497192fa25cc4b8960b133525c64cd8a4b002215ac011897d02fa12ec2078a430c6e18c440892d10dda4b6c433d6eb148205944bd897110cd29067e58fcf0d121b6c52052d18bf64a6a4bec4bb2c0e25f452549bd834e26f24bec4bb14864b9c96889a711b605840d393ef032625f2973c7370f124a044909243273e293c968d273294d4a6ebfc96029d5b11d49b54a3b8bc24a6c92696c293a31a2434589d0941f26acba749a18e6e4c1a25dc4bb2ab626824d5d2e70cd926864cd8a2d03fe255a433c6db224912eeb758a2d148612c40088023147626ac4d0856b0bae57dc0bd83b5072212eca9e8965081642da25dc1fd096225c480090b721da00e4327840910ce12ea4d0ca0f101226840fe8972934354f44b289a31342102c39b96512e09283e40496eb081e17fc0088023003e00642fd87911016630c9878a0f132654f44b2898b099a3ab451ec1892e85283e405880903fa25c44b583f321a927d625880110046175cafb89bb8e9605ea4d5d3151012425c25985650b86579498a89ab147e283cbad8a3c935712cc2b285c32bca4c540088023003e00642a785b50d1226ec4d5899f14220fcc0f9964f137227d424481ff2f5a03cc58649bb8d12153c25985650b86579498a80110046007c00c89a314260fcc0f9964f137627e424481ff2f5a03cc4af49ab8b860044011801f00321e2439b85f3260e1d6c3af810f2c6a064c4d54a3b945a290c527926b0eba1b6c49a893711ca24149688a3aad8f07f44bd56c383265bb2968c809251a126c2a792d0ad5703ccbb2567d87ee592e39b866d25ce4a02a66d4cd12a1582e0b29340ac071e44c61554d8ffa0862a99c5d728be57da42ac1c710a953364b781fb13214c1e3d69239260d52ce2399532a94f069c4da543b83f22502a0ec78b0f12295a996c3f126594e5e3c586db0fa54e1e0fe89a0a6671e5c8e951f98b6647e2990c5bf0afd474e0e6941ca13b10341a59068a12f17e49dd50138b7e580a7fbc7bb0d8d3dbe70886df1b153d6ea5693b69eb3100c2028b609e5317f42be4d9b81762c423b8cd9b0ede1dc48368ff105663d626cdcd9b1e521dd47fb82b31eb53ca680982b31edd366e84b877520e5363618991ae8c1317ec3044d7387423ca26a8c2bf2b7d33a634e95348a3b012411744cf899a133c28e489988e235442e092991b2a35442e09299113211b42388475086e36346cd8ce9170e427456a4ce9a9de1fd45c08ce91ae5366e36885c103264f244fd84f90a025b1c8e94ce9a70624d447285b9290233a26c6c47108ea365c6cd8471086e364c60c8c149aa335442388d8ca5b7170494c4d6d8db644226a8c47108ea365c3fe846d08e235cc6cd922d126a23943b0982f1b3648b449a88e51ada11c423a8437279e2d340c9960727de05846a84d9d8b5e1a24b254d6d9b36226423884750b7653bc94c87f51b3a2b546cf85b51ada2e1c84ec1fb183935b6236847108ea35e43af819327de05dc60e8d6d0bee59f26ced4ef0fea16ec94c85f91b3611b423884370f1636746bb8761245a16d43448935263623941f783f90eee35acc798b849b3b366c3c5889908da11c421b94ef0fea1b442a685bb270616d43ae8689126a4c6c47293230eee1cc4afb84b709e601bc9e48d9d16f201cc5634d9d87ee0fe45a64d9b88ce11c46be4c8399062a8a6c8cef31aeb048475f4d6f814a52cca544d618e4e5b0c3a74d5983020024aa64d519b2e364c9238d9499d71fdc1fc935c99072d340fd8bec96ff2dfc5a6807319cd2dfe038807516fd30663fb93830e6e4e5a4fdc17725b5) (ReplayFast.packedGroup 6 0xddc1e083c50c3e001c02887031d2a56c473641278f4e049c2cb85a30cae0a9411780490376158c0d6856d1d0650740ea8b2c835b195c11780491ca1049e00287a70cae049c0d6822f19be012446088f78ada3942460c5970b4606ec2b18b73118238dc0d48e4e9183165c2d181bb0ac610345b941ad859a39e2093c7a71c721e9c2d18597024e06ec7288563149a06b47414127875e049c74b48bd84c21092093c64b006639cc04f869d1cfa1c8c093882f024a030a093c4ad0cae39cc10488f6800b1e9c32b8e730ac60cec1548005024e22f41178d5b009215b471948bd81720b62093c0b91ce60aa419d82d90ac608bc66f804904e6551c72740059d061e9c45e8005075e3942002c7a7041a54f473982a9118238e40938033013e0e4474d8e7d2b02109439188791cda22344128675000a497426e807c91830834a9e82a90c9600cc04f865704e6096c71e8e352b0219d443c88c10d2a137425c48bd8ada05842cb85a30376158c7418e39283a09cc5ae47a79ce60834ae082a50f4e0b34a9e955b1cf2027c44488bd10ea560474d555b8f4e57040198e73013e556aac0c2e72b01556e106953d059a0a9432584ad0cae08247288e791d360ebc173869f1cfa0a24391887911ef230447b84b90cca53da3d3d5c10e6202e473985e70bca16842d185db05b21f24adb8e971d0639441d78e7d086656b41f18e6d078a37846e587a708223a7c74784a11ba630bc0ff955b15d556de2b6856303aa314aad6c657041a16842d186752b3256a4476832b07c1564e2b19196aae3168c2cb81bcaadf19a4bdf556b8082577a427c2ed109d54f6337953caab7176c2cb81470c15551e2b68d5a9a7f1cdc69f553d8ace15943289408a9bb1a9437854cd827e0d9aa53c5db0b2e1832a4cc053023a01f2443c2eb110d51f62809390a87713742614c4d807615942b480a51899507672881ad1c7150562cb85eea80f149cabf8fdf90de20f40714f4ba0fe3d3415890489e633cc415982b705523f7a798cf311e720a9c7a54f3185560ad479853dd85660adc73153d5a3365b642be53a58ac238329cfc40907e631929cdc6230c4a1bba9c9c65905b54e1e27397248a7b167c29e85eea697178c2a14ecda6963b347d383a11f890e6e1cd97c8a6ff308c6d9935583e6327a976c809100636e22d2c5a507c54686329875491fb205c47e44258d3e0be4ac491a10511108e2128422a5c3056c0be52db839a501a081d75101b2040a958c79d25614b5617f97fca537111cc2543df89420f7a2e7c8050b9d20a601688288efb16c43be4d358be634d2506c0292b250cbe1978a0c92e31ff44b851bf8ffa4e7a8dcd83f2535229e22888a6a23b065cc4a50c98b66622a843c5bb302d200640097ae94230aac508506f858e46fa6b9c26d1ae53ae60378eb89feb04e4a724fe18fee4e4a7e9c03f2f791cbe3cf872e927b24f4087496792ce043a29fc5e30a7d3f4616595ca93b70b444ed4fcb816a5c6235ac0b50d693bc618f91af0c5a55aa0edc7fd03b51de63fe87789dc716c49cd453788f614da69ac5b125d933ae2da9654902b202440a4a5383a2597a528c7f71fe9290e40292e0947f2024bbe4a318be65052397c7650e5d289696a93d48b9720142e54a23889656b2123c24707c928860c995472671287e01d93b6942f017cc514a1389162264248432d865a55ba508c2e501425692506c7e330ed27f607997d28deb27f450686f504ea09cc7714a0d93fa3b7480d8277205127f64fe8a0d04ba097c7814a0d93fa3bc4132906c93fb096c13182611ded26164fe89851fc2096c1318fe493fb27f4c69826704de40824fecfd31fa209d47eb498584a609644c249f9842252744eb95d50536006407f851893eb17bc2d181e693af0844005801f015e14624e8c22d0456189400582a093732e745948bab29262f2a4d1cb5f03f62ff24cfc03f2715262e2e2808d036d221e129812106ae221c43088171d9e184cbdf497981c220d44154977864e55c24b9c19f2dc925be0ea91b892db189c9aa496b900e11249d246eb8dd66192473c6eb03261224082986503da16949bf44bb830200940ca8d34834f62b410c410f8976043c0d381f3145918c6398873720262c32087c1a7132218c425d810f1345219e2fd860e8c6312ec318886712d6239c4c8496b8976239c0f88a392a9a2542433c4bb03e6124cc4d943a8c63287c31b863111e64a4440586f10dc3166c8ea41a7834e12ee25d8a43002218dc0118631136a3f2c370898f12de28944b985fb13ea28840be896b26ca219a4b5cfcb09761b844b6898f12e620444b549738dc212ec4da8fcb12de28944c7896d144625ccc5e8a2092e712ec3708a43136a3f2c4b78a2512da16e425895f70e6225cc25d86e11f9625b420689ca92e71b6ca5b496f931e25b4939896b83fa286a370c9b52466290c4da8fcb0dc216740e689d7003e00644b7896b24e6119ca4c810912ee25cc4bc895f03f6268a4b9c9730022008c00f8019133e285c4c598bd1421267e2dc80110046007c00c83f91372269c4cf86db0e6e52da4dcc3f90ebe51f45234977896257dc96d92d092d725bc4b58fcb299925be52189b50dc216a4aad936129ba499c4fe96eb13a243f24b5cfcb12d626d40e689d7137225bc24988130962004431d80230c5253bc0be89770e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x22a43ee87e7091249dc85483cb0c3e2db45c2461f860a0be47c897dd209d15963ce87910f3230f430f83890aca30c230fc3ff101242fc3c884930bda1f749258be903f20864543461d84e23f522c9c7f5043115961f482f186da427a171c17f27e108f62c995db1a9d049e3d2808280a30c8cbe9402f8b42168c1f0400580a2049c0028e730422159c2b2859f0b420b8c355861f005e0edc06a8681103d00be30f8127005e3a8c3818ea0805f049c01782f11d3500be1c8802f00a208f430e86490436217c442833b2c224722415ccef08ba318240fc63f0cb20efa30fc2e3294e014430f8651077e1e9e2b385630e9d0b8e09382e28d3b0bb440f464980a2397a30fc7bb077d187602880051ce60a949ee86ab240a014409382b31cca1c0c7304617856e3a5a1b8c3711d4d0dde72c8eb10ada3a921b8ceb10ee63a2a028c12700a20b8e74b82238dfa3a6a028c0052a7e39ca017c0051ce600bc12d825d04460b8c163805085c700bc129825b1cb9088e017825b024e3a3437e8e8a80a3543471b402f9cda049c0028e730722088c017837700a2604433a82e327ba185c1338e8b0c921bf44328e4710620dc230bc67505c6399437e8e6285c708442b3856505c501461bb861700a2398230bc26704d63a221bbc223000a39cc108856306ee185c30f95990c3a0a4443e91850cc23a5c74e8e91056e551a30fce3904e63a0a30ec5650ad200fcabe46178422159c2b286ab0cba18fa1bbc67506ee09cc13b8e8886ef19d41bb8e3b04ea38da1bbc6750c460014739803f045e0b1c1bb8ea704ea3a2a1bbc675024e62421bad62b1fa5088e11186751cae09d47274223872200147398223024e0dd471982731c9d0dd610885e70bca15942b485a10b4600fcacc805f004a0c7c18e8297052221f43f981ed1ca6197472c82b71a96320422b8d5e8447158c11e8e49056609ac1348e571c666044aa88e431caa027408b864f0376088a171c6ab1dad049e0938e82850b097cab74127800a39cc10886b1024e185c14282b7054a0dd474b8e9505c60dda1bac0051ce60a1415b83748c2f159c2b2866f0cae18fa1bace9706ea18563b98e9c86eb0844a9e8e94850b049c0028e730d6208442b38565050a19ec190863f044e19844ee928b29f10a1609380051ce61ac410885670aca0a1431f82270cae06b466f42858cde06b40938cdf000a39cc16387a6835b096c13a8e6e824f00147398211067602e409382a5077e0b7430e86650cf60a141db80051ce60e4420f8375035a397a1bac85d235639b4747837385d2560a142c33b000a39cc10886b1077e0a1409380b905ba187433d89850cca0a941c889771cbe06b442e91ab1c8a5efc7364371813a045c0614127800a39cc358821106760edc1df812706f223c414280070566397a142c5670aca504a093c5670ad216842d194f9071e0c8419283e4800f261466f400581723a0c0038005055209f419d8391024e0efc1698e5f316606b442e88751d3e0a1474b82e38d4a19643dd86c8850b0aa404f8ce92b4a28441718284824f001c1d88e8304fa3a74ac98e91024e0a2e3b98e94850b3a3c73697a91c8908f6018802f1c9106ee43288310185014613a8e5c800f001c73e4005800e0aa404f80051cfe0a147264005847a01441d882a9013e09f42b18e6d1d363a74741825b0376109474a8e39000a5544748423d8552027c11e8e491cca0a160178372847b01441c88007047a0aa404f8e7f1cd2396cac082532b8d08f61548031047a21740d6882b043508f6154809f0ace15a48d588752b023a34738826705c254d41428619081e627c11e40519ca2001c73e839100a20a2c154809f1d363a0c72f958123c206b2145c3b11d39014613e85630376014474a8005232e3a42028c007037600bc154809f07220dcc10782a9013e159c2b28e8d1cca3aac0d6867510ba21d4028869b0d3a18fc3288eae80a30a2c144840f05c601420ddc7031d3501462b385691cfe5a2475140079ca206ec01882a9013e08241c881550c3e001cac0887910f62184446821b044609ac12986150c2e0dd440c83c100a239acad88e88800f187c0dd800700620aa404f839106e220ae1298e6a800f187c00384111d0e187c0dd80310552027c1c88e8d10560dc61b8956c90570cac33d82692b3238da30fc1bb00620aa404f8391035a0dc61b888648c3b159c2b2940a8377397c741800708220dac154827d067602e42b385650b46165c106861f0c3a20ac1dd8e8f1d361984195867b0c7e566435281bb283a0b645b1482b85ca3a6c1968e448f4f3a543878e968c3b3a0c154809f072218741708e4b005e25bc0d581d5105e20fcbf4461d9d060dac2d085a307c6187c736861d078a0aa413e833b0172394416c81d5180518761e2820d0722159c2b2865d1d361a9431f86650f4e21ac44588772a6a18741ba81551ca1207e335823c8f4f096c1e2823c8c3f027c154958110f620c43d3437386e656021bbc7151d3d001e0038e4f0552027c017861f02aa00bc154809f07220ddc30e828b06e70dc443d40078552027c1c8800706e620ac3d3ce51005e25ba1b9c875103e0a2c14294470c3a0b841b983770782055472188bb1c95001e0038e9a8c3f223c1b8c83112dd06b601882670435001e728809f0552560443c888d04120e44017815506e2) (ReplayFast.packedGroup 6 0xbc40df8649038a17dc1ce87990bda1e0c2f285df103e20fc44681612d9a53bc3fa87db0fb21f749b582fd0e724b8c24c892101720f9c452841908360db445481f110fa32a2454d83b15cd1f9e8308fdd0ea219643f343e784fa0f9c20890e70ea2598432c8ffb0fcf0b6caf68d5287cf42ac3a896612a3e4e4c6a942fda9de1fd42df860b111a5b340e291690ab20f9c43888a9214642a47f487e7083609f417e929b14625bf47aa4a3184fa02e4156961330bd1f9e2fb88a512421f9a454c36d043232a2438d6612d910f9e0cb91b707cd20fe40f879105e206fc324839d2c7617dc2f685df16da1fd43ee925726d624ac46f9301199207c40d38b0c903f0bc41ce85ed0bbe2db43ee936b193a07c40d38ada9037200c97147e790065e02324c1bf05e217dc1ce879d0f06177c3248da90e72200c3d6892b124e237c47293011bde1f9c65a85bb0f3a17b42ef860d08f21f746e4936b22622e9a3f3c1ef174e07c40d38af08c9319243ce82f10bbe49cc4bb8c9b03de2e2a324c1bf05e2177c4bb85f70f3a1e0c39c88030f5a24ac46f93010c9249ccbe28cbc8c931e740f797c5175d0bc60df88030c92203c2ef8b6d05e22c7c0df879d164649cc58b949b16421fc423787390f225f143a9911708a6077458e98bf1f49192617881bf073a1e742f68c3518422c943f387dd103630b4a4d864890370e743f3881b0fba0bc49118b2490371f9c3fa839d184206fc39c879d186a0bc459287910f32177cb66888d188a28c449388e50fea5cbc5fa47e7873a0bc4c158b248c934dac5f042f185e219242068bee8c930e741788c21101e06fc3c897c5184a1cdc3a9880321b9187e40d887085e31e441788753034a05fc0df84050e723edc0b38c5285e35f141ce87990f221e742ef8c35080a187c2dd88c12d9a0bc4c118be103ea18342c98a8085e30bc4616461f834a05fc442856582ce31121c4c40502ce1cf47db41bf837e1e441c4839d2f32311a1fecbe903ea2a1a1c4c791037e0e24597879d187a0e7462385650bbe1f74237847308ea30c460d8be9226a07d406f860f150e156462d43898bbe2db43c881bf073a203c62341bf8bda0ff441f8ead07fa20fc0c985ed103e15941ce87910f3a37c441f87e70f321e6c3c196850712375c1b690a90c9210dc24481bf1b12187c454927707de0f2a324c83f0c920ff241fc3fd0f220e74521883f0bbe069c526c1f11601290e3c885df199625de4078b6c92df1954329857c87fb25dc1fe896f0aca1e44be2817f0ea610140b181ef19b63eda4bbc3fd12de0e743c881ef19950ff64b78565073a49cc3c8879d1be21e642f684790712375c1fe82f092df1f9c2b2839d0f222ef44b79273169125be3c8879d17621e0c40787f125762e8a3f3c5df0f221f6c3f38b6d179123760f78cbe8fcf1f6ca7787e682af188c2f285df297a15f400a8157097a4fca3f3c7db034a05fc2b281630fce0e743c884a5110922ee0fd81ef153d22163a9963b1f8915961ce87911b7215949398ca28acb1e4461385650f220e746dc883f901e60aa2b2c1ef17250e761ce8565107e1e442f684791b4a0fcc3ce8dad0872124c97688848acb17b42b2883f11761f749b548bbb056159241fc493073a4dfa2b2c5650f3a0e744029731110a20fc21c8c1f03fa2e2a41fc79d073a15944029731110a5cb43cc83890f3617b441f8da08acb17b423c839d0aca61845ed4565a6aa0e761ce8565100a0ffc442d0b10fba42fa30ec61d20650e762f6839d08f21594442986117c522160f985650f3a22ec2f6839d08f222140fe85f7167a20141ff873925c6249c0ff88e50da2296c2c6855b0d3122ee2f6839d08f222142b287910f3a05fc45d875311b922ee45d81fd168e10f45d748dd8e7e3f140b48167164610f458b48c18b7647da45dcc3b087a2f9a442c56530c210dc1ce88850bda11e42b2879d17be17dc2f68479032e1da43cc87910f3a1e0c2ef8a431256237c9808cbd111a5b341f048858bda0e7423c87910f3a1e642ef843d110a5b34446875319b6125485e488d8b7e47da442c39d10fb10dc91144998bee07149729280888746a42be439d886e15943ce87990f3617b42ef838908860e74c58883f26d62f7439c85f7092a12640ff92e31526249c8b488e5266a32aa41fc4372e62584484f841120a220fc0f4830d2fb920fe5ee81fd16750e7641f8565073a0fa439c90bc873b177c3c88799073a21f48fb883f08861e741c485650bda1e0c39893e3110a2f7c2fb88051486249c472877b0b6a32dc8b481ff1529221621b936b07d210dc442949d27fe05ea442d09f079240921cec87d088615943ce839d17be32f43c185df0c1a1fd42d89236873b20fc1f4879d0f320e2421b87910bda079c0c9817f0ea60e7484f487d886e17b42ce81e70f3a159422185bb0b5a1e0c5ef8cbd02d2201c46e483f888610dc3ce8c2b194e19240fe8b968c9317b49b544438f3a110c21e81f3185515962b2864903e61e4466b482f83fa2d22324c5650f3a1e442f68649105e079c0c981fd176120be3c8879d0bbe1f740fe8b6d176119262b2879d0f3217b423c83890f22177c324836d107e1f740f38193105d20fe5b6882f83fa2e8a324c5ed08f21e442ef81fd0c922e8c0c98b6d103f1f740f346498f361e443ce87830bbe0fa421c92972146)) (q (ReplayFast.packedGroup 6 0x42c08481cb26d6600227cc67f2b3106ae9cd886d085a4e6c91d419b8fae49cc0cd835906be06ac4b981932c0e170c4fd93ef279226042ed85e126d637bc0f284a100b6603cacd98770a1613e42d58d2b0dba1ff477a8d61225126062e193c903264fbc5b6860b09425eb44538bf330a925ce5ac8aaf03f62fe20d5c46d259a5f1cc368811114e25cc6418aaf08da5f1c40887f5033e07acc36923324e6272c5ae86d130ee06ac4c08b610dba1154872498188da61b40fd8bff13021b7422a8fc9218a05e40d789311e3d06ae0b0941f0bae1cc47fa8bfb03f616e40d58bff0dba52da5fdcb6116321b7422a81d51ed92d766ac8bfb16c22c645ae845518312fee0fd85b903562ffc5fd845526b935666ac81fb17fe236c5fd4d599ab22d82453d7d70b860064008810f2792229c3054c7198ea31cc46d8c709ab32d7c46d8b5c99c71534b9c4ce1803654aa0cdc19b0faf0d7c5578cff18d9066e0cd84a106b20d7ca7787d7301e2db40c985c30bc24fbc0f281bd1ab22fce01e805b114f155404a47d799f2066c23a846d08ce0d7c67087d716a607ec5f947d786be066c233846d08ea33e46708899086e1f5c58c8b6116a21b7445347d783f62fc45ff87610dba1e2c92787d699c361c45548ab3154e138452e41bf8c5e471a0cdc35f033606fc6708c63243a47ec5a74ce1837e0d7c6718aa48e3b240438e41bf833612943fa835906be06fcb34881119c233fc6308c7318ea2f5468ec7390f0a1b74aac85f71d5133fe0f88bf899c32a2c5518a7515622acc603c5f70e725dfa1d5c7851d524caa0dfc19b06b20d7ca4e921d039a48cc93f859d0756268c15f8ecd037e17e40bf49a38856522c21843aba4664874a4e840f29c630ec21582bf0756396a4b9c9a315610eae641986b1a3a07ec72541a1849609343b481a0833712941ac835f19f233844b98d0b0336170c1d593d707ba5f043119598875720441d5419b99fe06d49a7803f2f82301c31186272b32066a67fc0492d9a271e313823092e70d6467c8ce1041a52744b9838706b20d7c4e38c8313e65f5a4e3c35f138e2aa46778aa6938f272c4e38cef889a49524e3c9c717e207ecbeb8b509397272c5f981fb2fae2d4a671c1f117dd33861ac84a50742338c7278973101e33fc6778ce099c7338c73089731c9f203c7274e61901e33fa72ecd1118e50e868588ffb1cb60e841cf90e723da3eea72dd0b11ff60e4c8514e5983e22ffa72bcaa517de07c46314e5598c62d3c0f78bee9ca707149f04973a93a067c0f5897331aa46ba727d8752af5393663a81ef16c133be2288cee99ff33fc22a844d1a1133fe67f845b1a29392e553845b156539265b081fb1565391e9b58e438bc22db2688cab103e22ff2685cd0b1a222cca685cd0b1c7b344452e4d0b83ea342a698caa716a207d4632482ba8de20ac6704d1d969a2d4422d8b609a2334440fa81ef14e9344654581fb17a9342e0f88b189a0b0b7416984ab0cb21aac7fb4d019a0209b41398fe49a0341b41348ff0921303744844c7d9026183a44dc3ef26510eae67c83ab17fa344c6398d07226606341f78d31113607cc0f785f91a6634744bb8b5e87570eac67f8c6717e6200c0f98d0b0bee0fbc3af873918fa5f146888169277d31f6b478c7d1a290eae1d58bf118ca17dc0f78b5110064b8c490892b2486237cb3393011a1234142fc897730c234021d5c73929360fbc1b68bd5075631c4c44949b07de1ce41b683ab18e217e40e285f70ebe4bc4a4993e10b7231d421c8b3312ee31a26acd7e51ab138ee2f397e1225a02b40a44e378b864f2271ac80f095538ce0c981b69bdf22649b54da59e623f9c82682ad1ea1352e34485530e3d074614f86b5053a07442f74ce9acb260fc14e4cdb9eea098c7b94cbd9fae410415c8f3e9943119c2524c45abee467ca0f4c3b89024b6a612c32700b614ec09e8c03815e04225aacc0322f22d52601d17907f23402434c07910d256225f3c64504e23b3a5d7c69f05f20a225b9c2ad1cbd2d8e31195ba968f00a4b7c4b2d826e52a2573c5fb2c35078e03181e29463195c3494649a82e182a25ec74d24c90e761ae8150837f52f40bf415782ae0e740df97c502fd0bc6afb84bd0ab906fe5738a31073a0bc40df86490f321e4439c85df11821d4c59681631f892cb62fb88031036249c472972f16b92b9e518839d05e206fc3c8856b14871cfc0b4817f0ea63f12518c15724e606fc401839d02ae192417881bf101e2e440f794ef2c163282454c61d16712216ad090c490e33b34b66839a907f1a2c1f347e78b7652f23eec00927511f660f781f114c518760fd8a9087cf5944940439d8bbe25dc0ab42fd8c3a3b7a0abc39d1b660bf43c882f10c920e743cc85ed0bbe1f7443883e7107e1cc4b1d91690fce57dca7786d10b76012c26287d90ab2055a3eec2fd05e20e743cc87910f3a177cb6687e687cf0bf43c882f10c920e743cc85df10e20f9c3f387dd10fb53bc0bf487186da0fbc84f43e785fa0bc41ce87990f2217b42ef883f0fce05fc1f394ee8fcf2304442879b82d2058c5dd43e785fa1ab40bf81610f221e7417881bf0c920e743cc879b0bbe1fd424c80b907ce16ec8b488710fce0a8c359835b05ba5dac36346ad80161ab241fc7db08f22e6440fc1fb15cd1f6eaba81fb03e22cfa17ec7910f3a) (q (ReplayFast.packedGroup 6 0x18e404b86c705aa1e6a003d73b2d7e13d434b8d1f2f8a57e436883d90346050ca90809700be01848b387272d3a0b74aa2800683470f64b9d96bf09ea17e434b8d1f11961b442ac97c52bf216ec2b185a50e8a1d3467d84a303463b1c3d186cd2aaa1b1c8d386ab1a0a029cbf081e1066a340a3d1c5632e7616ecbe286d10ab2347cb5f83d909ea57e446585a50e8a128c0d186970f461e6a0d1d6c11b7e11c403481a28f37001c3cd88472a891e8eb9d96bf09ea57e4be286d10ab2232c68f83d90b4a128c67d87450d2e16ec2b182d50f465b047638d028f471b442ac8fcb2f8a57e42fc8563052611c43d18e8c9a071b442ac97c5085a38a267dd73b0da2156468f84f507b233ecb5f97e70d2e5f142dd8563300a128cb6084671d8e340c6b0ce4d17fd340e36885592f8a10b46924cfb8d2e57e42fc85bb0ac61b3425184652d821e6c394cfcb0845169634b85bb0ac65a649f196c50dda3714c038ec71a0633ea1ecd73b2d7e13d468f85f90da21564afc85631ac20f64b4c872887b35f144b38d611c765cecb5f84f50d2e1b442ac95f90b76158c0b883b3094611ac23183d91caa341409c80c72c663bac2d2806c9cab1b34003879b2b9a551271dd73b2d7e13d434b8d1f2bf21b442dd85630286025c009805f230e1d943a883b307ba26146828ff108d6118c14d4d618da21564be285f90c4a13d43a686272e765afc68f95f90ac635843d18e1f88c6128a27ac5f92f8a259c36885592bf216ecb9d8563283e15f4622804b0c4a18ac27a8e1f1caa60dcb678f211c7617bc291912d22d53c8623693389cab16ec27a86d10ab25f14b9d8c450c46189437686270d2e158c3b698071d8e5f14714cd2b1a4b5cec34b8d1f0da21564b9d8d251a071b6cb9e8b591a060fe48684e1f89ea16ecb9d8c450c4e188c34b88cb2f8a158c70f876d300e1bd467c4e1f89ea16ec2fc973b188a5dac31386250c4615f4a0f804b0d2e347c46586d10ab25f14afc856302f65ec46b08015249a1e8c70f94b9049a3b1c72a4e1f9a7a49b4aa244f58da21564be285f92e76311431186250b7618ac313857d283e012c68f89672bf2548404b84f522ce004c00a876d0a4624c4a5e8563306e5b3ca8843d987b20f6c8db4e19a3364c3a6dfd1b70cfe1db2394c7291ac1347eb9d95f92f8a53bc3fa86d10ab2232c9fa85bb1b8a18042a68dc32e7a36f46df875d0f0a501436d84cd2f2d33ae2e892a6875b0eb448b48cb919633acb9d86d10ab253bc3fa8d1e9a5f1d745e28bc10b6a1a2470c4d1f8eba1ce4b9e8d2f0806349468f85b51c3350dca024d2f8e721e142c6890f248646fc70c85b526523142465cceb0bf25cecafc839120ca1b442ac854d29de1fd4be285bb0e7234bc8948e291c3e1a242c28d2b08065cbc62b891707ce232c6fe89bd2972428c5e54d2fae7616ec2fc94ef0da25f14afc839120ca439c7f9900f19d61ce42ac854d0fea3c840378f590806348c69785b50d124bfc9fc87aa9eb35aec86b969927c61bb2790d73b0b7617e41c885850da25f14afc906521ce3fcc80793d71e423d646918689219d403e0a393d71eb242e27f9cceb0e725cecafc85f90722439c83286d12f8a16ec2b18585223a445c0a3835f22523fcc6954f218d16424c7908269201d44a635f8d5ea22f447488b96baa23b100c1f78d08a22f0e449f196c5300e261469550e78bf216ec9f2896f1889437695385d1277126f62db8077137933ae368855929de1fd4be295f92e7638bc70e8e270eba50144728ceb1a51431666e81ef17a542ae8548e310dbe367a854c6dd2b45428eb9d86970da216ec2b1835f05ba050c9eb96c11d8d1616a6f93d52cea161284fc62b2dea3112832c5bb2d2e5dac622506388ce128a719c5c31c6514f6033859f0bde14f4c27504d8422084c232842a8e5b0e2c1c397870e5a621a7fbc38b1f5d3fc6a3082d319bd34fe39c8d3e9fcf0964812479b9d8e506466f45658f3615945924fe59e5a3f041588faa9fb73c5c804827122013f5e7b591070562418a7e9c563295a478a7b6cf6d1ffd1c9e393876c9f93567cacb81489f77002400980d29f6f417c1798f889f4b1e5c2194f918bba178405b4f75a0c60aa47b54f738cea5db27b6d059054e41ea7aad0632dfe42127a8c4b3096a150c0874f4ba0d23d5c15b90b89e8b02a490086b30f8d3ab60548eac9e7f02a41504f33815e0532798c0a930253c7eb3d97b50f8d3bd62fe87930e821f1276bcf6b20120acc8424021801e00840be965c9d630074ae94eaf9e963abc75882a91ec93ac682e8eaf856e0aac7a44e638036398a756c03b01a53aae17590189d4f158cc404ea5801e00840c04ea38dba4192747c689258d3a3671d85ee9d174f4428c4e8980925d7273fc73d1dc539c60fd8ae29b433cc46d04e6f838a3992734c29b2fa602cc0f24e658f1609fc22a93df28493696228845d193536866d28da105723f6a6d0cf33055e3d126b1cda11aca11446b14da188aa116c6d04e63801a034a730c45f181d396e00594f49c9f1984a074e4b8ffa30a26b0c6ad2f6251ca3b3c6e90ece5e4a4e5c6752b32272a6acc46f2239320e5c28c9503de306a370c6e1251d2fee0398c6a97e713fc2634b5da482065c8e283792f3d272e0cb91550d2d26063b4819f07ca4ec419681ea92e705dc0da47d780b6) (ReplayFast.packedGroup 6 0x12a623484a899ab11c40829466997b17742f487c498a72264a334bc7a8624c147f04a45b06629125aec5f70e724c1a523c76121b929162318b5c8b0b16141dd493188da128a475c8992f591746236986d0ba11c6e0e285f70e35232eb2b941091570d24b8a481d84fa59da3d9c5532d591e8e345840d2b1d1d16a4e93d103d51c9e31c80248e375dd445598288b4b152c0874415820a043a1d9c28f30d1060e1d9818319aa1c9c7158a47148a10544078e0918a616945e385c311964be46ef8df90872173c6e081ff11ae2c322d2c3b3082a203c49844159c5a0ecc20a8e090eba1fd40c18cd518a616945e3871b1bbe067c926846d246607ac0e08df90e8a364c22a8e651ab642c4251840d03351d16629818319aa03ccc60471b9c5a16945e3818319aa1c6c228845b1bf2364c9b098c08e3716945e383b307f21c9c7158e2d0b721e143fa87a3263516963938e2b0bee0ecc20a8e091c5a1e143fa818319aa291c52285c31196064cb048ddf1bf2071491684511266212495c923908325d843d797d7037209f46ad86b9094216160b0976f05b110563938e2b1c5a16946ef8445082a24ec45c83b30fea4cb469343b38b0a2f1c4988585178e060c66a87271c5649cc71687f907661844307859d0b82178493f8e1b249a37e434494411bbd0ece0c18cd50b0a2f1c38d8d931132519c07983b28e3715343938e2b030633549398e2d0ff216145e382df0dba1c6c4bd94671bf211b4a088ddf126a24dc93b89052f0a1d142168545161a1ecc6ad879b833612aa3a2c18319aa519c2368ddf0e4e38ac9398e2d0ff216145e383f921b51c6e0c18cd50e4e38ac9398e2d0ff21b7416f98770b0a2f1c86d81af1e4e04f41d94585830633543938e2b16da064cc0785e103ca079c2c292731bde11c471698770dba1fe48844585830633545b685e10326079406b980f0a9a170c3938e2b148e291470488070b0a1514a3d97f301e604fc7128e1b036e364c26686df319a0d1c40e908b09d23be22c2c5851c110ece66d8b0c8307060c65e8b0c830723ac3a28e090f362f1c2e187271c56060c7168977101e177c2f8861128f648442a68e1b1bbe0ecc48189272bde356c35f97750e3660e46fc43b39c361a242da88e52626349a0c1cc5311d61d14704879b178e170c3938e2b19d6377c9eb96052ee2349c70d85b50b925cf46e083b31c4a15643058161011617dc0e18785148e29140c1816d1bf24b14075845726e624cc42492b903ae106405c827d1f2133ae3c2923d126624d491c88e52ec2356cbef8e1b279e349a65ec1f118a523ae39388031c551c9e65e8cd50e8a38244088727178e061c4758e2d0c0217ec67c8b0d290e4aa4712928f1c361b6c2a784cd0b5a1d743fe94050b2a174e2e98cea997b32f43938bc708160fe470491151bbd32f64758e2d0ffa1d742fd8cf9197a2c3267cc727178e336e0fd8c528e4f581c704858511d638b4b038e090e4e377c3a28cd526120fcc3fa87610bf632f62a291691c4a386ca64940491d74c545e388eb126338240fe8c5291d74c545e3927319aa1e6e0f78c528e4f1e6c5e38727161a1ffc2fd85b9081607dc66a989722d248cc6c98e1b1bf21a24ac747278e4e07e466a472791961c9a3cdc79b1197291452385d11c12170cbeb8c85086e121c6c98e2d0b4a38ac2fd860b0a9a0d1c55e87a38d16349a2e8c5c327ae24c401e96048b4b17442d28d928ba31614c4b879a8b4b17442d28bc68ba308040fb8b0d0ba233522d2c3470dba16943cdccd50e8b07cc62945d18dba1742393c201178d17465238a4518a607f45e385c30ba20cec3938d9301e65fd498b4727867e349a2e8cc5303fa2f1c2d2c7fb0f0a16943e9893b265e1fec3c285a50fa624cc91c92b90b86291c52285d10e4e314c6fc81ff24662c346ef88d707d23702393c5c3148e291430585f118a6495c0ff9827161a0e5c46b8dc08ba3170c5238a452fea16162c28b0c8b4b10dc21f921d1bf116160ff8c5289eb17ecc4143b39006153c26685ff0eba1e1436d9405254e4c8c2e889bd27b62f1a0d1c329235d001eb9d85bb0bf2001c70c8584800f5cec34b8d1f11965f144b386d129de57e4003835d094204fc0a3814506be1b340d183b3041e1464c6f973d07ad0f6635f8d2887af43ec80082b91ec50f361388efe87675cec00386d1028e0d7c1ec973b2bf25f14465800706ba53bc3688147028a0d7c0d186cd027e12844b39503042214641e68cf90da2001c0a285f92bf20d7c36695032e76232c1ae814703465afc2b183d707663114312829d085207421ebd73b29de001c25086d1027e051c0a295f906be1b34be2896711960d740d19503042214641e68559085a347c1ee8d251ac10f3634b83d722da0f34137827104b23b721e6ccdb03ba0f347f743d7997a54bcaf941a38d9a1b442ac85f92e76158c00583d707b2540c7e5829b053e457c2f786250c6a109c62281a30ea10f6634b8cdf2a4654c21ebc0090d9a16ec2b196c111d60934a81867f1a7a0f5c0d1c179076d001eb9d85f92bf216ec0039191295a05240d183d903c30b740f082d287b31a5c3668ef11b42337ca918d011dee3c0c1338ed0834717e42dd8007232252b4b9d86972bf23b1c7f881a305ba0786bb596a283471b349734007ae761a5c68f95f9000e005c315820f0422)))) (q (q (ReplayFast.packedGroup 6 0x2604417898107fe1e347f887ff0b7617e40f986d1168215342ac8781280a2d127f8c18b0b764a444c081f3169526065c8818b0b760ffc4c0928f0fea318c5e08ef18da215342a285bb0bf21e04c108935280a49ac5d693611705318e0c585bb252215824c0c18b0b764a441ff85bb0bf23fc43ff81ff0da229ac2a6855d0f02608449a8a6124d604149af8a66905f07cc59c4287a756421a0c5c493031653bc3fa8287105e204c4c08219074f0e9c66b4981a9de124c409882f0bf2062c0cb9653212e0a1c0ff895b201e065c29c84870e8920be14394ef0fea062c2498813213e086441787690b7617e42b1819f228216aa143d4ef0316124cc30828707fe10244c0892f10263bc46314287b0c253bc3fa818b050e07fc2fc8981125e43248af916921ce45b485b515fb0c2478454a83e70d162a2a864c9810bf2062c0cb9653212e53bc24988130a72121c3b48a2b1bf12606c308981238d427e3c68981831653bc249898110253d4602380cc912317cc44846d98f161b62793d15f2e553b4e7a894b08a730e9c29c4981890e260233cc5f30cf135362d88d4c8dc3202c3704be780562f9a50fc135143d1e9e32987a69b3b0ec4b404a0f8bea43224d9c0472691257618d813f259d256601197ce899f12bc26748d38b8a61ba459c7fd30b122464028a0e8f0f17ccb91474d8962539a36cc4511da51af64018d9c8cf32014ba745cf87f24cf22e5c20f318914de050917a897717acc54418ba9de1fd4249818b097608649cf8cd70316124ca7787f509760864656853703160a1c24994ef0fea12ec10c973b0bf232e421c85cf193e4bcc8b6873107cd12ee0c5828703fe1b442fc85bb257a07cc54f8a950872173c0fe8a910d7a4bcc0bb874d2ebe175a0c5c5f90b7614dc84b81932ca6062cb9d92490baa05dc0b7909f0975062e29b819303fe062c4fd915e83170a1c0ff85f90a6e064cb2994ef0fea1b442a685bb0926204c8aa85cb15da256c4ac895d15f22b843af8e6508725d54569849f116222cc45a92b3114a2124448878103164afc58345cb8a6e455414381ff15d62bd421c85cf15bd14de8bc8915050e07f45ce81fd0da25ceca7787f50a9a17e42dd8bab0a6e1e045e04537887222d47934287850e172c0cb94ef0da216ec2b18493102614dcb9395e50cf2136c0de46bd94de618452d45cba9de1fd414392330b96124c10c91c68b970a1c91981ff0b960a1c91981ff30c246da143c1ff29de1fd4249828707e6469c95e8219273d0a1e2fc8493050e469c35e86d9034e335a36cc1ff201d1af614391a729de1fd424986bd043220ba35ec1ff0b972a7c0f78a6e850f61848d38cad2392479cb81973b234e1d7c9fa82868a573efc0ea8f62850f5cecc3094ef0fea1b442a690e7199e17e42dd878111a6249c34485b50bee103c4d98cd3193e133439c85cb16ba5d2429594950f0e320437e86df0db21af41438c92a3cf07fc8d38e18a3c31cc439c92f3152147268d39861238f07f45a151b783fa296a8d3d4ef0bf2158c249914d1025467e395888ca32344b4ba251318d5a44c48f38108a30f0fcc1ff8c98a2bf0fcc1ff8ad68ce725bc3394af795f62bcc57b915f280945ae9109532a2bf17e42dd854f0f0145560c989faa29b0734b00469192de1a428a0c487033e45a49d8854103d516960cb84830e8912d6a5694df05ad12ce25984b50b49447688e9614a27f10e4858513786aa0d1c56a4e538bee394a89ad2c527d1265636f8994a2635f948a05129a3360b5a88ec16f02ea4f42867c5632ed6469a393c193249207343cb90cf2fda17bc3938522a22f488489f478d83fa1e32496c9671259377e6ef860a925b064c2e1892d1d4a06e2076c0ed21ad436e08794aaa1af064c9248545021e435a496c5c3032603cc49650d7a58a00940b98e32a1a307fc55050cf81ea60f273bce772d82406a851c06f27913a1e74396c12a75422e0b09226a093065404281bc9aaf07f4533471d8aa21b6c6ab871ca01f07cc54f4ff38b5619fcc0f4ff183fe29c27c8c1fb16293dd60ff81fd14e13d669198b429e4f4cb45ac4f21889211145bc4ef9a8a215ca77bc65125113bc62e195e9032e1da4b1484872fad3b762e1819324f53b46494887f0575188631088209d1b067c9654e6589121baca4e810f1d151bae24486eb020a16a40f54e558b3616749384e4d8cde535c4364e3b9eea4212716d1d50d864aaa715cf8d24d24122714c489066d389601d98030199386e11882d68de318bc3784c61868e0d446304e1983e62a6a704c27d066537e624487449bdf179c0f24ddf8bc207924decb4903e229ba3c6c1ff0f1924560fe881583fe29b23c6c1f314b51bc631a86f088f31a3438f44138a9e26f21e5d3fb020200921d3c5c3090e4b3423c93b12f5a45a42f385412bc90a062fd860a8473154436d8814831f08dc981948083170714220836d226e4a5c1d389150796104c0c5818f0b9a1e343c7864d04720a040eb803126e9370624094a49b7f17ec405860e9b2746ac1034d618bfe1d7c1fc86890a9e4a34266890f147a2344a684b2b8d122caa455c4cd1155356e2ac814e9a7b1d941f04d278d165dda692d4e105a9347e1fb931a9a0b051cc074d0381165d4a680c343213133ee2f0961a99f317a42f5914c99d70024c4244a9901e12a266dc5550c21) (q (ReplayFast.packedGroup 6 0x2ac4b2485cd0efd063e23b81e9042a063c26d83a703d203b40c7853f192a111c658834710120fcc242849e8a7f11dc29f93430b211dee0b690d68b23151407681e9031616c46fd877b0b2238723bdcd7719da10e433cd4810b9b45bc99645918d120d1c21d9757093e22d445b88e5120a4a344ca875f1bc914fe3fa8b6d301e178476e44db8b86136a0c7c1ff03d203b423b8b1515f22a7c5699755087614e44048aed07e6127c45888b5256623940c78ab089b7337452a8a5711ae371a076c1f308ee07a4076988d19ad03b610a81e908ee03b49198cdd1dce328a076c47703d207fc10a849301da4be466b4485916222d495988e5031e31ca076cb1519ba29546e380ed26f511de0f4843583fa2f220f4c1f303d10ece2a7970683d320140c581ff042a07a42b083b30b8610d423b853f0b2111de3b48485032e28ac2e195e9190910d640287370bea085421a930d195a1d7c1f987871a6a4efc4488161197212dc35c847f0d7e327c640835b247e589221ac21515360b7c40287370b62122497c88e7086a19e449388e50ef628fc55344358b864dac2f0860b03262b644258173131615721d9c56103d2062c0fe873703fe08541d98435312e2ce423b8b3d0cf2249c4728a3f166511de402847716662cd447a8a3e886b201421a8a6714ba102441f43b387662d0c9b0895517390ece4028a5b14ca136c1d983f30f0e1afc52f4531ad56204c72141e9900a062c2b081e90b9a14c42e185390b23252c65c4531831607fc2b081e90b9a07f44a98b4303fa067c243854527624d640f586d322d2035c5d586791242249c46888e517821af45e285910a61254e3b481fd100a1cdc52d8a6114ce067c243843b1ca60dac1f045cd900a1cdc2d885cd12a6111c65688ab0ebe0fcc4488347191d254e2e185f5130220146e58953268126062e188050e6e1d7c1f993bf12a7058491545cd83fa17341a389528b9b17345bc49558ebe0fcc4488baa92a707f45ce88050e6e16c43af83f3115622442208b7a89b7299426d8a6683d315840c581fd03fe08540f48f5925f214fe7738c9e886b298c7468a5a83d307f40f492f9195a318440287370b6222ac2208c9283d3201439b85b112a607a459b8b3b08820d1c45541e98f3a1cdc2d88481039a1514a6a8435021e290451d929303d2527499c853f033a27d43028b9d12aa0cecb26963302a200fc726898516b1255640288ab08822e024a9ca6514c21104ba088aa9297422c9a048ab87e622aa4a1caef1966369c50a983d01db073c07648aba63e1dea44ac5510d1222aa2e6cb7b09b71d7c1f98890842b07cc1ff80b103fe136c40481830b6217d40b4873d112e22549638179042a0dac344868b0ebe17340fe89430bf64c5455991691a45250e2fd839102fe250c5a58b4110164d924a1c5fb128645a45cd93511785250e4a1935114e1250e577880b21591736058818307221d4c39e83ff2179136e1ff80b10ffe1d740bc8182831702c40c141798bea05a4c3140b183e607fc2e6818b02f216042fc80b122d22b7a058cc6302f2062c2c080b10b9a07fc6d5926b126a23943ae87ff0bf2124c64f81930da2594c2a696bf02de136c2a2894912962b741e59821251a5eb456284831e4d136e0bc818b0b02318c2e68c9f0da215340588dab09b6250cc4b8dbd304235a24a1d26b126a23943ae87ff1b465c446de45cd83e6318c3ae87ff07fe05e42fc81ff0b9a431c8b4882f12a6071436c926b087e24ecb0d88b9021e127c1a88aeb1546250c2d28a8a92a717e42e6916903fe02c457a45cd83fe318c3ae87ff07fe05e42dd85f9105e1b442a685cd038a1b64935843f126a24ec3c088b9093e0d4463585f90326594cb5f89531bb6625c673495395d225544a9911d159917360ff80b119721b44631875d0ffe0ffc41787cd016205e42dd85f90326594cb5f816102de2884b8189670b9a625c6be45cd8eba1ffc1ff882f0f9a124c4c09181086e124c3e6875d0ffe0ffc41789812d56070407981932492594c2a685cd0ef32874bfa45cd8ffe1f341ff85b50d121e0498d85cd0ef12606245898094431b442a687ff0f9a16ec2fc894f15e6253457b884b0f024fec1e58437126a00940f2986709b217acaa9498193de2882425c94f129a1d145644779821e20241ff88b51096127c0eb833b0172516489a44db8aba1b42058c1f309b617e48b481ff01622a6a276c68b0ef1136e0bc80b1031616049aa81f309b60ffc0ff80b10da213b4b818a9a89db153466788090b7613b23bcc3510ef120be1a388010892489240ac6db0e3e240446892432231136e26d818b26e2158226dc1f3016207fc2fc84db22d2386226dc1790162062c2c0918718c6136c66785bb2e061b442a6880909db17e43c0940519a5136e05881ff1c3102c60c5879702f216ec2fc85631ada064c0e69233243a60f497c96530bde1b44033c5350162148c2b1862d0c7218d43b685ab00ce136c9b3417983fa07cc5a181ff0bf205e48b48a6c82f317e42dd818b105e1d2c2be86d118c607fc2a68179101212dc40a8545178216d43448ef108122eac9358935264613b42668b5a902b15344048a670aba29ac3c5843f0b6a1a24c10931b14c20fccbf78a6482f3062c417874b0bf2450c2dd857d133205e440a93fc905f07f42fc882f102b45a440a482f83fa) (ReplayFast.packedGroup 6 0x2f2c1288ba3170a2e4c22d83ef216109465e5944b0bee1e1412881830b621cdc25193070d16066a128c5f70b3a2f2c0ce85f90da24b44a5e9745219e586cc3b93850e624f8c89e828729be487c12882dd124e066c472899d0dba5cbc5bb42f181463314051853f243a60f421b82f10a8a382c2fb8e0d0f0a15c44999239243e1ebc39886b9095e58f2178c0a30ac2382c90e8437014617dc3c28571126648e43d7921f0d721cc4b1e8193307a48742fc86d12ca6507cc50816f09623fd4178961b079618ac62242f18bf2594c36885630e520bc41b38e1a8ae31e149e687d30dba35c22b0c0a31c1914fe0518bb6875717dc1d5453d814658fc6dd8dd91c2a133e1f78178895f158c2fc86d131425cec394813f027244a2242cb4916762d2c59c8b370bee1ce422d8ea927990e9e3af83f30efd0dee398873725e6060a141c75d28664abca404245821e03d449e421582da0dec9bb41ffa6d61784b2941fd8ee641f20f9c01d29f907a6347807504f5076e4b7869283171e3c141841881db17dc97140a383e6028a058c5f50305028e07685fb0162062c30087ff03fa060c2af85f5090a170c0ed81ff22d2182c2ac8cb9038a1e2c935843f12664ae446284192da612bc35180a30a7e126c2048c6b0a6231ba0edc4850b86062c0fe87ff01da17ec305854d03fe45a42ac81db0812126c63581e918dd076e26780ed0bf612142e1860b03fe15640c587cd12ce45a410a81fd193e153405881830b621d743ff916d0efe239429e8351074e076c4db82448a7b31bca028c6a874f03b42fd84850b86182c0ff85590a9a02c40c185b1031607f41a883a703b632ba267c18b03fa1d743ff882f192507fe0c581fd03fe2a6a1d3c18b088a02c40c185b1074d12160c591c703fb1f3430080ed0bf602c40fe85c30c16060c2af85f5090a133c8b489670a7a1de40e2878b24d610fc49992b9118a5b4c20c84af0d46028c29f8409139e5fd229fd26b127622e449a88e5087e16c43ae87ff0efe20bca06961d0d0e1a1429f453d8a8a16c42af854d0b861d743ff86010d1214f43c5926b087e24d498d93db081213344e997f48a7b170c3ff853d08122724bfa453d8a8a1d7494688e5280a37da267c485016203b40fe81830bea16c42af85fb0b86182c2a681930ffe18040ff84cf0a7a17341f981b90ac205840e2878b24d610fc499893710924ae48a988c5120a075cb6984190ae615c435185908b9b07f42e1819301da17ec305854d0162060c24281ff099e14f416f85f50b62157c3ff860115ea07143c5926b087e4c6c499893512761a1c34292b9118a239445c96d3083212bc35180a3281a587429fc73311f60a2229ec5f50b62157c3ff86010a7a07143c5926b087e24cc49b88492572454c462890508321a8c29f96d3037205842b981d70ae21646399873b0ee600cc24d88c30dae1c7a29fc75d0ffe20bc98d868b154514f656484491a4e2aa2267c1ff090a02c407681fd030617d42d8855f0bf6170c305854d03261d743ff860130421a2429e853f07e606e40b08ee30e661cec2b081c50f1649ac21f8933126a4ae446293db2da6106435180a3099d15864a7894d190a2b9229fc48503fe1d743ff928d121e490c9358af48a7b1ffc564878b087e4c6c2048aa289b7120cc368414890b03b40fe85fb0b86182cc1e8d45246607fc24280b101da17ec0fe988d03fe170c0c1921d086e16c4305854d09b6586c5578d2706a21a2c0ed8ad089b703b42fd81fd311a07fc2e1921d086e136c305854d159a349c55644db8bf6182c2a69821159d121620483f3154d07f60fe81ff090a03b42fd8a6d22d22f02242c75d0ffe24542a281fd09b61214c4b853d251a0fcc24d8531173d14f648788e5248650149358bac890b24540fe85450eba1ffc242928d0812126c5ad85318a9e07a226dc5450eba1ffc9b092331e42121494683f309362de45cf854f0f9512163ae890f11ca490ca028801170507a63448814831703b40c593150ac1062e0c580ed0bf645a42b0880b0f8207f4ac688092201062e076818b03d24c540ff84db090a07f4076923114b5136e07693510f19121624281ff0162060c07681fd0b622984ba08a650876202445587312f7112160ff8d5683d3062c05881e91eea060c2d881ff15f62a844b08963190a2bbc21c83a715651056bd684152fad11de21b97ac83d344dc24981ff06ce2acc2049068831703b40c5931503d2062cc4690d083d307a40c5913725f20d541a38a8e83d303b43cb85fb042a124c0ff818b0b864c545718aa1043e064c0e6983d128614f456a83671566567c34582371cce40842d5896d29d9062e0fe81ff01da1e3463c8a7081db07cc0c580ed19ad063e9668fa281db07fc076818b031e07a424987cd0a622c3a223c5b10e6e3be20c7c215031607a42e1818f088e32544fb8d6b13e6235a223c1e9031e062c07687cd0926204cc07947b088e1534c108cd0888f170c10a8545021e370c52488d6831f062c0c781e9031603b422487cd0926204cc07854d03fe10d66938ab083d3062c21a418f83fe2b4a0c5c0ed0162060c4898495258103b60f9847703d2124c0c780ed0316335a1d3c8090cf1062e986853081db062c2d881ff03d211dc0c780ed042a2b8458a895f12b62be454f8193190a20246fc8aed02e6262c3af83f30872))) (q (ReplayFast.packedGroup 6 0x7041d483e118ee322411e857087c3028c6a985491aba0bc41f081830b5e106ca148d63183234ea20dc0a31aa60bc43518d4887c3028c6a982f10a92001c1f08d41156e358c3d943e18146354c17885c303265bb46ae83e10836524c39d441b8da215342fc81932ca61b646a143e18cf235221d4cb6916ea15cc5b241c18146354c0e096090a9231dc64484dd06df16d43ae878518fe2d720e0cb75166a2d942b8923308b62d9a0c7c18f038109462418193259a594c2d2418f84a20dbcad9818e83935854082810f08d6527496682f1033e0d642dd94db0fce1d148c483e12dca1d9418f94c50969063e051818f167e32d464e8ccb0b8603b449588df260214b20c7c0a3031e28d45198c851779063e241818f01462e9c5c680ed1256237c98081c886df0944bd980a3246632746658ccd0e72164449388e52e5e31a2128c2510f1a0d642e6836f0fa20ea464c8ca31b4a12121d4c3a91962329c3c2875d01da2484495924311be4c040c185f9275e32bcb0d8cab07a316d43448b5c87531d84a498cbf0bee1e1439c84cf11361eb40c185b5124217e465b92432c3632ec3e7436f85be1f446608cdd196626fc4e08ca5038a1e241b680ed0bee0fbc3af87391242249c97883e7256622941b788930b12163c2c3841b07520f44350864504b219a430f47d185be23ac23881052c1a10522e6c5cd0fa220542fb87850fa6060c2d8929f285224845c4943d171520565d88ba329262e4a3e9c471293a17e43f3873129d61e142c8892124861f3c36987ff102a48b43e98b8a902b4ebc5cf47ff88e251e408294ca8fa7524c44d85b5275e2ea4b0d8bac8fa311c4a4e8bd3174a2ecc5ca85f7038a1e241b6944b099e0fbc07692f1030624842c785b50bf21f9c95988a507a22f0c9f19699083608d4b0d86ed1c111e36128878d0ac11f2e0518db28f1f028c50c8a0b2926280a396c0a31be21cb46dc478d81461cce3c387331b651e1e0518dd28e67028ca498dea8e5b524c6eb45918bee487a128c2512f66623436b452d8a5a3322128c28f04a233e423294bb0856164459d8b4b0ec22ce459d94c1099e060a2c8d4970e5909460518b99177a2e345df8b3f0bee1e1423e935f293a035c0828bb90b222eec39f8251243d16462fb85f90da21f9c2a68731243e4f1c4904251a45e27520e4d6fb177507060e085910392094439982f11936328c6458ca508aa1212399c0a31b5236e46dd8d6708aa0eacb7d963a84a309441788cd90e66325465f875d0f1611543e8893322a64c040c186d10a9a349c63947338bee58140b085c327ae065c2b88447086e060c0b796e531aa5662178c19708da174484b895884a3028c1288cb51922332c2b98ccc84a3028c12882f11be236243c58455265624cc8a993012df6384a178c2510ae210dc0c74251814637cc0518e1701da24ac46f93012df638520e4c591014609445c68b3916ee2e2c5ca8b93249a11542f081c905e21e341d542518b2214fc128924d033e11b42f081cb039207ac399878717622e143c58455265624cc49a915311ca4c040c180070da21f9c537873130ee5cbc36e8349033642223c6c7310fce060a3c3c5f70e72487c490892b124e490c46f88e51fc24c040c185bb25a21f9ca6d969905461b745bd972f12e2066c5c183cb2c36419425a473397a62ecc39c80ed124e2394b978b608b23028c2c892330e66328c6458ca5193a17dc2319605094605840cd835f15221b747f084470d1624dc0c189050da21534a184733a466065c39984632c0a128c0cd8cd90f0e325420186dd0d1642ecc1690b68f0f170c66c85f70ef31ce4201921f217a249c9f196d911ca5e747f68fe70b191cce91986d7814633122c8c59124662ce22c8d23304a32d245a58d1d166d070612881c10b221b5c3999311090a32c465194930ae232fa399ccdd1966325c6528cc10bee138c0e2873930391b5e36b81930b865bb43998da30e771d7439d8dcd1aee509422a893322a61de498081828ef3001c368854d15da0d249f58abc8e7717dc39c83ab243e10dc49092431fc21b744f697d68e671ccc6b1873b1b5a35ac9168937120a1de40c185b1050633f23bcc6dd000e1b44570854d268a33f239dc5f70f0a0eac9e687310e6e24cc0c18849257248e4368941f2bee1ebc2a681610d721cec0e2841903ae09f405c91a905b51cee6b28d2719e51cce3ae81932926133c1f781830bf253bc00386d12ca6153436c8af91b020d2422d8d2703360b8c83b46d9a926064c2fb87390756487c21b845b12425eb4a4e89ef27ee0f2c6bf46d79bc61a8e6e2875f099e0fbc0c194ef000e19e458a8e011b3e0d24226868585c642c233cc5f70e7237f40e2981d089a365a2c8c2510b21173659d8b4b1672524c59e459193722e42257c4af172e2de45c48ba30ae711542b8c739075512be5c8949329d22ec45bd845b07550bc65c58c191725070605182f1038232a465a8ccd292632720e0c5c30916028cbd6936b0bc207042f581c90c161cb4c3b84af0ae21b74872845508b637222b8cd711af61b646b344af8916362c6dd8dd919de37ca178c0a3174e2e345cc9493177d094617882512c12336466b84851926116c656448587561ce464f42e3894241a2128c2f104a21212143c2e30305094623381cd12f649fca4b86bb13460a543d8819d1806) (q (ReplayFast.packedGroup 6 0x128c215919307b912d625a818302d246b42d8915312225da46f1461d88c6128c0cd96d5080662722e9c1f100b1120e0e48bd303e229c400384828393028c0e48db28b9b028c0f88afc8393028c2b08813039217dca7781830a6705a422341c9843229320c7c0a31499016602c81c90a66063a2b9c5b90d16563a299c8112bf20dbe0d28572850f57e4143418f83920164051836f193a36ec2fd818f0a8a45a46da8db10b721d7426686890a9e4e34a02418f8146063a1b7c1c900b2028c6a9836f0dae028c9d284050a661514c4b842d2176172636e86db1b0d14ce05184e183f62bf21b7c36f0dad0fb605181fb152d0dbe2fd8163034a028c1f684051d063ecc1b7817f0d5a15148b486d10a6617242708dd28a6715142fd8797039a17bcb4d8fcb0c6a3cdc7d2436f82c60fb4051836f229e07343cb85fb034a3a0c7d985ef02fe16ec05181fb15961b7485d842d0a66182a1f6c5fb014637641f68e851d0207ec581854522d238447028689099a28f22e4cdc91bda37a436d8d6086df0dbc270881e86df028c0fd8af0839301640e4836e8b4b24d493b89248b1307142fb8849257248e40eb84190f5e02e440e45878d8e550a2b9c18302fe12160b28fc6839307242428ca3194a17dc2b980070c3912160e4848519ba161c0c1800703f62a7a242c1a50a7a0724003939503f62a820e4c4850392370a29ac4550f6514be0fd8ade839317dc24281a50a5e48cc0fd81c90306059422393411b5d0726236949d259a48cc00387e7156e2b8c56c87310756072422a8ac48a5f121429785f703f614d42b9c18302ca111a29ac00715bd14be6d397d907f24bbc0c180071ce112160d284851aba14bc29a846d259a45a47c8858908da4b34b0d9169033e486c0f592330392042489896b50eca230229ac52f034a14d40fd853d0bf2001cb0d8aed29262be423381cd12f649fca4b89a300c60a3c601453583f612d2297c1fb0a6a15cc29785898306161e3ae90668ae7388c58a8405000e3a3c0c14535834a12d429a853d830605fc3a983888a6b17e42dd80070da22bb4583854d29260fb457c878108ce0734a4b8935134646741478ad2896b379c58a9469099e12d2297c46d293a4b3491981a5000e07243f38af915a61cc42dc84050f161b74a5a452d95da524c57c448583f6121225ac007030512169ca81a508ee120e521818288ef001c588441b8a9e0ea62db87610751105e0518e030146105c2a28afc882f028c368854d1c0e0f862db878501461b6c2668a471ba50ea636d84cd21b90dbe02c80a3034a5bec0c1817f2c761d4c0b28fc4831f07ec56d405980b2063a183c3432f85062e238874480b30dbc02c818b0146581c662418b8f4a020c8a780ff03061e94041914f2c0e062c26d9607014636cc0e0c75d0bea028c0b493010e7a133c46c8ee31b92490c34489710751062e0518a371472321429e40ff832617ecb29960701464e940e08307031603fc1d494931b6a2b9c6d843a99baa2b9c6e843078326594c05187330a4a043c241986d0b4907060c996530b86182c2a68067014636cc05181c101ff120cb0a949d020a03fc0878a2f0e6907063ae96ed0f1e1d1421b8307038a1e2c9b98933126a4ae447281c1082d0c1e0518dea80cf1d7436d8307099a174a02cd6070b8617ec3d28083014601646488c9d199a019c65a84550c1615346938c6880cf581c0518ccd0eba019c6648179080631a2033c0a32c0e33343ae89af136232442e185fb0c1615340338cc715ce15646618a970b6a1a243d9943108b6240c65488e5032e1cbcb21877722764f9a033cc91199a1b742e18525085a3a641838cc32e76019c54b43078eba18043449405099a4f6a033c52501ba042c2168fa080b3019c1d483070306581c051875d00b2359c0bc840319c901663ae96070bf61e94051805908361154a08893322a64c046da854515ce0f8220dc5f5014636a40c581690e7a10563448ee280b3028c02c94111266454c9808db287c32b6c3d98db080b31d740518da92602133c91a8dc9280a0162183c0670752581c05183e11b0a17ec2e1860b0a9a581c3d280a3082a01640c584551a4e34645738e02831737b45738de880b3170c305854d01465dcc1e080a31bd607143c58455282224cc49b92b9110224140c58afd1a4e1b741a480dd121250c438e830700b21a1c36088fd26dd10560c996530b86182c2a684dd082a106c2a296bf02de11dc22a8d270f662aaa23bc5450326286c50c8af1079611dc3d9441b821e37b451784552fea1ecc57f44158d1216d4a0284cd2646428c27843e18326170c24596ed0f1e5f5a1d4d6072749019e2e185fb0c164c24b038797243a0734c1e9233065e0ea4033818301ae10dc2a680a30eba0f8436e94331d3624cc49b85ef0a6a454c46a851b260214bc6da43e18146359c2678d7080cf48742e185fb0c1660f491981cd0f2e474c0c98066875348ccc1e81cd0f2e17ec8e9921d0b86182c0c996070a7a019e2b1965300ce3a9a1b7c5fb0a7e204494c860f1d3e166c2ce85bb0b82060c0bf8fc702d22e3c5a7868f301644020e0c5b5251a1a241cb8776831f063c0e08d5d0752152426e83e118ee0dbc64443e18146354c2a484dd311a0bc4238949d070e548c34b841513b242921d4cb7516ca15242da85c919bd07060c78d371aba) (ReplayFast.packedGroup 6 0x3cb21f6c2a501a210146cd8f5687c3530400382a522d60f8436680d12a8a540c25089d707365a6415043e1a982119c3d084a2870f17e42b0838707da1cb40fd81c122d2105a1c3c5610bf2028c1c381ef18fa45a4665854d0ab2330c1f08cc687db158415280a3038215149b083d183161b342e4842d22050e1e2e683ec85e31a1485f4247913a08ac02481b483af541c88b822a83930a940eb40ff8ed6091a076c0ed00b203fc0e4960717222044b0385fb2bf2060c0bf816905e24aa4a43873d1a5d07260e4838707a212640c180b1088e145c2e98dc28933001c223c1f115bd0f461e881830162111c28b81690eba1cf4b9e8ee2888f060c0b480b1088e120e0f88b0e87a317e400386d10a9a07c458787852ec224841e8961b27322c2a1e8c7850b122c121c3cb9107a2060c0bf8753070d0f46152800701a21b3415e848314d90e66a5f839a8393072440896070bf60e6459c875d190e4a6427a9365171616747378b77290633542ae439983922044b0385fb2bf2060c0bf80b102d20bc494c84f526ca15642ce839929061a643ae8e7e873310b47e786dd0db62e0a178c2a52742034479741c983920e641e881830ea6327c15286cd29a658241789105287e1d8439b8dad08a239bc44c90e287a30e641e881830ea6335c152960905e214cc08880bb0e7a03447b443d1854a1b340c1873f0d7e1d4c8824399854a17e400394ef22d60344366839907a22a44a69848287a317e4a7782a522d6001c06886cd07321b4466b87850d7e5d84490924309061d741e891bf1532155454e448381763d921ccc2a503265824b2995452a0612844fc41c98392060c0bf875317220e1e15286cd02d22f447e682bd8d7e2f220e4c00703920d3c53641c9800e0a9436693a101a22d0c152916b0392540c7a6846d2466067c98c81ea839353040e488150fa612ba0e4c0070b7617e423387a112f63d6c7a640ff839203fa143d0030726429a0e0c2a5014603440b786cd1eca062e35f8e0a81ff028c662805901da14fc07f85c30316060c2fd860b014607044b38559125a17242168db302d23f0c75297f48383060c15280d102de17ec5b680a31b665e9c39e81c11ed20d94a2f897c82df028c0b741c1b11a136c0e0418b81fe028cb1d87531026442a0b7c0bb15f903fe2e182a50146158c2fc86d10a9a45acb7d828712ce5c0cb9d818b032603fc92496530b9210b406985d502de1c9c73482bba00a3d9c156905e850f028c66282a501a2170cb7d916b0bf203fc1b281d7aa8a5184bb5919481ff623407f418b998e019c6614179a34a1b2a076c05901da15845e58dc52c0e062c0c181791c5d062e00384830bf2001cb0385c303860a940c581f1162a1ce42fb86bf2e9224ac42681d702c20a1c446941f0c6a51748ff8fea8317001c6cd4179a60248d4493978e81db371402c81790ac203b40c18bcb2c0e1d4c0c58cdd1c020bc48998de68317581c39e82a50d7e1b3488240ed82f215842fc82bd2c0e425c0768cdd14aa064c2e896531bce062c35140ed854a581c2fc80070b760e1c6608aa10e7203b405d86bf069e1264494816110fe2234a0f82bb0c4e18d4a2e827d0d920344a814387ac0e17e484b800703261744b29839908e252743a28387041a5bd41cd43998bee581c3518dcf15de35e435f881b069e02ec13f8ed0857b158400385bb0bf205e41528bb314e24a6405d8bd30e7203b424c892902c221fc35f834f283e47dc15e96990e560e648ff90a682f315845e5960919b1016602c81ef02f111de1a1907c850f16fc8cf926482f301640bc87a5010607244089607050e57bc3ec42879022581c14344358ac646420e4c1f10146086457e417980b2072423b84b500b210d40c185f502f235742a48d3f0b5e1644a148ef9124205849219605256e34e20bcc1830b8614b4b0293d702c200f40c0815b0ae218746e1875d02f24c0420188d92486599c689461d8bea111a2b8c1970b865ecc23197a08a5b07c42968dc3030614ce0b485f50eba133c39e8aed1dc6145c6ee452d83e2060c2fa852d0a6615c428b85d38f0a1d742d8873719ee4c1a2b8d44d2bba0eaa299c1830a5a1cdc1d597b308ba5e0a296c5f50a6510d602c80070da215342b88d5d0a5a07c457085d32b662be456984570869174e2e1861d27ad14b6368854d000e070c0f88ae115da14b40c6845d07de5ecc569919d1a4e24d449c819b24ee215cbdb81df05d641a22b8c00700b21e142b8854903e22adc2c4c75d07a115c63c285f70da2153400385d32c0a05840f886792b6615c456c8ac52822115c6938933033616222b8c75d0ae21ce4a1c845f159119e62e19605032e1b442a680072f66387c0cd8779158a187e22f8d268ba7001c0f885d32f66577430f45d38ba6117430fc57115bd174e56b8c07158d12d60e484b517262d942fb87850eba174c0c18753253e16c439b8921260e0eac921845f1fc22ddc1ac87032105174e00387d8896b072425a8d5d0bee1e1439c87ad1256237c9808183000e62da25ac1f1096a060c3a9817f02d22f447e244b58bf216ec0038a6f0ae210dc22b845f08ba299c5308a6506b20a3c2158385297e3674a6282d488ef11dc6e2448383e22b8a23bc0590392120c2e98477030605a43a985c3096a58149eb803d0302056c30f8e2f268237f230fc4630736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e24cac899151d20766c8881d02363e324c5c66f0a76458a4c0cacb014629e2170c2e1319d25f601f967492e3097c12d90b6918b1f9c4628fe290fb015443e48fb91f63cac08d8eb692c740d4788896184c242e24afcf3d1eae098475b495d8d6a10b490a956123e9256e116822b0c4a51222b2c5651719256618584a48de719ec4ee86f30499255633a8a308de7004c90986f2920f3bb478882b11d6d23ae3c0966b120e23aa4a9d41d1d0523aeb3588ea929f1bfc4f0494d84aa42e24a1d05121720abc7f6493d85ee4172496c92d31a24092496c92d04ae61147f6492d9d96095477f492980ca300a490d005055e417a30ecb7f0c3a298248fc0651659245687d8909a0b60ac47b148f991f243b42758f0a85eb0bd448448f989ca139c78742fb91f243ea17ac2fb1efe0bd47c442fb86020bec80c49139d963c441578eec92133e6481782f720a9236646c90f6879b0f3447ed0011d9609e47f643cd879a09b41378f0e879b0f3485b48fb822a049475f42fd849609243118009045d096612c82fc91f34004157905a84b354c412c82651d9523de7bb82af1f1123ae35987ee91cf43dc7ff82b91ec1236682c82af1ffd23465fe88d11835235662b87f718a9234611b8c30918b095c77948c38cde48522e9c5d317a922e63fe8c1c916f53bc3aa48ab854a0a72452c65710d9226e162952683db4e140f6489380260a7a170c8931f120b847bf489385ca3aaa448c4e92931223601f95d691033bac1f1487f81323c3a0aec15d071d21f6014807c909b001471f41e3815e0c8c0f1484ba07240c42b68fa8907f3a7447b8e90905f21d4001481f903e3c3c13990b6903f09dc13a8efe903b04bc6ba42e79f6e0b9c1728fa0902b0ad487d426b84d63b2c13b900084d709ac1348f0e8fcf300413482531dbd1f5e26e855c8fa704cc87b47d185da55da3e7c4dd09891f2e10290ee8f5f1a94161830f2cf607443cb879d27361b223d6c147063614ec4ae987706ce11d43eb47a18056559c432882700aa1e3e09895788f030c3c35887808f1b193c01c825700aa139cb529576823f014c08f80e28f030b04a1047798cea0c24acc472d80b61cb23bbc05f0e7d1d960a28745859e034239fc03b028656d239dc65d059a56fa39ac2590e6723e442e8204897300cc8c584b88e5f027414280571fbd1cb609e80948e4f19bc99f464389ca190cab4471d8cb64ef236cca75163201cc5fb46cb813a044c05f46c18a764f4a356c45121d11a8e9f68c488d431a84b0b8c3f088a30aa350cc351892114461646998bc2177c244929c8ac3158434c843b089230fa34ccc0f087e3072343c68718220d5453c468786920d1c54046858b82336a33cc5cd0db61b7460b40df81be2d0403a8b328c3b2b3403b8aa281bf01c45fd40dd81ba567406c80df15fd037654b8cc701ba32422eacd4d17f9174e53a81f51631036e06d8a8501be29e206dc0d901b6305a2e6cc1d0dbe31722d7d509201116461568f6a8b1311ac2524561982230d422a8c488a7b1cdc0c14533988207e4541452f8e6e5942225d8511a2d10f62258e0d087a37f2296c52d17c229cc1008b168a5b247c54081f714b1112e22584571bd5148e58e86dd166112d662a86bf180912be5438be903ea2cba24ccb2917c607d45414485a3ae46ea223cbc903de335a217c0bb161d10a60f88b48882f1d743c289a0880b275cb5943e1b12e067c7344399814617dc70543878432332a1b7c219167d05e60bb9341030503b62eb85bb0bf25faa02cc05901da53bc1b740bd83aa3daa02cc1c100b220443e54059838203b402c80bd07c1058e0bd97b1085d02f60d282a50bf602f40bf86ad02f2058c936842882c706940bf8163028a1b420b1c163080a3d5a0b1c1a502fe0a948b5840507a102f62fd8163017a3eb41cc8183070e0a947e082b5056e0aac7d397a71f56011472780a9228658da1ccc2a522d6507c7d387bb056a3f0205ec11102c60e640c18417070e02f220bc14116e102f615297a7082e3f9405e9221250622748c98fbd1f7e3b0c7d484e92f560154132955e87330a948b58399314e1b421f0c0ed03820f8402c4429854a3abcaa2978b0f2e1aca1f6cf571fda0ab482843e182c606941f0817f03060fb47d684291f820e1e3dd838688530a9415a82b705563e9cbd391831f550fb64088369854a0da21f0c163034a0a948b580d107320f840bcc5bb0ac617ec3dd976b0fce05640bc43e1854a45ac068840507bf3d5c1e8cfed057242e21ccd41f0f76105a0e0c0ed00b207041cc83d106de001c15283df01a23daa1efc0bb15bd0f461cc81c101da069405194ef02fe12146db4399838203b40d2816310fa3f1a0e0c05901da06941cc81c1000e05fc0c1875302ca3f140f7984d0a8a0f44238955687a310b47e18737215507060e0852e8733028c6d981c1834a058c0e0817f03061d4c1c3c73d1f8907061c381a5054a17e42dd916b03820e640d28163054a45ac366800701a2105c35695452a060f442dd85f90ac64f8cb4c82a1053e0f7c0ed842708520f5c2f785232c3607bc8b643d1800e0a948b585f908da067c919949d24361f9c36680d12d320a84a8141c1814607040f78cc483830e1c15280a30ac20704c4b854507a10e1e0d2853d034a0e1c00383e107da07bc0fd9395153d105e7d38fc10572) (ReplayFast.packedGroup 6 0x468265dccbb1829359e3fe8a889acb1ff45ff4d638ffa2d826acc7fd14e1355e3fe8b309a8b0d0c1a98a788efb30745f58c332c1e4acc487877c8b4b1fe42d24aa5954a2acc9ca8ab09a8329c45378d3d8fee01623bed4850d161df2257c4af03ea2fac5ee8cf917b122ee0f788bb15422a3c67c8a929a5b29c45378a650ff234b269dc1f1156534e66868d3583e251fa2eac5d517fd19f61258249239e19f4a87806922cd34be0e08a74924b189c1c548a394ca29c4530845b11462492696ca610b4a296a3d4cac708be2a4a336c75d0f0a1fdc39b87a90cd93496bc2845b1147228c9e645a5831a169495b4d2388be11746064cf9af0a116c93b893527051d8691e8761126a239493b92f7279e304a2c1c01f19f115fe2df857f0b0533e6009800b003633e268ec34306a62b1a57acaf5166134663fe8b4a9a1b200c3fe8cdc938f1ff45d2457fa3525b64b3a857f001a538c96b45838b7e46a4c50858325ae05d44e38f369a03065c3b48ff31ab133f615f987299df073c0bb85bf25e6404c1df83bb0bbe12c41128cef2c4233e635d967899e761ec7794cef875e466c2c14ced9b32583c696468f8d1e343266dc2dd05b2089c9064cd387ee08dcc63902c99a332c4a408c7286831d7c35e41e987ee0d0411b81e8999f1cdc1d54ccb82e606d401f803d077d25f6b6c897d0369328e6518cdc99931a2c1fb90d499870b8c85f4cbb8d16340265cc7b722fd328e6519493196132de15280d0860f0c1c8ce4c97992e06d2657c213248932ae69282dc935b27ec0da8c97002a26b4adf8627071e506a654c47114d532965768c1915dd326e6e692471b9d234e34b896d29da234a64cc4a12059325e0dc85c5012a003401f89ac9917349c5774c858dee4242637d59f1bde5b02635c2130c56083431e874f0771100620080711d81318e9d08f6a955b116c2268bb285cf120455642e185ce0b82630c37d1a79317620683f91a0d316e87f90be9893379c1fa8d32986f1e24995893310924ae491c81c488330d2420c4aad94822ab4c3446d982221b62397c1170e5d309eb5e947c94930fe452448eb858223aa4c5c32713151b2e01486ca87c348cc1f045318ffa14c2494c31f1251247e189891e9397272cae24b4784ca2d1a460c5f91181301e0519736969b041408793d08b0b299452e828388b60a0a20cc353169907163c281c5304e487cbc4841906d61cc435c827d0b090c1e97a83069807567c124819d25d12ad60c98ab498032fac0518ccc95af10fc56b4bfb881a4bf25fbc68b288109ee346807704f52f8619e834b19c92f4639b9072978b508c9404bc199da4f3c6c74bbb8ebe0fe4a22417982c205e25d6d00b2b8a406a475c0a911d5133e3af84ce9753200c5374b9f83f62e325cdccc50432200c7054b979012358234cc4890d3239543064b9583e22c52588c1f116212e4e0fa8b30968707c45a14b7996f22ca254dc1ef1535289e2ad980e831f063c51347db81461f6a36cc1a500e21b625c7c7850f1630f22b2c56b014605942b24b8b8ffa4e925c4c0a315f92dde4048b7696ff07ec5ad4b79ac0e31525bbc8030ffa385a5b9cc5b0146383a513cccb01462fa2511ca2714452d9655087f9153d2d6e40187fd17a50eae3fb83aa910358a4abe888096b30c5c1b24b558a021b42548c737152112f625e9340968b03b40c14b419aa62ce60518c04965b37ac583c0a3186d2c165168b038146266a4cbca290146265a36bc6d717c52bc657880a314fd2a5e54b80a314e50e26614838916612bfe46e8bb095ef232c64a44bd82c2623a076c5c30bf205dc25e80ec95eb2a24579c1f517d52ba60f88aee95bf17cc0c14add9b660fbe1f78dd288271a3493c841295b707c45a54a2f8dbe3582297c52f145d2b6656c8eb51d792b66097812102563aca56bc45708aa3242567c625295d17262e48f6e94ab1e2c9ef4a239446561c6ec4a23944629521c4c17f07112b366138389165d2ab6ab094a493d316d44f4491b8bfe246a54ec1fb174d2a662708bb6952340449694a6ba93a3a2a52bcfe10da61ffa465c78b11952956aae8ca8949b028c6174a498ebe4d4a523c0a304022ca2521c5c327ad28e60518a388a67028c249853317c528f60518a829477028c62a4a3983ee2f8a51bc9030e4128d62988c1694672cbc1008a868cff19fc6c648ef91de2d52517c5f3253d28ae051808330c22f5a20bc5b1082d288627595bd17cd147632e851c943b209c3c742c385860c2444992029437470411f49ef801a010c7fb48f991f227ba50ad13b01a1282e8028f7705fe3f72501cf89055a3dda4f6c9ed1d6d27e60518aaa93ef32c43fc8cb293df43d478684e921d527b677682ad1d95278682d82ad2001275e35589d72cf50a76231846b0539277605492b493b3397c73c82b31c7d275e3cb81d093ab07bc5af49d39e1e273e13090b69383213473c49bf9e5a3d7c2b68f68937339cc5b98e3e936f40047b182ad20b523167fd9055055a3d723f3c8c50fce4072362c6c51c59243615c8f6a85cf568417346f38de659ac3f8890c8de70c8437948f18cf60c8490a42e785ce38aa40fc81f20fa41a413c8ef284d709ac7f18ef304e241f2470c8f108c623824d8c50b007e598a4d7c6750d25224e311862511260932269c03f00be22342698094934709e485c49a184de)) (q (ReplayFast.packedGroup 6 0x25be4018c1a9277200c543472d985e0bd61fb9763205905d62fb8c3681b75eccb0480db0ac616fc17a8463125e4b7470f93d71a0212940ba819b0fea1b442be854d0ae21cb4468c1c10f532f645f48a730f522faa396c1c10c3f234430f872d18152346614872d8d16100c7ca45718216155439642f5acd2036cb0482f51a1a15c45ea885981da07022b8d6092cd20bd468680db0b7e158cbd986d10afa5b042a685710f0632c46468cb30f531a2c36e8bc68f070fdcc4e47518d1640a22bfc5f90b7e03b44c2844392fa110a17ad66901b60bd40cd84ab0fea03b467f8d2e8afb17e436885bf0af90bd6bd980db2cd215fc2df856305ea1b44a7785f92d8215343fa84a105c217360f885cc8afb25b434b96d509fe25bc4b987510af91736563861f15dd0b8617081f10b990bd6bd980db2cd215fc2df85630da253bcb60854d09420bd43c18c0d0c3e30ca3c1c3f705c23074691868b204e3fbc86082572daa3c022bfc5bf0ac6128c25587f50da217e42bf4761846e40722bfc54d086e58242bf81f10ec2322c563476187ee173411b83431ced17361fb8ad515a64adc49a88e52e3a1ce41bd8ac48aff10dc2bf8c0d1a4e30ca2bfcd452d820fdc73b88d11b3e1e143b0961b085a042c39485cc8ae32a4ca9b8a8e85eb33f4677857e81b7036c5228a430ae258141c1983081b7036c0c196092f660bd40cd96691a1a1e0c66c4685992a0a0c658445997b22f741418bea85eb036cbd984ab0fea128c23484372c1231b40c18cd905ea1df464a40dbac12036c0c197b308b2066cb3481031a6a066c42c87a903e21a1242ccb9515d21d7c1fb944503aa3d5a081c5b111aa040c691877d18620a0c60d477d8b621df222cc1832c12128c255843708d21fd42e1845917f21f560f88aae88b3116458887a983e216c42c1877d15d9160e2d883f71a9a160a22cc5b11a8a040c22c83f718621df6345892288b3365c73b41038206317a170c3f7046e116481341038efa0fdc61940db83065824bd981030336036c17088591a1a3364b04878399260bd665685b10505036ebd9960902060b2c675824905c22164b6882c10306036c69a885903365824bd982f5094240ea2c1c28315a50bd62c1878305ea07c4342932b126624d491c9277254236b2342c45d0f510bd60f882f515a9036e2d888592f6633ac12496d105960b040cd88d5127612845d580db0d0a1f5434b8a831d92046c7924bab9f2e3e1412a8f7a927733ac12496d12976160c3c18c571a464cac49a893b11ca49dc06d8d9d2c3603647649313181924ee7c98f8104aa3de242cc4690f3a160a170d12b291e06d2081c4a308d210dc0c19609020633645f18ccf19ad040e0c182e12f6633ac12496092da2128c21b81030faa06d40b0912b248e486434b86f51cb91f567129219291d040e3ae97b319d60924b0496d109561fd42518469086e10b45d581612256491c14a81030b9a070c5fb818d03be214c42c9277127633b436d87d497ef07c45764bab894611a4bd9842d0eba33ac12496092da212ac3fa8437036a4fbca478185052a173466781c30206077c42c893b21561f522e6c0db17f235147c58f871efa3e3c1fb82f918190b86bd98ceb04925824b6884ab0fea128c234818305c2058489585cd24321a5c71286f51cb22aca2e6c5cd172a34ec2d88737235a454c488933715d10b86bd98ceb04925824b6884a308d206d4712948f052a48642e681f105c22b522e6c42d01b62ffc2e68d9f1f05283e2cc974c92471d7439b96a92705246e3fe96dc90e71a2cc2441e9a2ba245c43981e89233583c06c98c891c75f8c9398c6c908b05940038843901e5f8a0d8c55f0312387466b80770a8a06c471392ad108517fe003947b0b82156c8b487f50bba582ca3481ab0bfe37820d5c55b1aaa06ac9ec45ff8d160624b0581650b62157ca20877f1c62243c48889190bfe238c8a988450996283c9a381b0913f2f245ce875f1006592a13dcb2906be09ec44f8c311152317a44fc35f165209ec46a800703061cdc62b9443185d09ee939880f28f6129c34b8473123630c46418be9189e23443af92f7068609ec439889e9237200c65d468f97561a3c4918d830ebe06242e78e011bea1ff448d8bf70a8a37fa491cbb312462ec25d5c5b128f645a43fa85e1175605946c1946d17ee3804a4482831b01360e6e798bd1b992fde0b2946d11b922a63fe8bf6912f29fc6b38a5917ee29f20b4c169112e3b0c1388fbe8fb31f644544af39aae359c3fe8af29a7b1fe45384cf9962a2bb45378af928fe2fda451cd3d15f5163e0f78cc089c7138c9888d828b0b29c453088a30b1e1612572ca6715ca2bec67c8ac89b5b2b4cb078aec9b571a2c2e74b3d83e22cf26d3caf903e232fa6d2c7f91661367e60e82371865367653c8a7d2c1e29ca6ccc8031879365e6a688d09b232c8c61e8c3f181e33e46154d7b86a629f252bc45708a22f72459cb2314fe30f461f8c2b1af616e41a9868b290222cc4878c392486295a6c7c4ff0d2d36266b58455181935fe61e8d4d187d35f61a98a729af72c8c53f81f517bd35e61a98a889aef30fc6158c1f0d162e3c39c858d121e490c7f092b7237e1b4c5ef87ff187135d661487390d16420cb50907c9adb2a1c5398a7f293629ea6b5cd6b089a116c61f4d6b981e114460e4d6992da) (q (ReplayFast.packedGroup 6 0x138c56d441994ce29c453781751a810bc618382f1083207ec575441985e20c1c1e9841903f651fa20cc2f1089e0c1c1e980db03f60fd467c8ae52c162f1434581830e6242dc3688d8f2bed0bc606d8b9d089e0c1c1e980db16b6141c20c857107ee0bc42c28b7b142611448584585955a08dc66185ca85e32e1c1fb8aad05e1141e53783f70b09113e18383d301b65ecc22785a50a0e1fd4252846703de27da283c44f03f62bb45638aef0dba10343ae85068b4b036c1e983072f66113c2d287f5094a119c2e7c1ef03f62d922d2c0db07a60c1cbd9844f03f6036c1e983072f66113c1fa88bb08ce300c2d2953b0b721a2c56994810b9e18743c2890f0306490c36891bf0aaa2b422d2c3f50b4a2b52227c72d089e2e72396c7f5094a119c33ec67d15b61fe44de467d9a7a29ba30fcb8517a612be1fb84ae889f113c233897b1806035c30f82e11701187604c861d0d2e3c0a30fcb8707ee169611b9024889f113c2b8c3f715b612bc0f88b36895f08dc8ce845b0506624c49a444f87ee34b2183cc2f01b60f4c2278b2907ea0c1c1ac84a311aa11c445984af03ea22a45f544af912e2a22183cd45095e23546b58d9107ea169411b8571060d16964548c1c8ae30fd411b85cb09422eb2227c3d301b65ecc2278571186630c460687f90dba521420685078b721a2c2838fe08ae3113c2578467094a1fd42b88c5f183616e41414571982a349462b44af87ea12bc5398a871512169453c444f94b22cbc5908b31163a369417080d701b225ec58b43d381b649cc40797c529660f4c22785710aff07ec0f78a928ae3060c0b284a507ea07bc0fd8995046e409433e8fb2889f49cc2278b3b03e22992227d273101e113c5d481f110062d22227c3f7217d0f4e9398498860f40b433e95971f710bd69398a5916462c8458b891916390b8622d86dd060d036e17a819b05c2036c251843708da11bcb0284ab0fea160c5fc83d303e22ac21e9c751089d0bd617096052b66036c17a846d08de15c40c1857f07a61cb469c875087a715fc17a846f08da10dcb0281611b4e491c1e98cc08aff0bd4237960518aa10dc0b0857da48e315a2b8c2e12b66290c2e181970ac653bc2be84f9094215fa17ad6052f3212943fa861f05ea15c43a8872d8906335a2b8c2f50c3e369c17a861f094a1fd4bcc960502c215c466088db03061b440bb854d11a115c61e981f1114624bc46d818285eb187cbcc857105e9187ec3692cd114d15c662a84a50fea5e64b0281610ae21ea45f5854d11b617322b8d7991486581401e81610e5a115c92381830da215f40bb854d0ae2187a396d79918ad1736368818285eb58140b08c3f181e30f44c785d111b62f7c0c1845f15890b8617a819b0956203c3fa84a3086e0b8406d858317f20704c47816122aa238a2c1cc6718e62f5463a84e38bee30dc0e042f585ea170c06d84e3311e064c93981612dda160c21b8471113231bc2e6868b1a3a1cb46f088030ea305e40e0472d9b9e326c39645cd83260fdc11b8e6b11a61d422c1d88f1c6e00f40c9936b2fae128cbd6921b0bc2005c1ac81092c360252271c2e1195a036c17082f509c610dc3af83f70b9a1e0c686858319463374076878b0d16060c2d8931a8b07592c2c1478381b60b8417a84e30b9a170c4bb880f2f8a11cc2ed81832d821e0c4018cd68f070fdc3af964b205a08dc64a45cd87ee32fc54a880306a6330a271d79909460d642718ca7196232cc3459311183243842be818289c75e641fb84e30f06325466e844d0b991e0e1fb875f2f323434b2581830afa1e0a271cc8f1982138c2e6c6dd110a54ea17ac5c301b61734c4781931c6e49cc0b0803d11aa5bb417a8c2b186226246bd8c33156a32a43458d89248e2264396c18327962af217ac1930b8649ccb7683f70e5a11c444c8d4518de08dc17a472d87ee5f5c4c689a52dd211444be45cd85c2036c5ef8be917ba35f41fb880319862f742e1979909462fac1ac8a571d0e2f622e5c5cb204d0bd664c8e7685c30bd417087d4889f07c455442f597f20b861708359094612ac21b84730fea0bd42278bf710b2060c3be8ae8889f0bd4170835909561fd42518473086e036c227858390b2060a227c3f70b62113c2c181f1162a1a2c48d458383e22be2227c3f70ebe592c3be83d383e22bea17ac2e106b212ac3fa84a308e610dc17a8c311af630cc345877d030615f483e42f585c20d642518473290a12ac3fa843703b2036c0c683f705ea113c2be80ed0afe35b411a83d3114249dc42b89352f964dcc0908d7518bd113e0c185b1089e5b8c62f444f8e6e1df46bc868b20e64d5c83642f586b212ac3fa84a308e610dc06d8c3d1aee35fc5a242e181b60bd417081f110062c3a170c72d05c2113c368854d0b99113e0ec8183089e07c45898ca4889f373c6e693110ef90b860ec872d0922170c22781830ac617e4b6082e0889f0fdc3af893b089e592c0f88583162924ee0ec849109c642c2396c1d912de0cecbcc880f2f8a060c3968bf70d161cdc885935722011cb61fb8cc285eb076406d893b05ea30ac60684530e5a040c6198183158b4f2c693472d8b8625dc40785db2d821cb217ac1d907ee0bd424881031ad6060c2be897d8d16430217ac5c312ee203c2ed96c105e925be25184ab101e124249dcd99127625bc48c88031861) (ReplayFast.packedGroup 6 0xebc05b93ef01ae03ac0c282f528d2077c639868519b9077e30181c303be214c47292770b2a37845e08ced2c1e133469042f58bea1cdc5288cd90386077c42892390f5507a60b480db06be128c21b81e905ea11ac18380db000e060c2d883fd18be2cbc61e8bfd0f46306a1fec0db000e060c39b83fd08022ffc4e185d48803060c06d835f081a353460e83430d16066c83643fd8b622fe45918b3110e62c5a183c0db000e060cb0281610afa315217ac1e901b60d7c251843702d209ee06d800703062fe417a83070852103413d430796621df459742f581b6001c0c18bf90b625f7c76482f518be30c45c78d1e85eb1df462b41e981b60d7c2518007030605a4232846317f2040e2d8810308b105a606d880f2bdd037e06d835f09561fd440780df02cf016461140df901e1fd402c80db000e060c39e835f094610dc3a980df02fe0e24566875d270217cc75440df81b6001c0c1873d0ea65f7c76486970a0e2fe206dc0db0bf6581c1fe816902ce037c3fa84012532165c2cd859d0b761704255879b094a5f1c27a980b0306226422783070e620bd40fd89c703d21ff45e142f58bea0bd4a29840d02ca1a2c99d4307860e1f0a227c0991ace355c36c8ec9081a3c0a200c0db2c0e10041fe80df0afe16140fd8d188803036cb0381d907fa037c57981ef03e20bd21fec0db01be1fd40b3879125465fe40b496070bf65ee401087c731861d0c89d86c50dce0d662fd84f526ca15720b4c0df01b660fc3fa8169034a1e6c650840d0bf64d9434b809909c616946b3416981be036cc1f960702d10bd6b038d5882d31ff45e5416782d2036c06f82f502ce581c3fa879b2bf210340c1817f02ca3eca0b4c0df05ea036cb038d630ae2059c2fd87f528aa100cafc9365030605fc6b4809902d1059e2fd96070fea392c6b38d651aae57e49b2818302fe02640b3840085eb113c1ac80db0bf6581c2b880df0fea5fe4c1f92df2d5e5f34166879b2bf205fc17a87d92a725bc217ac2f5081a5bc41fe45a583de16163fe8aa08aff1ff45f545738bfa4f0a2b8c0db01be1fd42fd87c50f2649d4bdc96070f86113c16682cf10e2392cafc936502fe1a5c67b852a889f578c06f4307859a0c1a221c5bf08850c1e942951a821316e45fd40df81b6037c88a80df01b6042427a88110a9a12ac3cd84a506761a2c21b8abd1131042622780db01be5fe418385fb10224d943cd80990d2e1a2c6648f2500e22e9206fc3070212036c22785fb10224d9404c869722da037c792444fac0e036a183c0db0ae60c1c06d857109ea581c2fd881126ca15343cd8697089e1034b2490d48ae304241838571190e036a2b8c0db151e20442d3843709490c1e18380db2c0e17ec408936514e21e6c58480990d2e5924b7043078212036cbfc92df101a1e6cb2c8a9319a62a3a084c30703e2161418380db0afe56cc084960703ea2c72084c0db2b6615c42d281090b4d1696b038b928b0b036cafa857e860f15c406d857f2b66161418381ef0b4a581c53045a58ae2036c2d2845f0b4f13d4408854d1a4e1e6a183c0db2c0e2044183879a8b4b036c544960703de29c22c2d5f501b515fe2b881d901b6581c2fd881126ca12ac3cd84a50d2e02641ac84912bd60b347ed457386b22044255457181b6203425585fb2d5e0b343cd960726ca0264a168fda8a0f100c86944e380e23c0c0fa916c89af40b4774826d1fb112163fa880f0381114624282a2885330ac1fc8d7e88335a1ca8d43fd94f62f6c0fa8b1e87cb1c3483e409b8736026c76643d38e6e2942181c1f1193d07b60f685a709b245620f6d1510a9617ac0f642f18c3e2e8a0edd3572105066e0c1935717a105d612a8ed48213115c73040db82ea04240cd80db094611b4685410983b605d408487f505e2036c252846d0b9e19f20edc10905e205d406d87f5094a11b40ed83fd0ff22bd20edcda5165d0426178817501b60f4cad98419246611b40cf92cd249a128c25281eb2436179c2f581090b361d6c3b5860b0cfe1534c3b8429060607ec305854d03b62ec41f28b8483b7182c2a685f709ae1a2c20b845103061b6c0ed8b832d4e155403a887e89af1a2c24cc6dd28624c14c0a4303b0ee07ec5c3868b08a21b7c1818bcf24a64382228d037217643f413096d51e250c0e18186df2066494c5e744298852113c2288af907ca2b4a228c45115921034345960b216e076c0c144518dba103485d444f94ce0f94530442995aa29c4206902521620c0c85d441987a6036c20c81fb1685106606d83d3153629b21e9c2f102ea036cad98499246611b40cf92cd249a129490d81eb0bce17ac1e9810887cb115469343d38b36182c2a6875b060e2ca420685b918ae1a2c3bf8917120a50c460a410987ca0cb403291af1fe6042426b86070a850c1e53f8a8914b229e4206857285e305d40e2c46f2f3105d606d82f1033612ac25187f5101e10dc18381c507a607ec5528ab1155205d455943d381b60bc40cd84a308ce342a0e2c43716be29745a88b610bee4f344998849257248e40f88b3308ce2d4ca4981c5169d0c1e5fc82f181b60f4c183844f05e20d6425584a30fea10dc23884290afe10642288ba288530bc41ac84a308e210dc25587f5089e0c1c1e980db085207ec67c85b909c6243ca4044e3a48607bc9e68aa0885310642148451967a)))) (q (q (ReplayFast.packedGroup 6 0x202451642dba0fe126c85c42d989ca3c72164c9410146254206fc0830c6e007c068954501be0a7a11eceaf02f30b6404141278592211a075c1dd0a6d034616d9503010502f612a903281073014c598083024e07040938083180a028c6a997c50146354c4078d5d31661d4c69f910a8107301405183a91aa603ac0bc823d0106351c22c84ab301e15242fb841502c206d40a38c053166034405e44158ebe1cdcc59841488b3028c6a9880f1abe1d7c1d4854901061cdc2fb98b308b21a247718161311e320222cc45d199d08f60518d53047a2d9c6a184590eb61d746a4880f274d116604183a925a6454c48886bd0a9108f61d4854901060d041d480831222454c9698b6e82f30ea42a480830e6e17dcc59960b26824a040b0892b124e23940bc834116cd05e604187890b86623cc3e8d4701060ea439b85b111be15bc2a484dd0abe62cc3af930709be233c3018c7e81d7301422c80eb014615246a981c501061e941d4856b18d605e4236823d1a9e277cbeb98bd16d108f604183a90e6e62ccb05934125020584493960511ca2dd43ae86bc82f30ea404198b318f6582c9a097f7166903ae0ec8459180a07c40f78083180a62cc0758abb14be05e4b0240eb875230140518d53038a020cc59965b1a6e08f40758b7518322da2075c7a501d6581222ccc050146354c22c8463238a0de492c80830f4a2914251983723260edc22d800706c5116eb489519053d116660280a33066354a1e5c4732f310ea60c184770752001c5a043a988b20ea46a980a314ed0ea622c80830f4a62cc93983a9038229da1d4c45924e62b0c3ae80830f0a15243448947128a1b442a685b5316611d453b8a5f0bee0ea455d9441260e2ae4398846d033e24c4afb941f293a07ac19d804b079614c456043a9810649cc56187850d1216d4c59942b12f62ae41fc83a926362b0422d81051a6d11de0c18459010662cc2a48a2b0b6a354c00397c5151a29dc56186890f0a1d745ae8ab731ce11d62a484dd27e911664f1847517ae11d422c89e30bf2020cc5980a31aa625dc64485490f0a1d7434484dd0b6a2d749fa8c7688eb116408885bb0bf2158c0c996530a92137423a89771aa6028c4c18e650d120d541b2867320f911d622c86d10a9a17e40c9965301061e949dd98b31672354c2e8847513f6070223ac549010662cc4c18c09290a32a434484991a6d11662a484592f8a354c05197a5163511665b780830f4a53bc40998b50222034436884dd0aba01cc2a9868913c6020cc59875d093234dc22c893527461b4c3ff869701322f5c2bd8eba88b362cc3ae88e50212337a122c33b048a09ea227c2ab20b64184214c77320a110062fc81a687fb028c628410d8f2217f440587c71dea0434a0491d486bf36c46dd80671b690d0e4e680a312fd0c1e63480a317a90bd667280a317d90bc63da916085230a4484690930df64252148c2910e1a1c0484d4291990a423a13dc9750e121c4489042458e061c5c88f41e9861a0d8a0e7d5452b9a50620d8d5452416506206fc30f061a12ca06dc0df01b62044af740df81b6001c0c1827b05e205942d9835f01be1ec423a847108da22642a28467048a07a414881cf09560bd43fa81d90eba317418388452b1e17fc0d893ea860f0bc406d80df0f6211b41af847508e2119c12281e90522001c0e78c5d04f6060c3478d1285e3036c1af80df0f6211d42388467048a07a4148800708da09ec0e7818305e22d7a17ac42d17a6312469990ab068641c20e7c0db06be037c3d8846708e211d412281e90522001c0c184ab0fea10dc236827b039e059492380db000e060c13d80df0f6211d4233847108da10dc1af84ab0fea09140f48291039e05940c29341081a1a3a0e7c1cf0efa30645a941cf839e2d8213dc0db06be037c3d8847508ce12ac23687f5086e09ea148d88f1c6e064c2e188d72fea377c09a917083d318ac10686390b0d077e1a1847883b703dc86d41ab83865c0206fc0db06be578c06f4169a2d217740d540df83d205a406d835f000e128c0c1843701be11ac231829103b64314183875d15fe4dcc49a88e502122f220edc5b103b63064491924702ca5c220edc1db16c2582c68a41db8e6e077c5c383430d16076c83e429181b60d7c25180df08c611ac0f48007030610dc0b497df2c0a1a5c0758d290d1611dc6ca40eb82c21d449238dfc81bf07a406d800703060d7c251843702d2037c075829101b6001c0c1835f218a0bd4183c9d50b050bd617881ef197e22a465842f197462ec41fb889e852310dc1488c190efa491c0b28b52852306140e781dfac16163a0e7d44b176659f45d240eb81be036c00381830b620d7c251843703d205a423280eb218a066c3428c72833727540f782f081d7060c39b83ab030606140758b4b1b5632ca0c2d6931a122d841fc92ee81d7036c1af81ef174a2e1c1fb900b0686066a06fc0db000e060c2d8835f094610dc06f816903d203ac24881851c5e34a46fd81cf26e64abc66841cf8b6237ecb33893511ca52046f0418581b6001c0c181851a1e1df46fe418581b6001c0c187370b864124635896706be1d4472993ef036a0dac0c892c5283658cc148967f05b103ae06d85c32092001c63589671a065f7c2d8855f06be128c21b8465039e47340129633052a0b4c16c82270d725a74363915b0d52) (q (ReplayFast.packedGroup 6 0x24b20bac29d039e05d40f98eff04e223f20f9c175039e0a7413c826f1d9505d60e7809b02ea128414e83d5036a412c681835d01b6020c11783af084219741ee85c32532092413c82631db63b9477083c303e509261ee902504ca3c147808efb079207ca0e7c29d039e274c81941cf81360d7422c81cf0491116614e8a4288430ebcc1d82fc82eb0f54681829d01360d7406d8175045e195c88080db01360d741ea829d02ea4614681822f0cae57c4b9e43d5853a036c12383cd0a2e1a5a14ec09b06ba036c14e873b07aa2d8cacc83e987d209bc7f343e99faa098c7f643d58e76036c5b192092b3202f685b80bd20010a7604d829d094204ec047814701b6020c2e192992c321a5c1ea90fb06621a5c7ce81dd21c10f56047973c85c7446c81f826321990a76682809a82eb05d44e58fda82f7400440a907c8137036c04184ab0946026c1238d03045e189432e865707aa0a741f4817b07f6108483e901d04c60b8a210c9710842410413a902a88430aac80c43fb81b63cc20bdc0db02f608f21f4c6f501b6020c0a1823d1e960c941f4827504b6410437e904287d341f4131901c853b004414e809b01b6091c681822f0cae0f5437a865d041a128c25580830b864a6440788d7273612441f486050286156411e841f0e520d2c73d8e7503e50fa606d809b048e340c11784ab101e195c9cd865d07d2020a14ec09b01b6091c681822f0cae0f5437a865d0c4a128c041846f053a4e6c11e814307d30d2c14843d58136036c1238d03045e188c1ea959914860bf21eac09b01b6091c681822f0946188c235824f039f170c824409b8946036c041809b01b2551405498130c4a18b43498985063a092c23181b2821f0c74126409b81b61b3425184ab0f76043c232846b039e026c06541cf8946043c235846509561eec06d94752a35043e25587bd0f761edc25180db039e032c68183b9195e610c00884a301b6020ca30928725921a5c4c283d5021d073e25587bb0946036c1c8839b1d9a51d4c2041b381b6073c041417b9e66604a0b1c3910909018e1c88ecd0736056c031817a821b020c06893c12a89018e03195f700220e4400b8ecd0736056c0ca8e5b0049018e0088391002e3b341cd815b032a009404d8f370f3e058c03191d90022168c2f79287016a0342031cecd07220e6c79b96650af259fc0088ecd03260e4404d839b1e6e1e7c31785a90b3a005c0d9810d00c506ce06d918c82c7004400b8421239a06540b1406380220e4400b809b1d9a0e6c0ad8f370f3e17f42ce8f290096018c0d98ef50fea450c2d194bf250e06548e680250bde148428d93fd22d2182c2a6839111f601645448a81150a29d41f484ec80c700442d18063239a45cc01243eb95ae5c5c66643e987d22fd41f58c2c87d30fec1f48bf088930b2c8c2417589ae1124130817488933c1c12b8ff887eb128406d83f50105104606d830b0d9a03421fad8790747164480443a1a0122434883439381b6020c19882bd03de12d2198c6bf19ad0b562748b46842f085c1d18395215d085e7e68fb1072e3ed2109c66901d507ce35f8de0820f0d1c224922512d5005e00b899681ef084410696b128c2020a06cc2d52832020a00bc0d9002e083410980f709420e6c31e862b116d03de06d808304220834b65941881b3005c06c80f70422084c21580db0106083410789c9042e3fec7ea83c930da282207bc211042610ac06d8083041a3fa410b89c881b3036c0418211041a084c06c80f71fd20abcb65963881ef036400b8211042610ac10684110741036600b8211041a084c8278fdd0726414200bc0db01060844107801701b2533c08392d903e60d74b0680f7066107ce5038639042218cc4f586ef04fe1154751410781b2533c06d80830c7208443158213140a1b2435f963881b3036c04186390422083431580d9140a1b24a0c84a11006606206cc0d9140e4b7c4ff965913d6005c0658969041e271411b83f5204903663fe88110f9a005c06d80830c720844106820f0c663d5419d835d13d61bbc4e28cc30dba405c12a9046802f252408389a908da005c4f580d908e6281c06d80830c720844106862b140a1b243fc94190942606206cc01713d64134500894901b6020c108820d04260362083c01713d64134500894901b6020c108820d0426226406cc98703e6116405d94ff2a3d005e00b845b1402119ca67401785be252400e80171352041c06c847501b6020c31c862b140a1b2435f8f9e88eb25244d4846d83ea581c4b4445b81b6020c13f84599292036c0418211130e07cc05d8f48837b45dc0de43a98c46535a1afc011042250ba164d4f30456011411e410f84923eec7e440df8f2e5ed2065c5fb2c0e170c98a8b6d0c1645a43fa854d0ab20d7c011c0a31845007ea8d89f1308e08ba00cc009032658240b98d03192d00460088b0501b618dc31486cf2a2a0064258953301bd00665818011149614f45168629002218dc363863b0e9e036c4f291048023266c008845b12ce255a008c1f1136a0b2406d80830752043c0088023003e00642fd8811290e321c66a80cb2baa0d8c71d42c9821e17ec999845b15ce116408785450592269c4c8898f1326080421f87b312ca27cc2e18193020a5854b76445b933611642fd91b888b3028c51644158bf65c7a1d4c7fd075217ec8dc8a4e8753) (ReplayFast.packedGroup 6 0xa948ef457f854a483a2bec2a522f915ee15291848af30a944744573854a468a0c2c185010515c6361808285a30b4404142cd859a020a112c225010508ce1528232858b0b1404142cb8596020a167c2cf01050b1e1638082857f0afc04142c18582020a149c293010508b6152822c845f0a94117422b854a08aa1b0c2a506c10d8e152836285370a9414d4365854a0d921adc35b010515be15286cc81a70a9406942a1854a0a8214fc2a5053d0b7616e808285af0b5c0414227844e020a169c2d301050a3e1478082818f031c04140c98192020a14ac2950105078676c87472bed07260e481e1010512ce2598082884300ec021938a8033108400c84b08adb14047194549a4fa0092153ce731cf20a9c72f45318bf61f22294c68b169d148622f85211fc6036c041852901725514834826f04aa5494adc901c8a53117c06d808301725184aa286ab19d2040c29480db010602e422f89d928c2551429887bd197114c606d808308be02e4a3095452cf6581cc6b8d0a8a53036c0419607190e38f405d85d28a43204406d8083069602e406d808308be5184aa286ab13b217ec4eb98d719d2040cb038d0a8a3b42e43b990fa89bf137c0c141fdaef607f4834451ba8be1984adf81b488bf083406d88110bf64a6427a98bb094a12ac2cb85990b361674c05851b08e2119418c83110d0214743e187c70f2a117a28ed8bb041a197411781cf001600343e281d3234a117a28dc5fb01b620441b18103290e1b84b7b96ae8a330f748c783af244d145e2319259306a4712283c1af040513b68d5882e89c70984ac444dfac4e26fc15b8fc121de15b488244d7a1ee3ffc15a907a899b56f41104011802215ca259c01119b503f600880fc83db00440f640fb802203ea258c0111951124600896b688f300444404477802229aa23ac01114290946008825088df0044362446d80225f5a22fc0110e91116e008938488b30044943444780224ac2210c0112a9d105e008925a87ab0044b1943c9802247321d5c01126710e4e00885188507004437141cf80224c9a0d5c0112555066e008926e830b004489d4169802218fa012c0110049040e0d5810306ba05a42168185000e073c94c84f50bf620442cb8697028a051c0cd973d21f9066e34b819b1e2e1bfc787419b8d2e5b7c06d819b22021be487d89d70505066e37f90f309d2066c36e86df1c410a0e2958f6302c20a0a0e7c0db0d9a06ac08181690676036c04181cf1c5e38742988e26871306bc85c428381b6020c7df851d13c1073e35f86972e7a43ea0d5c185000e060c04d80db010651ec3fa8811035638bc5e586bf152106ae04d800702060d740c2816928f645a440880db0d9a12843fa855b085a060c0e781ab030616cc0b280db0d9a10b485591032fc636541418de1259a0e4a0e7c0db0d9a0d74216809b179206ae87c8683035505a600381690a8a061404d81cf19b207bc5e541cf8ab213d40038545030a060c04d81cf07123484c5e8b5687131ff434481ab1a51073e3fe868b088e06ae2fa841683371a2c673418582060d7406d8c57030a066c2ac854509ea1a5c76488d5096a1b3489184a122262f8c22f8c148337061462b810306ba0cec21681ab10221a5c764819b0ffa1b74892419b9172066a0d5c10306ba061462b833b01b612d4366842d0d2e3b2446a91210dba066e51a8c12830b315c00381830136036ca3d9169102217c425a8bf916523154206866c8207001c0c1809b0956128c408810308b2073c0d5819b07921fd40c280db01060d2c39b9082833712ac408809b01b6020c0cd8d33213a2f4a0cdc1ab095620443fa84a30136036c041875d03362d7c0f78c7320c622647378d128357128c21b84ab10221fd404d80db07aa020a0cdc5b10bea128c25588110fea157c06d808303360b7c84e81aa833716c406d8083069612ac40887f50136066c34290630a8a108421690a9081a41c2081c4a3086e12ac40887f5000e060c04d80db01060e240e783ab165e2ff462f85b30d16103498d8b8f08ce11942318102839f036cb48962d08b6073c330822f2b92002cc09823c839f036c04181cf2a89116e06d80832a32517cc0994188757036c041809b000e060c25183c916622ffc1a58737081a41ca1c4c17f0ea60e241d58acc88b31fd402c43d5acb624c423183d50756108446e81ef15ed10865c288cb17610f5686286bf15222e1c38d8bb287a705945dd41ab91321d74300843701362e8c5c28b4908ca070cbac8bb126e61e2c49a89390bb2165442b851b099606ac2948bcd0ab2515a1e4c43701b6020c1d5c6bf05fb17cc1e9429da206092638190fa8137581c06d86cd04920a7404d8bf8853b128c21b84ab0136001c40781831a521cdc1d58d2a8493001c124851731da145c04d81a501b6020c0888d290d7e3c4487788290d2e43ea124c24902c2051c04d8843301d09260da814706ba026c06d8083311e5814c0784a1101e20ac1ec90e2839f036c04183bf2bfe5a441fd941882eb1c5c87b409b853a026c1ae81750fea073cab88a430b86289cb60869704b1073e74481cf01b605d414e809b06ba08bc32e8a4305fa09241e490b70e16099478243c9a0521c2c8154249849209e4130903284933c3c0f9c2631dbd073e06d92830cae340c1174175853a026c1ae80db07aa340c0ba89cb2ba2))) (q (ReplayFast.packedGroup 6 0x49d408185cf0d864a641ac859922a112a63fe868b0edd06ce06d860301b61dc465b80db020612a42538473036615bc2fd86e1290e1ad23d8c6590d251dc606d880f0d9b040c65b43a181b60e843668cb70db738d408146cd8742036c301c0f705ba0b4c2b787290c061aac40881691dae194432c87708743036c1d08811101e15bc08186cd196e0344184830f0f621b6c45088a70d16100c20687dd07ae032c9d080ed03064d5c39b9104914f036c65b8bf91eca02ec55748a181b632dc62a8d29085e1f7679c82551e811b6e2b786bf0dee1bec71783d711ce1b6c34b86052c36389a3d8ccb70ade440c25a86bf085e34a47a182551e751dd619886bf289e0af2366c0db07420fd6407810306c50e8606d83f528f6040c1ae84a52cd21a5c1d0856f0a3f228437043a187421b343ee43f581b61ec465b856f0bf61ca4252936525320d64450925d0b320fd42a5851f197a1964c0643f581b655941fa8775136d22862b7869306321964bdc939a8fbb0bec3ba98188f631cb406d8cb712b203423b7ce491ac91cb61b180da8de751fc46a81f11a190a6e314842305351af665b80d087a332dc71f895327410e861d083d72a161dd41e8463798b643fc85b876f217916962b78cb727420af47b2429b8c5218dc8fe829a890b008c61042c9804636ca159cd9b1ec9032e16480cb07d20accb6a86972db61b442e086b31ad218442d280230d7a121461146bd86d258ec0478a2521b10fa635e869681970b2415983e901961af467b8099028e13d451290b68d7b17ec45343e985920acc2d3856f01a20f5c1f4836906c2051c294c30f21f11486185836287d30acc2d380d10592005c67b8521011e02341b1830909620fa472b45218b4a14a485c968b007a1f740bf80070121137e04c805f30a6581412742c98566169c16982dd0d56008c3599525059212ac1a5c8110add0b263458cf485670b2437982b3069615bc16e434b8ea241bc341867d0efe137a159c2c90bf60acc2ca867d22861af2159c6f300460d2c1598f570e5a3ada159c2b30a4241a4779826d19e90d2e7f18f350696148467a472d84da06bc67a9607169d1bce16486f30bf61ec4454830b06c2228439648a9b0ae22ca3d8c6f30592008c3d888a1061a0c2c47994a530ae0da464e954d1b7522861b083632cd2040a3d8c5fb0d7a228c1b0872d90221cb2379c8a1059222a445b88b916e22c7c24284a506161ec41b1892d0de6040a45cc77f0fba24b41e683092b2922de45488a1169e2fbc24294ef02fe2dc2454c8a105920da41b0830d0296156c2b785a5115222ce0118cf49153008c5c68db100ee3c42450c2c9048e008c450836119ea228e184892c91430b2404d83630612091c71b892d1cad0b2616488a1048e03442b780cbac0e032c1b448a185922284068856f0bf6228c67b88a7a2d2170494c8368914722840688729241226da450c77f16e22e4244fc22b045a0034492489d8076010c0da42c985920b4a39ec0db2bd61cf416e47fb8d566032083c7fb020d21c61c8887090ff011443f48978ffa27a2257c7fd095d10060038400890b2044242466d8be619b2397c2eb0e5d069e04d81a69127026c10c484780725d2a107c20f108d12a625481028f271e4c06d40218042005a38dc71b01b50b5e6d082d68c7f18fc06d42d3a8c20b4a442ccaf002d2206b2e801680cf1ff403344138a9e104a43fc39113dd21ce0e787c685bb551416e41c187220702078c3af01e121660518b9e90af31ac00b485384322c5a428c20116391f6e7888ef3056a3b2a296c7db0a59212609d8366851b1a7c050828c908f0294032802488670f24219484581463052421c12d018520bea358ece90575c3c53448298d6e05a240ac0db05e91ffe015821a8ff3307c0518da885231974117427b88b60792122c291048a1c3c13d451b84c24072152c2a50a351f661528f3e821b0a9408640df854a037a00fc2a5003d0b9e15282e685930a9416441e9854a54020ebc2a503d1020e15281d68023004404141b1854a06c23eaccab01051f1615289ac848f0a9412340db81b6020a3e1c2a516b11ed615292b48f670a944ae47b1854a256a3d5c2a511251ea61528eac819f0a9406747a3854a275a3cfc2a513b91e6e15295c88f270a944704783854a49823bfc2a525491df6152978c8ed70a949ce43e1854a0f82202c2a5080912d615284b48eb70a947e94751854a45aa237c46f01051d2615291e28e870a94758473d854a3d12396c2a51e3d1ca61528b628e370a9467446f9854a54ca0e8c2a503a11bbe1528a1e8dc70a9473146d9854a45fa367c2a524c51b3615295cc80a30a9402846c9854a5912362c2a513f91b0e15296b28d7b0a944e846b5854a5bda359c2a524091a4e15293c48d1f0a94adf4685854a629a341c2a524411a061528abe8cff0a94941467d854a541a339c2a52c5918fe15298128c7b453c041463b854a1aca31bc2a52f6918ce15297d28c530a9435a461fa91a020a30ed733010503c615280f08c070a94a3a4601854a5b2a2ffc2a524150f561ea80828be30a94b1845d9854a57022eac2a52b95174e15295d88ba30a94a9345cf854a53ea2e5c2a529f116e615295608b670a949db45a7854a22722d2c2a529a5165615294f28b230a94a2f458f854a4db22c3c2a513e11616152890a8b07) (q (ReplayFast.packedGroup 6 0x38fc71c8e9b1c8a00cc04f82732b02570ca4c43f987b239e20d6c0db07f23a0c6038e79035a158c68d8e9c87f309f40bc953d07ea142c73c8e9b0e123a4a1face791c7e39b471c8e9b013e097421243d986fa0f441138005075e012426e820d05960afc1668e7307b20fd41ef8e9687eb158c2b485970cea23b418a8a172b8a4f5c0be43df81b616842d183e31d223a0c73e8e3f1cda191c04f83c50f0e12e21ecc37d000a0ed414543d186fa00141da83af06fe0a2e74e828b1d050dfe32b8586844738fc01bc6171cf1001600285a3006e455c2cb859f0a22156c1e84005806e00141bf8e78806f001401b873b1cf100de1c686610d1e00141c6866109ba39447488e791d2e0b2c6a886471c7e39cc04f81d50971001626e820d000a088c73983df189a276c7288e911c8a3a5c01b864707b10f7e426837c84470df419d91bd138100161be838d0b2e167c28a80050cc238fc3cd80051c7e0cec168946304450f66508940310f10f0e2b181828747179c2f18569010e04f405b802486fb159c2b1837d0cc21d521bec37d071b158c41f818286ff176c2f380db0b2e167c28885e50bc6168cb17837f13ea079418b94cc86ff156c29642239d2e088c73c437d80925f421bbd05b055241f21b8c3711e9e1bfc7a943719ec61c0c7b3434b861e485219cc35901b615bc1ef833909560e8c08187290bf64d9492e8b6d0c02197439d8693039e497c2c8834b16e2318a1a5cb711aae4e8429586ff1ecd0ce606d8cb70db6036c2b7876509e90cc63f4867685c73e9c0d48eca84c705dc99042478e2e1c048404229842e4694c0641f587be07d210bc7bd0add07d603080d883e71c34380910283d342e41588f5680c3036c03083f483af203c08140ffab1a43ea065c0db10221dd2030c0610a9a0d7425080cb03ae03fc4088b0f0aa2389a0ebc10528f207ac2f5938e81ff1e9406580610a9a10bc1ae84a10fea036c40786d10d7e060c42b846d01fe07a453a8a5d317a2aca07fc06101b61afc1ae812d196e0f7c7b240cb80c215343fa8811101e03fc06581f303ae1b440c18adf042e07d466c42178da22b7c0c181f118ae07d634585b10e6e59020ebc0cb1022075a0f9c0db0d7e075e66b81f503e22de2065c81106ba036c06586bf161d032e07f880f102201842a6842f06ba12843fa81e9153e032c20683f7080629bc57681d715c1032e408835d0fea128421780610a9a203c0f48b150da22c342d8868b01b6246c57c83590ade032c28b90c308ba2bb20f4c6d1161a036c0f4868b0e6e23d42c641e98da22c342f9868b0b621cdc1fb8403081a59045718a7115de075e28c835881ff01842a686d1101e204406d83df06b20f6469481831a5603fc33641bd9e1e07cc77f4163861a5294202415d8c2a3a0a030c0db0696036c1ac820d08be05740658061054a0064665822f0cae10bc0b18195812243ea0b1c0db06ba1afc62a84830661024685c8263206901861ac845f01b60d7403086bf057a31540fd8b0e80c310bc0ae896306ba60041ac815d0196036c2bd842f06ba128401f868f0bb20264048805d00b6018431186250c4e19841718509101e1be42aa81832a1e1bb41bb83390b560a8428b876c8197036c3bf81e90cfa169c123867f08be15ec37c80cb02c6060c56686bf095105761ac80db01fe117c1ec90b881ff036c07f8195048d03fe0ae80ff08be10bc06d880f078215ec1fc8b5f16c21be435f8ba105fa0f1c1e19022832b057407f83c108be036c2bd820d06ba12843fa82a50032404c66583bb0b0e05840b686230c4e195c0c1880f0b861db463881951a221afc7914195854a08342158297004a0f640ca83710379057607f83c108be0834217835d0942036c44f8573075e075c0da8ccb0d1e1764313815d06fe4fbc0ca8025052e0f6465b9513078e41043b9904482bb05743e241d7841a0d742508217008a075a10bc0ff0782036c2b9845f0af60d7437c8ba107f229745af8b190d7e1cdc05d8f7081ff117c217835d0942036c10b835d01b612c407f8247045608b40068627071a48cc68540ff885e1284106835d0a320df407f81d788ee342a07fc20d06ba036c1148d0b2a9649340cf831b03ae17ac2f680ff105112c622f820d01b6227c68383af0d7e1ad46988b51133e12c235acaa700321b0a10bc20d07ba2a9c68386bf0d6a085c02484770d8731940f88bf0842f085c1dd8cf08d6b5b6433082a50d1e3b145a843a181b60e844a1460391ee3e7a217c4a107be204440786b506260c241ae80db0d8603442bd8955085e528caf881eb1a161dd4254d0fb13463c42217c0db095212d435f842f2e7a3d8a254c0d101b612a41178049271606d42d244a981b603442bd86f90c4612a42d28b7102c2180c02492e08c0710acb1c86032a0a3d8a361c35d0d7b32dc06d46b586120d7406d86bd01b615ec446868f0bb21be43118cb72b4e58140b089150c071a2cbf1459994063caa28fc65d09bf012411744a98b86137cab8904b1486601a1efc34b01b50d6606d83a106b22044407856f020632dc1ef435986b206cc1d080db0d9a036c47583a312850d661d080db07be06cc06d856f0e5217ec1d1810306b24d9492e43a381b615bc28f92d886b3036c1d08359074615bcb0384a9136d0e8e1d1905286b3036c2b785fb0366559435596d70e36) (ReplayFast.packedGroup 6 0x1d043a38168806f01840d981d700c2128c25880370346071cb9480ca838f1ac48d940cb80c2032c56c80db0672071c0fa8a0f036a00dc32b877d12e655c440884b1034618a4251854b232e170c14d86050a223bbc58786bf0795071e1228f4a8197036c25881a30c5200dc32b8061094602bc2dc805108ce591c2a382330196181414d41a3806e018425180db034612c41918ad906723d2c32b81c703ea09160d78cf31d6d071e26f81b483475ca42584037806e01842518437096209f406d87f50dea068c239832308d611c423281c715b20fec312879a838f2aa45458ab3154e071c52a922c8347117c258806101b6174cae7846708d2068c56c80af2c8e18fc312822e83472ac45458ab31546036c3fa837f14e900de4aa80368197068c4e0403780c2113c25884a308c6052418e87930672036c12286050536168c2f380371c8255c40f280ca88c7036c02884630b09113e25881d72e5107f606c823d0f36175433081fc87cb113c38883e4889f43d4387907a853b0a7483f41fd83fa5dec227851c8963018419c877104790dde1bb8f6280cb0194b6844a5835e07d2250c7df2e69126e17b82d489270154274802d00fa0cf46c98820800f203c00344838ac65de223cc1ab0fe511b60518347183511767b582b7220d115eb9c860f0a5a1fd41b7444b8dae5ce430785930a5910be5c58058883b02a42bf44058dda091216bc0af014a0b5a201d6d901a10fe601280b322e90fd6437883d2b150fc615d86ff136d0fbe83082ad1ed10f8ea508755301a171a1efc20d042203621ecd71b0bdd0f460c580a309690f2e2b790f6878745143f686a5035503f607e967100490a86150835b05450ed60e487bb05b90e8e405966e82df05bc62043758f8e0d763cb863a866327e453a41cb8326079418b936a81f3072c07c81e4857b0c3406841e99242440a0e2c5dd31b503fe1ff83ee813742e404d82b120a1026e0f48f46804322fcbd5401f8e26441a003c3cb000e1cb4255400781b61b6c00f859b0c1a17743b4876304fe0cc43f2833928f61a5cb34800706ba0d642e986b70c6e19840d5401f803e0084a3d869706b2198431b4021af3212ac239872c800f026c0038020803f0dd42558359038a16ec9d380db01fe1fac3f887990e9e007c0ab40ff838a1704393863701b61a3c0e285c30b820ce42c88b71057a03fa0e2c339274e036ca77860d0c2209fc0e285df08e61fac2e7868501a20e8c2ac822d0de21d3c00f43a381b609fc2398362872f2e24541438d9de6146c834437d8d621a9406c404f8146124c20781f5150e1e240fb8805152e0e34027837d1511013e0518a87100a124c0fa804f090a47e458693b30b7617e4a5f872b23da2302027c0a30ed2067c402840b127e29d4345852f161a17e48b39615276211dc0278540871b07d4051840b227e29f21bec43f102643a20fac37d01b607d42d2437f8f0a4944917976083eb0df40fa8a7106eb20343c885fb06721f1a0faca59014629a440881f514ce29640518a690bf60ce4af541f594b2028c534837514b61ff42fd860d0b5a599c4998935257223940fa427f894a018425141f586ea296c0e384570f161ff41bf845f14ba52043458a6530925c843988a6307720dac20e827d04fe07d42c48a6086eb0dd45338a590146321c53443758ffa0dfc1ba8a6910222964be388cb14ca2264356437f81b60df6534837581462962145c05b004906b618a836682bb0f0c2ed81ad02ba0b342b180052332165c306856f0f7620fa0d6c15d00921cec0d1c5630ad255c40be415d8ac615a40ae81a302ba158c0029199035a0ec441f41ad8ac600148cc883f0cc25de20d1c049075e06020aece970bb605742f281ad232639cc0d1828b2db21f24b6c80db005e0b1e39b8e9c8517464c73981a306fa00141ba41ad851605740d68e3f057e158c00291991ce60f7c04f8e6d1c723a4416388bd1d050b1e00284e91d2a1c9c74d41ad851606b42d085a307c6158c00291991cda39f47418591078a3a4474e8e39072e376c6d184e906fe3a52145c1ad2db20e342ec828a835b0b1c0d686610d1e0e3606d85a10b460f8c7418e7d1cda0e341e28786871b2fe462083f1185d0df64a980db2c5e14fc59442c7ac5e16842d183e31cda39f474183c512a62e720aec2c71fa23a54165859102b90b1e2b1800523325a3441f42278b2a0b320d6c563000a46641c641a39d2e0ac471f4179aeaa4e245804005ab260f640028e78805f28ec705400586fa00141d783d1034605e474186b9044e08342b381ad04ea09cc12d8e951cda19d40b48e392b3200bc14988ec805f19d4ad49599065600ba0d6c3d101b6345c24d8e8283473a0c1ec8e790bca0df400283af07a20ed42ed87c9058e0b4410683d90092068c2d085a307c639cc06d85db035a54f41fa88ef0a165ce20d6c0db0b3e165c28a850f0746301c22541a38bca0df400283d1076a176c3e4820d0ace061433a828a82f30f440bc81ad1ce505e61ec8e791d060df400283af02f20f441da804909ba083474b82d1051609f42d085a307c600bc2f385e30ad254f433a81a3016e11e4201417987a20fe4739817905a23a5a1fcc3d1035b0b1c74b41799d0608341be8005076a0f441ec81ad04fa05e426e859f0b2e0fe420285152d3a569a202c20d2a7a3dccad484039d22))))) (q (q (q (ReplayFast.packedGroup 6 0x125c0ee80e11076216c28390b8804341fc0728081206a03ac82e8f1101fe053c09e823d008a0ea4010824521dd008683f8f1101fe09dc7cf8053022200b4274807d0042208a09ec27701fe3e7c02980a105ca0444292855701c6466c41c90ef104a00b444840eb8cf60c848b2889b2b325bca072c081206a19ec83f83df01fe3e7c06c82dd06fa0c8405488f10afa032415180db080a039417797db08f6438a072c081206a03648b280ff1ab5020683f80ff1f3e020407280eb2006036409e8887005600e4788954121dd04f624e8497220e46d487140eb914a0202072c08120fe039412e82531e22176480140e5810241fc07f8f9f01ca3c442ec80d905ba0df40eb85d102864d8419281c521c600dc24b81dd18d1039604080ff1f3e015c088806f029e05244d990ef005a03941c4807881cb020407f806f029219bc7cf907f05d6015c0888821106a22b42ea80d906fa075c2e8840f064a438c24b81dd08c203943e685250dd9020607f8f9f20fe0bac02b90fb050a21bc41e8111027a417405080e30a4a097c3348537047a036402291ab1106209c435887701d6438c0ba81431e221c5488387e3052e0d5c14481f70d360204376862303450a5e0a18f1120fe43ec12f811109260e720bac17520fd04f683f90fb027a3c4414b82e9828605d214bd07f01fe3e7c142886f107a0bac02b81111eca027439780e10a4a07748718325085a1f8c38a9106827b01bc358907f01fe3e7c142886b10be0524054813d092e438c192829f11362f9c801413d815203fc7cf82852356220c12f82eb02220d5c249829721dd03fe08880ff20fe0e0409e81391e2208f421284710d82262c19785b90a76459433290fb21c640d413b849700aa0ba450d4471870204f478881391eca00a407f82dd20fe0444881829d12aa40d4235c389087b097402a82ed10d110961c080ff027208f483f9107084a1c1c8814425a20e262c38a90fa870343dc07f907f0e12440c0e280370702028c07f907f065a42e481a825b1a2d105607a80f329b10e0607f81c5006e0b6c62041c5a1ee41fc38c910681ff04fc87b80ff220e51ec34b871321f503fe1c09003038a0c3409f90f702763c4408880ff00c243ec1b082710796015481a832d21f103fe1c09003038a04ec78881371eca00a40889811206a095c20a80db0d2e137443e8821104646ac42f821b1d9e184c12083c101fe42e220ad6db0b050e060e281371eca04fc87b813b1e22464c15f90350b0601543168381073b15ec8774381871200a408884e700f6208c45f97a3146243ea0e2c1371eca04fc09d8f1102220344106838105be0d6c18d8313073a03cc18b857b206a438c87782d521f6195c22586d70bbe0714a5d847908790e0609b8f6520ba027c068813f21ee04ec788838109ba139c27590ef21f6013433189550e4e08bc81a910312c210921c0c1371eca417404f80d102763c44014813f02220e0420a851312aa40d41c4805500f6208c41680c3088f05e41b04415826e034409f82b28703312c05181791c0507f61ea8025015207f21b8c27321710a662ec8298867b09d485c42b38da2465a152c25b21710a663d480d8852f011c06941a389ba13a426290ee831f097413b9035302243ea0bcc03701b6441c003810302f21ff45448cb7056505e6003810301b632dc00380db220e3d9405d817908be23520bcc0d101b63d941a7907f02f20c3408a8f9e82f3001c081872c82d317ec92f87b10745042e10b860a81bb028c3ce80dd196e0da414b810b02f20b744ec86ab03a217e40b786731ed205a47a64179821603741738cb706d20a5c8378179067a3d9435f818e82f3028c7a6907f01761afc580416983061cdc0bc410b86d232dc06e80a302160b740b487512c761d4c0d1910482d30da465b810b05ba11ac06e829705321d9c07b837102d20a941c043718146198c33086c921063d3405d863116010a5e2b7823c821715bc06ec46b0f3a4be42fd880b24be0e8c32c810b196e202c92f85fb07460d9414b865901ba270424140dd86ca202c2fd83a324be196405180dd0f46105471d87c102de1a4c1b8410b88fe1aec22340dd81460d9406e810b1e563e3419ec0bb067a2602235c2e70a59119e0518a8303f21b5a14bc59108ce0b4c35589d901ee19643dd87b90f7e1e8c76b86d9088e0a5c5c5863f094d119e2c88659008615bc3dc87bf0e521d242b382a704221aac0b44465869a2f82231c17d28351166037881f0d7a0da2227c2110a863b4c26c835e884716fca568458880b116cafe428b80760294145440382820da21fdc05f2b290bbe17781dd092e32421f8c031105d0f2e0158a20870b0d6c40a42cd86c20b321c1c62b0c721b1c1ef4359808e17fa13ec369045b09f406d822d06b10dfe1f885ae86eb00dc25542d98bf60dd214ac5fb10e509f601b83590cc2195c31b42458ab61312119c5bb0bf20a3c30f94c1070a0e0ca5f88c1298e476c2014225871e0e2c14a82250049075e3ec85cf05b9071e0e38f1b221a13a488841c7838e3c64275910e838f139c16c403781b612c401b81d70f3e0184251833900c20b7401b80db0d1e1894311845f0bb2075c258863f016a02bcc018005038e189431f80b3016a036c14d84230bde11ccb6741c780c2001c3029147080906ce37b90808347420c15b8f688197) (ReplayFast.packedGroup 6 0x9f49bc402d898e3f02010c6d321f200847888f9f1eca43dc08c809d0ef2068481a40219f3e43dc2938f6502320274369870121f600847cf8f6521ee046400f90ef270e45245854021a1ee195409e8f9f03ee26bc81a401f803e3c4407f8f9f00d643ec0168f6500d2400c018809d022200840dd8be68043007c7888175088e0082030c05306020774c558206803f00840a390f7018601ac87d802d00d2034407f8f9f1eca027408881a3206a07dc8818061003e0d2a030c021005a01a4068811101fe3e7c7b2809d0186051c87b81a3206a07dc881830f00d643ec80181d7085a007e00f8021005a01a4068830f018603fc7cf80610fc60d8487183010709075e31786230c8a084404e811105061ecc06d83f1038b028c68b41a38042051c03581d6818701ac87d80691342400a035c0692006030c788806b027b09b485c406b834604f4311802100d640d412580ff005a01a40688625049a004c15092eb0f56036c0618f110caa43bc3208f6520063e7c04e8111040a0fc44328827060e07bc506406b81863c4409e8653220a01a4801806b10be35cc85c406b81fe3e7c0168f6500d2400c0618f1104ae208c03540c3834601a480180ff1f3e00b47b2809d004204440a383fb21ee40d406181a12205030e07f8f9f0042068c1fd903500ae04f40168f6500d2400c01880d102220ea4461852501860c04871914b0d2d030e04e80e3106e20b4061800706c1068e0168f6500d2400c06880ff1f3e02740108111061e0c24881903502ea3c440a390f7034325340fb417581fe3e7c016806901a20084184903500ae0c2c871830f22060b7c8018f65013a04440b0c25707ea562209ec9af206a01a4801894d004204f4788814721ee26bc81a802d01fe3e7c7b2809d022207dc4369102827b03fc7cf89af206a01a4801802d1eca095c43691032afe21bc413806b87122832034c06900d625540e2406b82c23f04b6c851d220901a6034802d1eca068c788802901fe3e7c02981611f82012409e809d0042044416f835b01c608bc2bd88390cae43bc41290fb09d201f2034c1a31e2205847e08049027a00b47b2802101fe3e7c2928069220601ac1ad822f045616442bd86410cae0ebc88290b921de43ec85381af095a199c1058723141a1b54310406b838a440c09e802101fe3e7c8c9895520ba43ec17f894f220e018417a406982c23f04024820d1d2e084c1d4842d0de205d481a95850cf61b94118801500d201ac7f983af03421f8c14a91670b86118a109c1a31e2205847e08049005a3d9401080ff1f3e04441ad830f062a15ec117905d206a43bc32b849b21f5068e09e80ff1f3e00b47b2809d004204440a390f7034640d40fb910304be0974292827720ba0a141ad83190bb2438c10990fa850b068c0e242779aa20c3c311916284bf044407f8f9f005a3d9404e813d0042051c87b81a3206a07dc88182df05ee0c0482e90e3057e172c3d9846906c1097607f8f9f034640d402b813d005a3d9404e80210222038c41c8837102e21dc11f86190cd243ec32b85d91aa20a2482e41f780ae0c14a0341a38042051c4aa81d682c300840d1895502c2051c0ebca1721f1058609e8f1102c200b47b281d5035206d458c41a3827a03fc7cf802d1eca02740108111206a015c0d190f7028e3c440ea81a902f2283441091ab106a55fc88181c505be0c6411d80e12e262fd20e2c1752069068e81a802d01fe15340a580ff1f3e00b47b2809d004204440ea817506b617642bd90fb0c8643ba0bac179027a008407f8f9f06c20bd415f893c827b00840d1835b01b605d482e80ff1f3e04f44aa903521720bdc2048d84827b008409e8f11028e43dc87d87012206285c04841a3804204f478881470bb243ec0bc836121f20c540484175804204f478882bf232617640ca413d934643ec4aa80e592c240d2016c021028203947e884a90042050478880e5027a00b422490ee827b00840a290f702823c440728fd121f613ac165817901fe3e7c029811100fa20848d5836105be081c87c83152069039607290030042050478890b90056051487b80ff1f3e014c136878f1046217c0bc811106c20d0c06383cb040a1ffc87d90ef07221a5c3a68a2481cb008485c81411e22400c015814521ee03fc7cf805304da1e3c410883502220b7c072905d0142038c070852703ba440c18c90e281cb008485c81411e22400c015814521ee03fc7cf805304da1e3c41091ab0f020c24881957f2069020638490f68043008414e907f027a40d415280811e2241fc01091030e1243dc0a182dd01ca08f2040c0ff1f3e020483f802122060bcc12e8707220e00dc2328814827b020407f8f9f20fe008488182f30cea09344d7959912aa004c3128f112006036414f826910290206010910320fe0f7c07f8f9f0102400c06c82dd0e121c1c14e90f7220e050c01b8f1104d204f481a831d21c6125c0ee8c69312e50041c9413d8102400c16e8021220641fc38490f702863c44015811108d5020607f907f0042020481a8335054a039607f8f9f20fe008488182f32afe46ac441829d01d63d9407285d905b6470a075c5d50589039607f8148810300844aa829c8043020481a80e512aa43ec0728081206a41fc075823d05d20394040903501d603fc7cf905d014241fc17281111e22014c010832b21c6)) (q (ReplayFast.packedGroup 6 0xcdc2e2819709f60f6c2d5402da0fe000c106801f047a00b478890b904ea096c87d90352faa176402f888d2b5219d40879599032e3184259402d86e241fa010c00300423c44016803120fe063c11e403180423c4401891f101c900c601084a8805b007c1b8907f1fa2116416540218006007c02d803f012a0084015907f067a43ec2858003004200ac83f833d21f6000c00f803f2d2a016c04a85c509f65fea015c17908060b2a010c003003e3a5c016802b1eca000c010802d003e05e41b482bf20ba027c87b803f00b6025481a8baf10f620c404890fb0a0a43bc0198842805b007c01f969500b602542e28e9720fe08f41af8191005a0a9481a402d863e13e2010c01f000600fc02d80950a1643ec010833d20fd0086001801f1d2e0084015c3131b1a134cacf40218006007c02d803f012a142c0ca4003a0060084001802b005a3c4402d803105ba03440bc830d00d500c639f89a121f500b6138826904ae00c2015c02b05ba036483f83df0042007c01a802d206a019401c828b041e3c440218421025e38cc0fa403980ca527406a981b26ed00b6016805100723c42028c02b05ba41fc0019003109e477409e40398056008416e82d7003e523a01ac02d00560b7406c80030042400c369831f064640d4871803510d6217c10290ef13660a7201ad07f0cd60dcc85c402d804200ac16e80d920fe400c00f805121de00e4016831f206a1bbc788812f087a06a420e8fc0805b400c00f802105ba0144877803901b241fc31980cf2da248cc2c285b30f3e40d42108f11025e10f2015c021005600b42238034805b19ac333802c806b01a47b280030042400c03f90fb23e240d485c803510d6217cab68205224e0e7c8778bf31f8100d685c802100d203440578f65005600d47889003003e09048f483c1078a438c853891d02b604940d781b503e901fe01a8f1120062f9c4328827004201a406880af0006007c04090352e8e24a4344807e81033d94092868910f901a601580351e22000c0109003003e111c09e82c110ba4174276903523e2247c03290fb00d201fe85c80db1e22155471b81af176a028c5934069803e13a4a7290ee8057400c01a8f110056000c010801f05be0c4c186903501a25624052886b10be04f40b08051808e16ca01ac1790042016c001803521f61cfc15e8848806b00840bc801f006a0d9418680d1014a1ed201ad0030c8a008485c807f02f2007c10e885d06ce0c4c186903509da4172001c021200642e4001826704de0954018d07f005b43ec8f89034800700840348f11217201fc02d9003003e00c47e08881006a000c897802d2ffe0884882864f21de1414aa88041012615dc1af803d832206e2016c0691e220084c089035015e400c7e0803500fe43dc369801f10ba218c8d5884110b647a4871832309765a2cb73802d05163d9409681d514e900b60ec801f03c63f040a9815f02d6107c05181d500a2080c7b28133058241fa001d00300623f0401a80691e221b4c87c80d902f2007c001885d06d200b2018d0b9004201a4788805b2006007c01e808121f6046442e803101b205e404a83690a0a1f2a018c0691e2200f4010807f00b660441af903502a6056c85383c5023a41fc34e886b0062222cad5411d82f20c344244119810243ec0348f11004242e487b90032356000cc08903523d2438c191870920fe05e4424400390ea46ac010801f20ba03640bc91f1206a0da400140818e0243da018d003043a088401886ef1ec901fe02d900307220a1c1cf80171f8200f40ad835f05160342016d0b9200608149bc821b21de43ec893839f0a0a00b2034d0f70042400c037802b010241fc034912f23e240d485c892d0f42193c32690ef220a01fc10d8391050e0e7c8e88fc080ff0154801802b143a2192034c08120fe43dc01086d3003e44bc03480af061a18a42a3807f1eca04a485c806f003e38dc252407fa1ee020483f912f00d20084186801f23e240d402a900304ae00aca7290ef0c9e139c85c81af00fe208441191ab10be47a411090e30722163c1434069a00600848f8903504ae00ac82e838905f25624437882700aa01fc2a980788043046483f80811f3e046483f811f1e22047480182690056014c01080d90152007c03481a500f2208c42f813d06b2058687790b90c9e08841cf876b1f8101a67cf811920fe047c788811d003e01a209ecbe7040a43ec4d990ee823f046483f8081004200ec08c80d9015241fc7cf9003003e047c81a805704a61f44435885f027a08147a890ee827b046400f81b0823f008408c86d30eee0a7208cc0211f3e400c00f81191e2200ec08f82c120ba47cc43c8861102e058487b813d206a1ddcb3190fb0a0242e432290ef04de00e4767416182323c44010811f058241747cf91f30e0243ec43c881710c200ec801801f02c219d4b31850521de481c893884682c33e7c81a813d929a55fa08fc021003e32da08cc0211f3e400c00f8cb70582417405082ff23e621e443d8861107a2f9c87d813d040a43bc4d990f701ff149c08f40c3803e1af2034c4a5217100867cf90031eca0b74068802100d23c440bc801f06ce014c089809d05be0c2c18490e302c240d2034d6d5200643ec4d080d105ba01a4184817900d7007c1b34069a00643ec3228f6500620b7400f90352afe5644435839110be) (q (ReplayFast.packedGroup 6 0x13c5db80070da215342a294ef0fea013c06d85b71c0e374c34483ad2e1503960cf84870231013e4048117009e0474526404f81462ca408b80a3185e001c20580e5090e01cc08780db023e013c34482010a9e593c4c0411f88160394243819f00e6047c0878121009f08040274121800e102c3c480a301b61a24100852f13022a14586843b2c8616ec2fc869121c10396243819f00e6047c3c480a301b61514c4b98252762536407285bb0c0e1a24090852f18b10486344854f21e9047e00381170146043c06d8c31033e121c08e8b2f04022a1c2a29897276207ac5b9846d0da6035c595411d890e067c2e18e47023303949d841178ebe0fcc06d8117299222d208bc07307e610e424f811701460d1c60a411786761224b0840e583d603940f3410f800e202c2fd87c126124d4406d88ef0d1242da06ec007188101ce0398c79022d01ce08b80dd014601cc97c810f1465045e00380dd014601cc61e811915e2028c2fd880b16da045a08cc0dd01b601cc0518c3d014615149a893150dc230e46158b230da62e5a06ec00701ba2bf46f58c79021d037603980dd0902487408c800718f22ef208cc1fb000e31e462340dd800e37c461a85fb10162db454e407380e60374075411784022c8a06ecb0700e7001c08b80db30d230ec1b592f900e6028c402923322f2037453e81f50ebe0624b85890f122e4acc48283cf08822604375828f150a0d3435f83b281bb48ccc3480dd05ce0a3a06ec11700e6028c97c88511482045c039834501b616d440280a325f21b4c3448d4b1206239410083a7164101ce00389ab24ce1b4c9d687f515fa4be406d807305be037459286870aa61a2438f8903246623943928c2c81bb001c06d89ab275a1fd403982df24ce1b4c57e92f930d2120406e882b0aa61a2444a871f1772240c37388e5246652945cc86c106825c3206ec00709c101ce0038afd25f261a403980dd051e07ec5be4073800e16d497c9869164a304403986eb051e1a2435f834f1192310a08bc7a50206043e24086bb187661a40e6879d0a8a4d8491982e72526529452083ab293a5354064819d082a4f4c37882252d3a0b7409d82590185040e0038b2c81d7001c6f540db81b6001c701408188fe202c00f97b90cb20202072c5e70941036e0518c4a81ab17ecb9c40cf90161822061c007038a2fe205fd69d2d0e19642fc819b0869028630286071016433c2f6843481274d7c9004091a0f63bcc2739078806f00ec01f82dc803314b4003c019000e040a00cc0370672006406d80912c0e17ec3e395eb0f2a024c06f82d90e7a15e416f830d300224b46298d0a81270ce400c83a08123006419c80db196e0b741b1801901b632dc16e841104fd006619c80910d7a00dc06d8fd7000e117c37980910d7a00dc06d8fd7047a001c116845f041a51fc1b188d500322dfa048c0db04fe14841ba40818f3a0f0a03fc2b7000101ae0e6847d086101a63c8880b02d21b82032c85909090146204840d164900d601a95f702f900e6a2d8317293900d64dd817c806316fcc4c402daa2e41f4129900080573cf41589018804323bc85f401f8bf60e8a000c001003e05e41cb4003806e204a000c00320fe00ac000802121423e7a010c003024241fa000c021000641fc00091031eca08f408b8c251f3d00ae0978f108043000c3e9907e800705e400180211e21000e00181251ec900860108f9f0002440c3d680031eca04b487b4021800604547b24003803e0da400190350002440c0108f11005643dc0918f9f06362122015c2cb20060004881878120ba007c0158f9f005a600c7a890ef129a1cca016c50b0a0243ec39a90ee8057016c18d853b295100860009103003e04c408d90f71f3e0c6c29d8d6e80070004881801f02f206b2000c02121ee4a5401a802121ee000c7b2812d01b6000400f83308007008487b800305964a52010c0211e2200ac83f812f005a007c16d8afc805b00ac1ba402182f200b402d802b004208f4369873f053900b60158021000641fc00f802d206a26c4124402d9f3e417434f800100061b4c335802d239500860188021206900c6001802b0da6007c4d8829c8043000c01882c51eca00ac83f803910d620b40288f9f022e027401040518056000c01f86d3003e016cada829c807341fc176866b2172000400f83732afe438c7cf832305b604ac5654031800600ac369802d8bb20a72015c179000600ac15f801f06d100ae015905c80430004001801f1556028c010402b80563c440bc80010006007c1b482cb1eca0494198402b8002000c106801f007e05e401583691eca00c47cf811513f200b2018c1c517ea29d40fc830706ce0c5c23b402d813e000c8f9811510f620c4010c0bf0066558c8774001803e00b4018817906d200847cf8003057e41748f9887b106200ac7b2809d022a00e40008b89017d00e6016803102f2007c0108f9f000600ac7b2811506d20afc82e82ff23e621ec41e809d01c207642338afc806300b4001803500620afc82e4031800600b40108f9f006200d47888f650052044c029801f01420bfc8f992d510f221ec2928527104a20c441e90f70d9603842ae84dd03de01ea01ac01f02f20da2018c01f0596030c1b4402da172000c016804520fe0084369801f1d2e09d4139825b21f63c4481a80eb111a56a433a96632b32) (ReplayFast.packedGroup 6 0x36c0b782cd06ee025c15184e905510b3e165855b02450b3616581230ab605bc169865d04dd0b2e0a8812285533adc1548eec85473d7c154905684df1ca434a416f8d5603340b782d70cb660320b7c12302c605ba134ce391d2213a474a41638fea18142b7953f0f6e202c0b1416f819a1aac091855b01b66034a9f865b1dae549438a8096825f117484240bb83760d3c7a69077017605bca82843f18ad048e0dd8269025e048c0dd4269869e3bca124c6850241085e37b8f13206e5e4487841fd85561c3c82d414985d2420438790fc812f3bcc04b907c826f416c2749056824704947a6410f82922b640dd40cd8ca21fea05ec84502d502e60c982e4803b135c15a84e71ff90016002802d017204dc0dd8697003a14cc0f181f101b902e600280b9003200b406181bb06a633ac52195b1017902e601680c3000a06ec1a980b90b3a168c2d4819f301202f61c68fd1125902e601680c3000a06ec1a981bb018602e440e81eb1fa2080c188892c8173030c052981b29ca03342eb8045030624b433a91f1240e589a016c0c3000a00b4000810f026e048c0dd803b01860d4c05c80bd026e06ec0f8801d04fd04de675935a824700140dd80dd03f209fc00281bb005a0004061810f00760d4c05c801d017b036cb31868d20fa0b3405e401d832600ec044948f21420074172410f83760d4c087881d20fa1bdc09b832d2101043e0dd820b04060b2c12c8313062a043c37b8f1302363e82087cf0f02363e72002c02d000a030c091810e826f1c3c77982652039043e01680010186043c40f41238002043c0a282d708920f32087c14302820f92002c0050fea017610c827e800b00b4b748697000a00ec09a8141010e516c0fe40058d2e5ba4061802d0002043c02285d514623f444aa8005018e19c422d84f7071a1c4402e410f8d2e17040618123026e16a4087892c826f030c091896d005a085c09b81451bbd085e06c87e73022043c0f583db0fc253b2091c5a30bce397c71c946504d239e2087d809033e625c7f9405da16a043c786402d93b60bcc016805d103a06ec0a7812301861f9c33a855b24b9048e02e802d05dd025e274907880bb00b41678745042e051402e82d70e3a57842de96830f6e1d6a02ec2cf07d25a0a016c02d05460b3a016c2f313b6048c016935b0132017402f80c3130a142c2868ddf003100b6016969d012e4824061868b20f9025e016838313b600ec13780c30286048c17986b90fea0d4436880970306092412d821915222f8a04bc0c7028600eca2d845b07aa079404385e1009e08aa016c1230f7a1eec06181430076276c8b486d10e3a025cbde950f03061a5c016884a84df049c06982170ade0a9c3db912c82470bcc4ed80c305d606ec1a98f8d04de048c83d8ceb0e7d09be1378fe285d7170c06189db0286023c30580db0e3a17ec346969d24ba0bac800826705d90bce4ed82f30e8a030c850826b2b721f9a137c26f20f90bce4ed8135026e04e417980db0e3a23e492e867505fd0bce09b813513b60bcc17a82ff8fce030a17ac135027256e428942f3ae765782177c9db04d6030a137c26f20d10bb685990b509ca42da175d07b20fa139483c42e98dfa1bdc83e42e79dbe40c4274903285cb516c2a442db83e206ea16cd47b0d2d0b36166857b04163d8c0a0814505af144c47c80da859b0b2c7b142c98f6e1fd42fd8163a2d2036c34482190e5249744db952504fe0f84355858302c64d8408f85a303a1058e35588ab0db223fc0b182571d410b1600194ee837728f40dd42c18d7e000215fc32706360b4a0d1c1a301462f9215ecb290146046212ad0cb04aa40f215bc0d902820342158c7370eba1fdc03241659c6650d40b9802480cb3b8c08c816501b9001e0038064854b001c5cd42a3800e100a150c00716ed014600380508043001c010429f800e0b3214ec00708950a5e00383d0852b001c217402f800e00ba0b7c00702dd0a2e0038b8a850f001c2424285800e23ba141c00710a509fe00386d684fb001c3fc4277800e0faa13ac007180109ce00387c284bf001c351425d800e159212dc00706dd095e0038a2284a7001c2e4424b800e265a124c007070d090600383988463001c350422d800e15820c5c007031508ae0038c7c844b001c9d2421d800e1a0210dc00726f5086600382188427001cb1d4211800e58fa105c00706d1081600383608407001c1b341f7800e38320fac0071c0d079e0038db283c7001c66241d7800e374a0e2c007145106ee0038afc8363001c6c341ad800e2ee20d1c007198d06860038b98833b001c5df419b800e30d20cac007174d063e0038a188313001c5924179800e123a0bac007091505ae0038d8482d3001c6b84161800e2df20afc0071821056e0038cb482a7001c64e413d800e2cfa099c007091904b60038d8a8257167430841219d8e030a08fc00726f9047600382c8821f0984139901e81cb144c06d4083800e07640f7845680ef4d648b4804e80e716fc041861d0885013e003804f1882001c087804f1c1601cc027807701ca200c08bc0070306582c5db40e5900601dc0c184bd00e501de039804f0bf201dc0c9811d16da594c3fa80070bee036cb5f81770592374c56e85b5293d01de02780e501b6046403b80c281cb53bc2dd80e5000e013c08b8a988233001c5db4117800e)))) (q (q (ReplayFast.packedGroup 6 0x559406082bf05760c4c16f804500ae009c75c951d025201647fe8fd509ce24b402a804880b30ab4048878d20ad01160148f3500ae030c1368f56805700a400e802b11ce000406886fb008a0c3c1024049a42e5622015c02b015a00a4068811b003900ae0138029000200ac0688057003a0f5c274809a80573d7c15c8ffc80530124014895f018500a602b8049005600a42f88027003a0b5c32e820b022204fc7cd8f9d1efe480c34982d51f120be47d0402980ae00a40138113013a06ec04982d700b20074013806100ae00ac024813705ce0bdc04b90b700a606bc1308079104246ac41a957f047e08ec07190fd0cca0f1c29294dd0632438204bc05309d20994ab9886f104e01e40d790b28127015c08981bb01ae00ac0a5865d0ab609ba030c02b0cba024a015c027012e0b5c015801d00c2026e06d855b0235018604b802b009200740ae8057004e0b9c04d8f5f00c206ec1b18113061a3e6a030c02721da3d7c16b800100ae0074088813f1f36027403090df061605bc14d409b8092009c04b82e700ae13a44e780c2812f007410580270d2e28c42ad85c123c900ae000804900ae00ac06182610135012604b801d2326000402b80490cae026c48482790185012602b8097003a464c11780491fca06a41514097803a165404b865d045e0034005800901e2030204bc01d23260304188842b0cba08bc006800b00120c4c0ae856f0e5260342fd824f012e4692078c15d003a0c4c2b78729301a17ec12791a506f2025eb0a81d280af007404b890713da015c76f851f01820c447848eff1d863adc0da81d516e212540c440c1840a007202bc10b012e3bb448389ed1d6e015c060851f1d85015e0788efd046a3adc04b8eed013e08244f68907004e3c2c2568033003a16447618eff02aa0e541e2829f05be049402b8ebf062e06d41ee81d516e22c82092c81910de223c30d824281e3025c4f68907003a03c41d8822681e3025c4f6890701e23b0c0858eed1d6e03060138f0b1e2a044404f8033111222bc41981d50181042e105801c812f042c35586b31d6e007408595651d7e0274787820b040a0b0c08882df06163b7c784805703ba038441c8817037a025a091c163003a15bcb6b80df24bd042e00e80271d6e00040858f0f05723b2c8c9820505be0c3c10b410b803a0ae476591931dbe009c78580330cae0814105822f05be0c2c186811100923c2475f8ec300ae02740ea81dd12f2030204bc2df061a55cc75f40278216007404b81bb004e048c068820d0d0601341b188fb232e25cc13984770031048e085801d012e046e0dd8363061a23ea085c097196d02be08d8602812f009c00e8097008e051436882b32586000487c878111b21c3417d4097815e009c085801d0a621e5c2bd80d10b9e025a085c027052e0002057c02700021afc091865f015e1a0c026874b099102be013801f004e034400e8097061e10b42ac87b2812f000404b80ad11ce1bec02240ad8ab61a5a04bc3d721f21a2402cc55b01b501167b382b92009009e056865b301a025c013804500b212fc06d8acf0d1226da02cc0590cb6011404b80ad0d260aec394865b048a54749048701136d02b62b785fb00b245a48cd40ab8cf2028c12940598ade007402c879101560874139880b0fdd01660dd804511f617ec00e8363012e009c02280590b021d2c4cc804b02e222145a6801880b308741b185630cb61a0c145980d0b5e1aa48d287bb015a1a0c15d828b002e3114a0f8059097e056414380fd04be0ffc1f640ab8376011447d40978cb6024e901801c804f196c01384c0812340641568f3c804f011432d801d09ba024434984ff0ade1ca4300980d2406577cb3291970bf6073c35489b913da002c00680270bde024c79a8097024a06ea04bcf351fba027c4f682bb003a044409f859914160b8c029807b104221d441a828d01c2103c0ec81d2812715bc2fd801d240627b44db869309ba191413880971e5a024c088813f255216643dd805307de0e942664093803a480c4db89ed04e215bc349836305be024c1898f3d040e21ac1bf885f0f765ffc1f74097936e15bc156809720c21eec1bf4097855a10a2049c8fb037502462b780358bf64ed200ec0af003a00d4022c0470cb657843a180d3014e02ac2b78729039e3a9a01ac01d0ade00743948045003a17ec16b803522d24972022c045006a007405781390ab615bc034872901b6497414586890432025ca94834d16d6024c0f14045806a0074057820d008a1974048855b0ade1ca4c0680d301b617ec0e78acf04d244b2048c01d0e520b5c00e80910b824972048c01d021618242b74035996e02ba00ec0af196e04bc06d8035000202bc00e817b23361c44048417b800241ec26b82ab237a4162097c00126620a5a00ec0db015e1f6c26b801d09d662940bd4035806a156c0974035815e26cc0c580010d7e07f43718123006a2dc415e41fd800202bc02280430fb60af417181a9056a3eb20c5c0af000200140c5412f81b60004057812f237a466c0fe809683172db40b7c5fb052d04be00080af02f61c2c3878005210900763ed8001003a0242091ca3b031502be165816f044608f400081230ab23f2c14b85fb025e1fd408780af04320d7413f85ef039a1b12097c001025e0a5c00f828a854706d415e416f82de0b4c167919b059e) (q (ReplayFast.packedGroup 6 0x2243ea948f004a03442b48531264a177c3cb852908a1008e01a8023006100d6020850128fa13142fe8627228621c408e401b8062006c04786d12721008e9c885fd0b7e182a00dc0410036008c36881808047007402087d5006206ec99282031d9a0a1c01181f10396054a018c0410062130ca3e8503050100c6018803502861b4201ac035007e00c416e81470da100c606185fd007e00d4aa08041003a06ecc0087d5013200c49b197450a02017c06882030d160154029804280930ee497083be80870954806403faad62d54bf8403b8f76458201ad5630565007600e8035007e012416e8037045e00fc01a804905ba198401f8035009208f42fd87c901be1e448a1801d05ba1764021803b000202ec3878325036500fe00e8061007e0a42030c049006a0184a9280698d16030a030c049006a00742ec80cd05a5012665b803b809200ec01a801d02860a641f280008077012400e803b028617ec0698127014e018432e860f0c16165c1144061806a17ec153912d0f6e183a02ec2830146096a024c049006a17ec02e916901b61a2402185d90039017602480350bf645a406d86890cba54fcc068acf06ed012601a82dd00d20a2c1648ed6806b082c01a80c300921a2c1f490f48093051c00e4035806a036c024855303750126024803501b617ec030854f0cb2015cbdc854505160172030d80d0d521a4c2a6854f0c92015a024c54d0bf60124030820d003a050409d868f007e19843e493250bd202dc13d829c80c30adc00e40498bf601240ae80610b9e1ac4187879703a1018602480350a9a17ec030835d0f92198434791bd040a0c340a540498092050400e40498a9a17ec024810d0b9e0c3c05980b50f2e1ecca0a80ce809300d4024406181b6153c2a6800b003602d4227805787fa07d2024c69700910156186830f229100d62a6803480a7154403c80a303e901260f983d6808741f403f8f628053155406d40078526001a00ac5c501b5001e06c862d0c7218d41be8007002a00a40c280431c52012402e404385a6001c07790a100aa03643168060805300541be80d90dc215ba00ac02906fa010c00a8f6d048e54a200ac007005200541be863905a60f5407795af029d010e316920901b100a600382d30286010a00ac0150c5a01541be807b05a603643538029002a003431c83c9086218b431a806b000e4284194812101220362014c0d905a618b431c863500d6001c006801b00aa0df403e85e100ae014c0998257066e04e42fc95e100520246001947b2d3d014e00680150332014a03ec56900aa036435386a900fa5244099407d81b20b4c31686390c6a01ac003837d066e04e4115406b8dc6061202bc63921420cdc13d813280a703cc172404990120a92021c55b01862b3c135400780aa0364353837d0c6a18e431682d308ea3384029806b071e001c145805700fa010c024817d26d25d9203ec0d9076e1d5c7d7816680af16ec02b400799c218d4353806b071e18e43168475037638a402790a130362d342e08e33017e0eec43f800680a70b4c670837d00a60ccc19b820f05a6227400c407b849e0cd203cc55118a1016605181f103c5014e1698ce101b218e431a862d08ea015402c838f08fe014a030c0c3049e482476340538ade014a02cc0d905a6015402c8ceb0c7218d431684750d4e01840998003086653bc02196730779018606c82d308fe0184a7780a10da1018616986390c6a0364316847500aa106202ccce10c7218d4316847503761a9c1c5805919c200642e180570eae53c47d7405986060a1a02bc5f90869015631a862d0c4a18e424880c30c5a036402992090d1654a2029c0c306fa18d431c862d030a0a8490480030d16405483a8267213101260218639014a076c895402b81462c5a014c1c701c9009e0a48000803b00a400e802700563f4434282d6805700740158049062a0812024c01d005200ac3c080530f06012446c814500a9012600e802900561e040298783122604c402481ba80ab0074014802b0f021e0c48981bb043a02ba029c029004e092416b402b8052009c02982d704920074014802700a60b5c0a2802b06120d8a029c029196e0124014402b8052009c01582d7196e012600282d8808b305c05181b0805700ac0148765003900ae0158029003a07a43428001055e1bec82c402ba00a00ac00e8029008a1a1446c40458df60002015c029003a00ac3b28ffe80571c1400290088053015401480591fba011402b80491eee044c04e8053004e3ff475c801d01820b7c01589b7093613a47ea8311118a07740708839104a0f3403e402b803a011402b8049005201547bb81130182016404e80530056009c75c878305760fb40d780611042283403d984509ba3bda030c2df00a646ac41a84e301c23f540ee8311118901660228057009200a402a8f77022606ec0158059024600a400e802b0d560c2406186b304b1016601586ab008a015c024802900aa3ddc08981bb013a397c0138ffd1d72007416b8fff0d9e139c2fd87a301b61ebc16f92a9200a1eec07f90071072192ca01405581860154014801d1146081202ac045055a015c02a826d20a101560228057009200a42cc82ad004e415c327802b1d7215bc2fd83ed035e2834411885f1ae608841f783910cb21eeca7783e280930074024813f04150126014802b003a) (ReplayFast.packedGroup 6 0x38a004c009007d00e6017856b0146045a004c0a3003200240b54015a5f2040a004c0a3038a064c07c85c301f6005401c800900c2059201cc039032603e423b8025169a0c44033805d00d903ee061868d06a6064c07c807b20fa00e40e585e10bd65ce406381052f5a0c6407e8173311d01c603882bc81cb03ec077803f01c903fe919810281f7028c00c84db02d500560c980f9002a03eca1a81b702e646c45a6810e81f7064c07c801500c2019c01ec03d004903d68d880b481e7064c24481ff1cc902360468102808b006402240f181ba03be00c80bc81d70a2c4018dbf005d02a605491b0807b05b401e40e98c22182c2fd800281cf016436840e5814a5852008c80b03c20042071c08900010386302869881bf029408740db814a025408740d78326032206ac0850116064c05282e481a7026417240cf88860e6a066c3c1018631bc19f87608193122405281ea8107044404140c782221f5a060c111040502fe0a881ba817705340dd40b7829e06ea034c069037502d61ad81ba816715640dd40af828a06ea056c1470375029e0a181ba814b03cc0dd40a1826a06ea04ec0ef0375026e07a81ba8133039c0dd4097818e06ea04ac0c90375021604281ba8117022c0dd409381d206ea048c13b0375007600e829680230074008408f803a11ba046c01d0c79022600e856e810f00742b8408389ba025203fc4dd098101ee26e869680ef13fc06d406f8a02036a035c4fd01b501a604380da80cf022406d4061811a036a02ec4d501b5015652681d6808706840518b20805700ac09e403b833a028c59840358a9e019a018c05503cd006602e801900f1008e36e81f680330064011840f05be00ec0bc80a304ee01a48708031305a4392018c01900760a2c36e807f04e9006601d8043014600c401788030032068c0358082803300d4018802f1006008c01d80a300c2060cb05801880c300d401d807a806b00c40178803004600d43b481970b8601a403b808f01b616d40488e952bca132c03092811256233404997030376154c278806f141d024e01788030b86252c0c1406180c214f2048c0350ed2065c2e180770d2e023e268855526964d3203bc5c3006a065c018802f1006008c3b4803b00ee023cb36934d03061e9c163408f8076008c018802f10061a5c03bc06922021f8c870845304fd00c698a803b00f9008e01d8035014600c42fd807726e2056c0f881bb034e008a03bc28b00ba00c402180a300ee07bc041c1ad00ff224c16d407785b617ec0518559010501ae01d804303de068a018c05d00d600c4017406b837607c402ec03b04fd013e06d9169037500ee02180a303ea15140dd80350076013c01f8545033e170c10a9227125e4fec9eb81e502e6523c08080fb06be083442b888501a21eec984404f8a8a06ec0e68cfb01b6013c05180eb0a6a07da01dc03500ba00ec0cf80a3052a1da49a8804f2cda060c109817f0ea609747e2403b806a00ec03b82948077028c021805d007606b202ec03505be14e414a405981b6156c0dd4043806a028c021802f0bf601649b8880b26a203ac13f9315057a4d940c3885501b50166145805904fe07c40f781bb11260af202cc0a303ee0a2c021802f0bf600d43ae8295043e03ac22a9397126a239402c82bd2e72153469380c280b3042406140438f4a1b7c29282df1006010c21680032211010e4018035008606ec03b827f112601e2021c04300b1015677380ea808700d416f8539007f07ec15e4035814600d401f804300aa060c035805d005e0f4c12d803f008601ac449827e80bb17ec02e81a7262a09d425780c280bb060c2fa875f01464cc406d868900ba5ee4398806480bb028c02e406b80d606ea03ec0a303c601e60f782bc80bb017409e82752d725c2a02ac055006a01e4021803f00ba01f200cc25b003101f606d80a3027a28bc0d1807bae06006202ec1ef00ba006203cc03f00d606ec200827e80d700fc02c40618bf2028c1bd873903cd015601f85f922d201640dd4043807e00d41458803005e1fd42fd8043262a1b8430788c70da6153421b80550ab2006202ac0db014609fc0e1818d03de51c40d64043900600bc2fd87f526c900fe01f87f50516013c2e08803251e00ba01fc043037607ec01f802f00aa0af4051931503ed015601a82df0f9a0af402a821a807f010c0dd81fb057a00fc0308183009e00d405192f900d6079c39c80eb089a0db4729406b8bf25ce40bb856d04c5018601f87a50146070415e988f030605dc0f3405f858a060a02ac0d705c2030a01fc043037600d43af803f01b6013c2a986890932089201fc7a505be028c02a8003007e094c2169108807f17042aa971f284e176c095803e80ab0af405192f9097a03aa021c0350146010ca3d973b22d21fd42f085fb005e01540c184cf07a60af497c931d097a5fb40c7877b04f9015602191690bf6000ca3d40438a8a00d406d804f05be028c12980570516028c0218901248646740fb40438516153c0ef80c2807f06fc33b934c807707ec0dd40358146075a018c8030431008e0cd81ef0329006e02080310036198c8cb952d0b02110a00dc0310082006c357865f0eb254b426485010a060bc401d8581002e02240dc8563084606441fc80d0803700c400d858128fa035200dc03f002e00c4aa08041003a00d400d8023011e))) (q (ReplayFast.packedGroup 6 0x4a003c0bd046e0152002c0110003291c2e183550186000406080bd081207e413f8193000e10ec0048005005e4c541124009817a10ec40487a5210a41dc0668003090e0152003c1f904fe291c00380150449001e0618001017a07e4257827f01fe0152000c0c3148e1024003802f0bf6338c000802f0812291c2e181f9252209fc11280050019001e52385c303f2001c2a6805301d21bac13f400783f2030c204800108121a2c4048a470b86092c13f800d0f120014297822501e6060a002c68b101200743e6926b0f1603a449a8937112e4c6c00288e5120a00a42d88a3f04721cc4afb80168003030c3458809003a0d5410081f9000e10ec00090f520fa440400280c1005a43b47b1811500663e7418d830d21fa416c34f809f051221ec4188018800310e421f843b086e030c34596e9057a002401788c70036000426d8274801320243c480bd04fe015429782510305001e0fc8201086e2024004802b01fe001c02180210b4642d42228605001e00ea004c43703f2002413f4037811a02f2018c0890581009e19f9794804737040814001881e000200dc40f0061003e8a68102801b62340814009a43a040a003d139020500160028049000a01dc037806b007a55c4061825927ae279c0da904b300e188c0cb804b0d5e15d407680630239001601e8007000a014416e80b3012a4d240134005807200f4003801b0bf6153425b86b90cb6021c3e7807f0016003c00680470096158c2dd82d3283e266439883b50f72032c08e8005051642b40269189084e0a3c20f83d9001202ca002c0050356475433d8120800f00e4003865b0f9e57ec03f4007800e00e403d80c30d1a02d403a801b1e1d001e00380410072007c2fd801b0f9e4d24a1d865f273616ec3449143006243f40118201006e43849eb81748047008c0b54041800e00e400f85fb007a02cc05780ad26921f3c21680ab018603444ce86230c4a197c12691432a91001e0258041000d014616e80d9008e02a2026c68923d628da01cc011005e00f44038039016601343e7807f008e010402585f90b76072419d80b501861a3402b80bd2ece1b7c13f84131c660af2026c03d0cb6195402b8027016a030c1d480bd0d1a1b7c87e402785ba036401380a722ca048201cc03d0a9a00bc0638355100e12dc061868d00ea00e499189030e421c7c35c86d3009a3c3c32a94f70cea24b2026c24b01861a34aa08041004e440404180c1005a07e402d80d104fe0c2c0f6404980b2291c008403da352465c076803c808b1204081403d8cc601343e7919701ce030c01e803f8022101c15e403d8566558c0388efe8027004c069403989de162c27940058f22202c0024001800208c201bc0010a4500c6000822c80330004062401780023162008c00101b9002600083550692057a003c00101861a340da807b00a242da002d22929ed000605180f10002001414a40018002002400280171016004400f86e9011d0006051800503ce03c400485f90b76005c14a8157000e0004018967f2ed65a5c46084171e6e033a003c0050146079c14a8007005e1ce412086b9006e040c40d892711ca006201bc0a301e2001400485f90ac60074147847f14a608cc03980090b7617e401b801d01a203d406c4037a9be52b40684031801217e42dd800500025a5c867941f02b2530a004c0050146079c00487a5000e0014051821303064c048a9891100335cbc0614009800a005c051802f052a060c00480f1010247bc081913303ad0026051800503cd001e401802e800b028c00381e303e2001402c8009005e02cc05181f5006e028c2e1931500b9002600280b300b2001c05181e303ea006440180090146001c0f1803903ae00c403c40398abe16d43af8341031a51da018c5c30722028c4a58030803317dc3d280a303ee017c3448039056100260c180ed00f1001600c80a302d6001c03e8009000a603a004c01d001100de003807c801302d405f80bb0126027407b800700fa170c045803c800f00240038037007e007407280190146011404a816b016a02941ef945b016e009406a806900f60a148354045801200dc00e80ef016a029405d403f803a00640518099012e02ec05a816a806f0024003801d00b202cc07780b507be00dc732828b014a4d7c08180e5014601540fa81f70f16106c08c80398b8600d201bc0b5012a00dc06f4007801200fc00e80e5008a03bc9af8103000e02c40c180490bc217ec0709765051600e2024d35f0206016434480a3009216742e186070192079414582110bda00e4985806480934d7c081801d016a016434480b30c1a1fd4024929128b201840518055057a51040fb406181aa38da02ec03503ed01263fa803901ae000a003c0b50b7617e4bb580492bee4c3c3a580070d8d012605a80590f9e309c06d404580120064051805c807f002400e80e50032028c36885cd007e00bc2fd8dbf10ce5ce4027860b05161eec2ce8049014a026c0b480ab02c235840224049823e02d405d809505a2012201fc0090032028c01f805d2c3100fe39b86b9001200740728019014610dc17e803f016a030c0b4812d01d61a2c1fb848107ce040a01fc0090032028c01f805d016d00fe0048019014600fc05d805d814a05aa01fc0090f4a1b4400e80a3012e0254050945b070603ac0128405010a045c081401d803a) (q (ReplayFast.packedGroup 3 0x1ae4398854d25f50006000973f000f000c01785fb2e72170c02793150166089401a8056800700444038031001206940008003067602d400580c3017a09fc01f800d0876041c24f90b1044a22c424392b300aa001c524400d8012069400880310002000c061803f001609fc05a80bd100e03fc0078055000e567c2208d25204e01141124003801a00443d29611100e588c00980bd0912000a009c01100120d1c83484070185003e0048011100e03fc01180551a4a0892006c00914720042005d8610021002615e80110002092cc30827f1c6e0024c47808b010a035401280b9018602f40b68091004e0472004c00b0326) (ReplayFast.packedGroup 1 0x2200040018809000a001c01782bd0bf6102c0278689001208943ae928d121e490c9358801006d0006000827e8013007cbdc8dbf0dc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37935 : (runProg 6 (evenMask 217) (s37935,get4 s37935 0) p37935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h38 h56 h60 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s37935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3273 56),(R (R Z7456 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u16 Z794 16),Z4426,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1427,(R Z5089 u78 78),Z1427,Z1427⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5752,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z166,Z3540,(R (R Z7657 u30 30) u94 94),Z166⟩,⟨Z1056,(R Z4758 u78 78),Z1056,Z1056⟩,⟨Z1614,(R (R Z5214 u38 38) u102 102),Z1614,Z1614⟩,⟨Z2626,(R (R (R Z6533 u30 30) u92 92) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z344,Z3826,(R (R Z7790 u30 30) u94 94),Z344⟩,⟨Z1165,Z4866,Z1165,Z1165⟩,⟨Z1876,(R Z5353 u84 84),Z1876,Z1876⟩,⟨(R u56 Z2846 56),(R Z6840 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4128 u78 78) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1287,(R (R Z4971 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2204,Z5540,Z2204,Z2204⟩,⟨(R u60 Z3078 60),Z7087,(R u60 Z3078 60),(R u60 Z3078 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,Z7507,(R u65 Z31 65)⟩,⟨Z907,Z4532,Z907,Z907⟩,⟨Z1504,(R Z5117 u78 78),Z1504,Z1504⟩,⟨(R u49 Z2505 49),Z5801,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R Z7693 u92 92),(R u1 Z206 1)⟩,⟨Z1093,Z4783,Z1093,Z1093⟩,⟨Z1660,Z5241,Z1660,Z1660⟩,⟨(R u49 Z2699 49),Z6610,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3873,Z7843,(R u16 Z361 16)⟩,⟨Z1187,(R Z4909 u78 78),Z1187,Z1187⟩,⟨(R u109 Z1931 109),(R Z5388 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2866 56),Z6874,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4168 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1322,Z4996,Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z5587,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),(R (R Z7142 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,Z7557,(R u65 Z65 65)⟩,⟨Z960,Z4620,Z960,Z960⟩,⟨Z1577,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1577,Z1577⟩,⟨Z2522,Z6086,Z2522,Z2522⟩⟩,⟨⟨(R Z269 u38 38),Z3635,(R Z7743 u92 92),(R Z269 u38 38)⟩,⟨Z1124,Z4806,Z1124,Z1124⟩,⟨(R Z1778 u102 102),Z5267,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2759 u38 38),(R Z6754 u92 92),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z391,(R Z3980 u78 78),Z391,Z391⟩,⟨Z1207,Z4928,Z1207,Z1207⟩,⟨Z2041,Z5442,Z2041,Z2041⟩,⟨Z2978,Z6955,Z2978,Z2978⟩⟩,⟨⟨Z618,Z4251,Z618,Z618⟩,⟨Z1360,(R (R Z5021 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z5626 u38 38) u102 102),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3205,(R (R Z7261 u30 30) u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R (R Z7603 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z997,Z4737,Z997,Z997⟩,⟨Z1596,(R Z5194 u84 84),Z1596,Z1596⟩,⟨(R u113 Z2557 113),Z6330,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z3715,(R (R Z7771 u30 30) u94 94),Z321⟩,⟨Z1149,Z4836,Z1149,Z1149⟩,⟨Z1841,(R Z5328 u84 84),Z1841,Z1841⟩,⟨Z2807,Z6798,Z2807,Z2807⟩⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4951 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5493,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3018 43),(R (R Z7003 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z764,Z4330,Z764,Z764⟩,⟨(R Z1409 u92 92),(R Z5063 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5685 u38 38) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3244,(R Z7424 u92 92),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 (R u56 Z3282 56) 60),(R (R Z7460 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4470,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1431 60),(R Z5101 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R Z5762 u38 38) u102 102),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z176,Z3553,Z7664,Z176⟩,⟨Z1065,(R Z4767 u78 78),Z1065,Z1065⟩,⟨Z1618,Z5221,Z1618,Z1618⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6550 u92 92),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z349,Z3831,(R (R Z7795 u30 30) u94 94),Z349⟩,⟨Z1175,Z4875,Z1175,Z1175⟩,⟨Z1881,(R Z5362 u84 84),Z1881,Z1881⟩,⟨(R u56 Z2850 56),(R (R Z6848 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4142 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1302,Z4979,Z1302,Z1302⟩,⟨(R u43 Z2211 43),Z5549,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3115 45),(R (R Z7098 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7526 u92 92),(R u1 Z36 1)⟩,⟨Z929,(R (R Z4558 u38 38) u102 102),Z929,Z929⟩,⟨Z1510,(R Z5126 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2509 113),(R (R Z5822 u38 38) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R (R Z7702 u30 30) u94 94),(R u65 Z226 65)⟩,⟨Z1098,(R Z4788 u84 84),Z1098,Z1098⟩,⟨(R (R Z1676 u80 80) u92 92),Z5248,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2713 113),Z6677,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3877,Z7852,Z366⟩,⟨Z1191,(R (R (R Z4913 u38 38) u78 78) u102 102),Z1191,Z1191⟩,⟨Z2009,(R (R (R Z5395 u38 38) u84 84) u102 102),Z2009,Z2009⟩,⟨(R u113 Z2924 113),Z6889,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4202,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1329 u30 30),Z5003,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2240 107),Z5598,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3179,(R (R Z7206 u30 30) u94 94),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R (R Z7569 u30 30) u94 94),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R (R Z4642 u38 38) u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1581,(R Z5156 u78 78),Z1581,Z1581⟩,⟨(R u49 Z2529 49),Z6174,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3654,(R Z7753 u92 92),Z285⟩,⟨Z1131,Z4815,Z1131,Z1131⟩,⟨(R Z1782 u102 102),Z5271,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2782 u120 120),Z6781,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3998,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1211 56),Z4935,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2047 u111 111),Z5453,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2990,(R (R Z6962 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u109 Z657 109),(R Z4270 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1371,(R (R Z5034 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u45 Z2298 45),Z5653,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3209 u94 94),Z7269,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R (R (R Z7643 u30 30) u92 92) u94 94),(R u65 Z128 65)⟩,⟨Z1001,Z4741,Z1001,Z1001⟩,⟨Z1602,(R Z5198 u84 84),Z1602,Z1602⟩,⟨(R u49 Z2579 49),Z6358,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3722,(R (R Z7775 u30 30) u94 94),Z329⟩,⟨Z1153,Z4840,Z1153,Z1153⟩,⟨Z1853,(R (R (R Z5332 u38 38) u84 84) u102 102),Z1853,Z1853⟩,⟨Z2831,Z6805,Z2831,Z2831⟩⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,⟨(R (R Z1253 u84 84) u120 120),Z4955,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5513 u38 38) u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R (R Z7007 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4368,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1414,(R Z5071 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z5708,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3255,(R (R Z7435 u30 30) u94 94),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3306 112),Z7480,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1477,(R Z5105 u78 78),Z1477,Z1477⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5773,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R Z188 u84 84),Z3564,Z7675,(R Z188 u84 84)⟩,⟨Z1071,Z4771,Z1071,Z1071⟩,⟨Z1624,Z5225,Z1624,Z1624⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6574 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z353,Z3859,Z7803,Z353⟩,⟨Z1179,(R (R Z4882 u38 38) u102 102),Z1179,Z1179⟩,⟨Z1885,(R Z5367 u84 84),Z1885,Z1885⟩,⟨(R u56 Z2856 56),(R (R Z6852 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4152 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1307,(R (R Z4983 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z5558,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3134 109),(R (R Z7119 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R (R Z7532 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4568,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1516 u94 94),(R Z5136 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2513 113),Z5852,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R (R (R Z7733 u30 30) u92 92) u94 94),(R u65 Z233 65)⟩,⟨Z1105,(R Z4797 u84 84),Z1105,Z1105⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5256,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2720 113),Z6694,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3881,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1195,(R Z4920 u78 78),Z1195,Z1195⟩,⟨Z2021,(R Z5406 u84 84),Z2021,Z2021⟩,⟨Z2946,Z6933,Z2946,Z2946⟩⟩,⟨⟨Z589,Z4216,Z589,Z589⟩,⟨Z1342,Z5010,Z1342,Z1342⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5608,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3183 u30 30),Z7244,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R (R (R Z7588 u30 30) u92 92) u94 94),Z88⟩,⟨Z988,Z4688,Z988,Z988⟩,⟨Z1585,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1585,Z1585⟩,⟨(R u113 Z2549 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3680,(R Z7760 u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨Z1140,Z4819,Z1140,Z1140⟩,⟨(R u107 Z1815 107),Z5283,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6788,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4012,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1219 56),(R Z4940 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2059 56),Z5464,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2994 u124 124),Z6978,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4280 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1384,Z5045,Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z5663,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3234,Z7399,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z158,Z3506,(R Z7649 u92 92),Z158⟩,⟨Z1005,Z4750,Z1005,Z1005⟩,⟨Z1606,(R Z5202 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z6390,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3763,(R (R Z7779 u30 30) u94 94),Z333⟩,⟨Z1157,Z4849,Z1157,Z1157⟩,⟨Z1862,(R Z5340 u84 84),Z1862,Z1862⟩,⟨(R Z2836 u120 120),(R Z6819 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,⟨Z1275,Z4959,Z1275,Z1275⟩,⟨Z2177,Z5522,Z2177,Z2177⟩,⟨(R u60 Z3065 60),Z7032,(R u60 Z3065 60),(R u60 Z3065 60)⟩⟩,⟨⟨(R u16 Z779 16),Z4386,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1418,(R (R Z5076 u78 78) u84 84),Z1418,Z1418⟩,⟨Z2329,Z5715,Z2329,Z2329⟩,⟨(R Z3262 u111 111),(R Z7448 u92 92),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R (R Z7492 u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z898,Z4514,Z898,Z898⟩,⟨(R Z1490 u30 30),(R Z5109 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2495 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3572,Z7681,(R Z192 u84 84)⟩,⟨Z1083,Z4775,Z1083,Z1083⟩,⟨(R u16 Z1635 16),Z5235,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6589 u30 30) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z357,Z3863,Z7831,Z357⟩,⟨Z1183,(R (R Z4905 u78 78) u84 84),Z1183,Z1183⟩,⟨Z1889,(R Z5375 u84 84),Z1889,Z1889⟩,⟨(R u56 Z2860 56),Z6856,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4159 u38 38) u78 78) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1315,Z4992,Z1315,Z1315⟩,⟨(R u107 Z2228 107),Z5570,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),(R (R Z7137 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R (R Z7537 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z954,Z4588,Z954,Z954⟩,⟨Z1573,(R Z5141 u78 78),Z1573,Z1573⟩,⟨(R u113 Z2517 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3619,(R (R (R Z7737 u30 30) u92 92) u94 94),Z247⟩,⟨Z1114,Z4801,Z1114,Z1114⟩,⟨(R Z1754 u38 38),(R (R Z5260 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2734,Z6724,Z2734,Z2734⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨Z1200,Z4924,Z1200,Z1200⟩,⟨Z2029,Z5431,Z2029,Z2029⟩,⟨(R u60 Z2959 60),Z6942,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4232,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5014,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5615,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3189,(R Z7256 u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R (R Z7599 u30 30) u94 94),(R u1 Z104 1)⟩,⟨Z993,(R Z4733 u78 78),Z993,Z993⟩,⟨Z1589,(R Z5172 u78 78),Z1589,Z1589⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3707,(R Z7764 u92 92),Z308⟩,⟨(R Z1145 u94 94),Z4827,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z1828 107),(R (R Z5291 u38 38) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2793 56),Z6794,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1229,(R (R (R Z4944 u38 38) u84 84) u102 102),Z1229,Z1229⟩,⟨(R u112 Z2084 112),(R (R Z5481 u38 38) u102 102),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R Z2998 u124 124),(R Z6996 u92 92),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z724,Z4318,Z724,Z724⟩,⟨Z1403,(R Z5059 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z5671,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3238,Z7410,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z162,Z3521,(R (R Z7653 u30 30) u94 94),Z162⟩,⟨Z1009,(R Z4754 u78 78),Z1009,Z1009⟩,⟨Z1610,Z5210,Z1610,Z1610⟩,⟨(R u113 Z2613 113),(R (R Z6458 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z3773,(R (R Z7784 u30 30) u94 94),Z340⟩,⟨Z1161,Z4857,Z1161,Z1161⟩,⟨Z1870,(R (R (R Z5344 u38 38) u84 84) u102 102),Z1870,Z1870⟩,⟨(R u56 Z2842 56),Z6828,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z505,Z4116,Z505,Z505⟩,⟨Z1281,Z4967,Z1281,Z1281⟩,⟨Z2199,Z5531,Z2199,Z2199⟩,⟨(R u60 Z3074 60),Z7074,(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩,⟨⟨(R u16 Z785 16),Z4416,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u60 Z1423 60),(R (R (R (R Z5080 u38 38) u78 78) u84 84) u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z5726 u38 38) u102 102),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨(R u56 Z3266 56),(R Z7452 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 (R u56 Z3275 56) 60),(R (R Z7457 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R (R u16 Z802 16) u48 48),Z4430,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R u60 Z1428 60),(R Z5090 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5753 u38 38) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z167,Z3545,(R (R Z7658 u30 30) u94 94),Z167⟩,⟨Z1057,(R (R (R Z4760 u38 38) u78 78) u102 102),Z1057,Z1057⟩,⟨Z1615,Z5215,Z1615,Z1615⟩,⟨Z2628,(R (R (R Z6534 u30 30) u92 92) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z345,Z3828,(R (R Z7791 u30 30) u94 94),Z345⟩,⟨Z1166,Z4867,Z1166,Z1166⟩,⟨Z1878,(R (R (R Z5355 u38 38) u84 84) u102 102),Z1878,Z1878⟩,⟨(R u56 Z2847 56),(R Z6843 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4130 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1292,Z4972,Z1292,Z1292⟩,⟨Z2205,Z5541,Z2205,Z2205⟩,⟨Z3105,Z7092,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z7518,(R u65 Z32 65)⟩,⟨Z908,Z4548,Z908,Z908⟩,⟨Z1506,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2506 113),Z5816,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3579,(R (R Z7697 u30 30) u94 94),(R u1 Z213 1)⟩,⟨Z1094,(R Z4785 u84 84),Z1094,Z1094⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5245,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2700 49),Z6618,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3874,Z7845,(R u16 Z362 16)⟩,⟨Z1188,(R Z4910 u78 78),Z1188,Z1188⟩,⟨(R Z1939 u102 102),(R Z5389 u84 84),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2902 49),Z6875,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,(R Z4184 u78 78),Z559,Z559⟩,⟨Z1323,Z5000,Z1323,Z1323⟩,⟨(R u107 Z2234 107),(R (R Z5590 u38 38) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3153,(R (R Z7143 u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,Z7558,(R u65 Z66 65)⟩,⟨Z962,(R (R Z4624 u38 38) u102 102),Z962,Z962⟩,⟨Z1578,(R Z5150 u78 78),Z1578,Z1578⟩,⟨(R u49 Z2525 49),Z6102,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3639,(R Z7744 u92 92),(R Z270 u38 38)⟩,⟨Z1125,Z4812,Z1125,Z1125⟩,⟨(R Z1779 u102 102),Z5268,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2769,(R (R Z6755 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z392,(R Z3986 u84 84),Z392,Z392⟩,⟨(R u56 Z1208 56),(R (R Z4929 u38 38) u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2043 u111 111),Z5443,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2979,Z6956,Z2979,Z2979⟩⟩,⟨⟨(R u45 Z622 45),(R Z4258 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1361,Z5028,Z1361,Z1361⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z5630 u38 38) u102 102),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R Z3206 u94 94),(R (R Z7262 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R (R Z7604 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z998,Z4738,Z998,Z998⟩,⟨Z1599,(R Z5195 u84 84),Z1599,Z1599⟩,⟨(R u113 Z2558 113),Z6334,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z323,Z3716,(R (R Z7772 u30 30) u94 94),Z323⟩,⟨Z1150,Z4837,Z1150,Z1150⟩,⟨Z1847,(R Z5329 u84 84),Z1847,Z1847⟩,⟨Z2827,Z6801,Z2827,Z2827⟩⟩,⟨⟨Z471,Z4048,Z471,Z471⟩,⟨(R (R Z1250 u84 84) u120 120),Z4952,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5509,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7004 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z767,(R (R Z4338 u38 38) u102 102),Z767,Z767⟩,⟨(R Z1410 u92 92),(R (R (R Z5065 u38 38) u78 78) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5686 u38 38) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,(R (R Z7425 u30 30) u94 94),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u112 Z3293 112),Z7463,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4474,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u60 Z1432 60),(R Z5102 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z5766 u38 38) u102 102),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z178,Z3555,Z7672,Z178⟩,⟨Z1067,(R Z4768 u84 84),Z1067,Z1067⟩,⟨Z1620,Z5222,Z1620,Z1620⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6554 u92 92),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z350,Z3833,(R (R Z7796 u30 30) u94 94),Z350⟩,⟨Z1176,(R (R Z4876 u38 38) u102 102),Z1176,Z1176⟩,⟨Z1882,(R Z5363 u84 84),Z1882,Z1882⟩,⟨(R u56 Z2851 56),(R (R Z6849 u30 30) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4144 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨(R u43 Z2212 43),Z5550,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),(R Z7108 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R Z7527 u92 92),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R (R Z4559 u38 38) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1513 u94 94),(R Z5127 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z5826 u38 38) u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R (R Z7703 u30 30) u94 94),(R u65 Z227 65)⟩,⟨Z1099,(R Z4789 u84 84),Z1099,Z1099⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5249,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2714 113),Z6678,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3878,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1192,(R Z4914 u78 78),Z1192,Z1192⟩,⟨Z2017,(R (R (R Z5396 u38 38) u84 84) u102 102),Z2017,Z2017⟩,⟨(R u113 Z2928 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4206,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1330 u30 30),(R (R Z5004 u38 38) u102 102),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z5600 u38 38) u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3180 u30 30),(R (R Z7218 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z7573,(R u65 Z70 65)⟩,⟨(R Z984 u84 84),(R (R Z4644 u38 38) u102 102),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1582,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1582,Z1582⟩,⟨(R u49 Z2530 49),Z6178,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,(R Z7754 u92 92),(R Z294 u78 78)⟩,⟨Z1133,Z4816,Z1133,Z1133⟩,⟨Z1784,Z5275,Z1784,Z1784⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6784 u30 30) u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4000,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1214 56),Z4936,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2048 u111 111),(R (R Z5456 u38 38) u102 102),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2991,Z6967,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z659 109),(R Z4272 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1381,(R (R Z5035 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u45 Z2299 45),(R (R Z5655 u38 38) u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3210 u94 94),Z7286,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R Z7646 u92 92),(R u65 Z130 65)⟩,⟨Z1002,Z4742,Z1002,Z1002⟩,⟨Z1603,(R Z5199 u84 84),Z1603,Z1603⟩,⟨(R u49 Z2588 49),(R Z6362 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z330,Z3735,(R (R Z7776 u30 30) u94 94),Z330⟩,⟨Z1154,(R (R Z4841 u38 38) u102 102),Z1154,Z1154⟩,⟨Z1856,(R Z5334 u84 84),Z1856,Z1856⟩,⟨Z2833,Z6806,Z2833,Z2833⟩⟩,⟨⟨Z480,Z4076,Z480,Z480⟩,⟨Z1254,Z4956,Z1254,Z1254⟩,⟨Z2155,Z5519,Z2155,Z2155⟩,⟨(R u107 Z3045 107),(R (R Z7008 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4370,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1415,(R Z5072 u78 78),Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R (R Z5709 u38 38) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3258 u111 111),Z7440,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3312 u120 120) u124 124),Z7481,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4508,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1487 u30 30),(R Z5106 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u49 Z2490 49),Z5777,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z3566,Z7678,Z189⟩,⟨Z1072,Z4772,Z1072,Z1072⟩,⟨Z1625,(R (R Z5227 u38 38) u102 102),Z1625,Z1625⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6578 u30 30) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z354,Z3860,Z7808,Z354⟩,⟨Z1180,Z4887,Z1180,Z1180⟩,⟨Z1886,(R Z5371 u84 84),Z1886,Z1886⟩,⟨(R u56 Z2857 56),(R (R Z6853 u30 30) u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4156 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1309,Z4989,Z1309,Z1309⟩,⟨(R u43 Z2224 43),(R (R Z5560 u38 38) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3137 109),(R Z7129 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R (R Z7534 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z934,Z4582,Z934,Z934⟩,⟨(R Z1517 u94 94),(R Z5137 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2514 113),Z5962,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R (R (R Z7734 u30 30) u92 92) u94 94),(R u65 Z237 65)⟩,⟨Z1107,(R Z4798 u84 84),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5257,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2725 113),Z6713,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3882,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1196,(R Z4921 u84 84),Z1196,Z1196⟩,⟨Z2025,(R Z5417 u84 84),Z2025,Z2025⟩,⟨(R u60 Z2949 60),Z6934,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z593,(R (R Z4223 u38 38) u102 102),Z593,Z593⟩,⟨Z1343,Z5011,Z1343,Z1343⟩,⟨(R u43 Z2246 43),(R (R Z5609 u38 38) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3184 u30 30),(R (R (R Z7248 u30 30) u92 92) u94 94),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R Z7596 u92 92),(R u1 Z89 1)⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨Z1586,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1586,Z1586⟩,⟨(R u113 Z2550 113),Z6202,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3683,(R Z7761 u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1142 u94 94),Z4824,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1818 107),(R (R Z5285 u38 38) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2787,Z6790,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,⟨(R u56 Z1220 56),(R Z4941 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2068 56),(R (R Z5465 u38 38) u102 102),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2995 u124 124),Z6979,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4286 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1385,Z5056,Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R (R Z5664 u38 38) u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3235,(R Z7401 u92 92),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z159,Z3512,(R Z7650 u92 92),Z159⟩,⟨Z1006,(R Z4751 u78 78),Z1006,Z1006⟩,⟨Z1607,(R Z5206 u84 84),Z1607,Z1607⟩,⟨(R u113 Z2604 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z3765,(R (R Z7781 u30 30) u94 94),Z334⟩,⟨Z1158,Z4850,Z1158,Z1158⟩,⟨Z1863,(R Z5341 u84 84),Z1863,Z1863⟩,⟨(R Z2837 u120 120),(R (R Z6820 u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z499,(R (R Z4092 u38 38) u102 102),Z499,Z499⟩,⟨Z1276,Z4960,Z1276,Z1276⟩,⟨Z2178,(R (R Z5524 u38 38) u102 102),Z2178,Z2178⟩,⟨(R u60 Z3067 60),Z7068,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4392 u38 38) u102 102),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u60 Z1420 60),(R (R Z5077 u78 78) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),Z5716,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3263 u111 111),(R Z7449 u92 92),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R Z7502 u92 92),(R u65 Z28 65)⟩,⟨Z904,Z4516,Z904,Z904⟩,⟨(R Z1491 u30 30),(R Z5113 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2496 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3574,Z7682,(R Z193 u84 84)⟩,⟨Z1089,(R (R Z4776 u38 38) u102 102),Z1089,Z1089⟩,⟨(R u16 Z1642 16),Z5236,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2681,(R (R Z6590 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),Z3864,Z7833,(R u16 Z358 16)⟩,⟨Z1184,(R Z4906 u78 78),Z1184,Z1184⟩,⟨Z1890,(R Z5376 u84 84),Z1890,Z1890⟩,⟨(R u56 Z2861 56),Z6857,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1316,Z4993,Z1316,Z1316⟩,⟨(R u107 Z2229 107),Z5571,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),(R (R Z7138 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,(R (R Z7538 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z957,(R (R Z4592 u38 38) u102 102),Z957,Z957⟩,⟨Z1574,(R Z5142 u78 78),Z1574,Z1574⟩,⟨(R u113 Z2518 113),Z6010,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3620,(R (R (R Z7738 u30 30) u92 92) u94 94),Z261⟩,⟨(R Z1119 u30 30),Z4802,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z1756 u38 38),Z5261,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u56 Z2736 56),Z6726,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z385,Z3886,Z385,Z385⟩,⟨Z1201,Z4925,Z1201,Z1201⟩,⟨Z2032,Z5432,Z2032,Z2032⟩,⟨(R u60 Z2960 60),Z6943,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z615 u92 92),Z4246,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5015,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5616,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3195,(R (R Z7257 u30 30) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,(R (R Z7600 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z994,Z4734,Z994,Z994⟩,⟨Z1590,(R Z5176 u78 78),Z1590,Z1590⟩,⟨(R u113 Z2554 113),Z6306,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3708,(R Z7767 u92 92),Z309⟩,⟨(R Z1146 u94 94),Z4828,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1833,Z5301,Z1833,Z1833⟩,⟨(R u56 Z2795 56),Z6795,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1230,(R Z4945 u84 84),Z1230,Z1230⟩,⟨(R u112 Z2093 112),(R (R Z5482 u38 38) u102 102),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2999,(R Z6999 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z729 16),Z4322,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1404,(R Z5060 u78 78),Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R (R Z5672 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3239,Z7411,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z163,Z3524,(R (R Z7654 u30 30) u94 94),Z163⟩,⟨Z1014,(R Z4755 u78 78),Z1014,Z1014⟩,⟨Z1611,Z5211,Z1611,Z1611⟩,⟨(R u113 Z2614 113),Z6478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3774,(R (R Z7787 u30 30) u94 94),Z341⟩,⟨Z1162,Z4858,Z1162,Z1162⟩,⟨Z1873,(R Z5345 u84 84),Z1873,Z1873⟩,⟨(R u56 Z2843 56),(R Z6829 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4120,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1283,Z4968,Z1283,Z1283⟩,⟨Z2201,Z5532,Z2201,Z2201⟩,⟨(R u60 Z3075 60),Z7081,(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨(R u16 Z788 16),Z4418,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1424,(R (R Z5082 u78 78) u84 84),Z1424,Z1424⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z5730 u38 38) u102 102),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3268,(R (R Z7453 u30 30) u94 94),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3277 60),(R (R Z7458 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1429 60),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u112 Z2475 112),Z5760,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z172,Z3546,(R (R Z7659 u30 30) u94 94),Z172⟩,⟨Z1063,(R Z4761 u78 78),Z1063,Z1063⟩,⟨Z1616,Z5216,Z1616,Z1616⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z6535 u30 30) u92 92) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z346,Z3829,(R (R Z7792 u30 30) u94 94),Z346⟩,⟨Z1167,(R (R Z4868 u38 38) u102 102),Z1167,Z1167⟩,⟨Z1879,(R Z5357 u84 84),Z1879,Z1879⟩,⟨(R u56 Z2848 56),(R Z6844 u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z512,(R Z4132 u78 78),Z512,Z512⟩,⟨Z1293,Z4977,Z1293,Z1293⟩,⟨Z2206,(R (R Z5543 u38 38) u102 102),Z2206,Z2206⟩,⟨(R u45 Z3108 45),Z7094,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R (R Z7522 u30 30) u92 92) u94 94),(R u65 Z34 65)⟩,⟨Z926,Z4552,Z926,Z926⟩,⟨Z1507,(R Z5121 u78 78),Z1507,Z1507⟩,⟨(R u113 Z2507 113),(R (R Z5817 u38 38) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R (R Z7700 u30 30) u94 94),(R u65 Z221 65)⟩,⟨Z1095,(R Z4786 u84 84),Z1095,Z1095⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5246,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3875,Z7847,(R u16 Z364 16)⟩,⟨Z1189,(R Z4911 u78 78),Z1189,Z1189⟩,⟨Z1996,(R (R (R Z5390 u38 38) u84 84) u102 102),Z1996,Z1996⟩,⟨Z2916,Z6877,Z2916,Z2916⟩⟩,⟨⟨Z565,(R Z4186 u78 78),Z565,Z565⟩,⟨Z1327,Z5001,Z1327,Z1327⟩,⟨(R u107 Z2238 107),Z5596,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3158,Z7172,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,Z7562,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4626 u38 38) u102 102),Z979,Z979⟩,⟨Z1579,(R Z5151 u78 78),Z1579,Z1579⟩,⟨(R u49 Z2526 49),(R (R Z6134 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3641,(R Z7745 u92 92),(R Z272 u38 38)⟩,⟨Z1127,Z4813,Z1127,Z1127⟩,⟨(R Z1780 u102 102),(R (R Z5269 u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2778,Z6760,Z2778,Z2778⟩⟩,⟨⟨Z395,Z3990,Z395,Z395⟩,⟨Z1209,Z4930,Z1209,Z1209⟩,⟨(R Z2044 u111 111),Z5444,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2982,Z6959,Z2982,Z2982⟩⟩,⟨⟨(R u45 Z628 45),(R Z4262 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1362,(R (R Z5029 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u107 Z2277 107),(R (R Z5631 u38 38) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3207 u94 94),(R (R Z7263 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7609,(R u65 Z126 65)⟩,⟨Z999,Z4739,Z999,Z999⟩,⟨Z1600,(R Z5196 u84 84),Z1600,Z1600⟩,⟨Z2575,Z6338,Z2575,Z2575⟩⟩,⟨⟨Z325,Z3718,(R (R Z7773 u30 30) u94 94),Z325⟩,⟨Z1151,Z4838,Z1151,Z1151⟩,⟨Z1849,(R Z5330 u84 84),Z1849,Z1849⟩,⟨Z2828,Z6802,Z2828,Z2828⟩⟩,⟨⟨Z472,(R Z4052 u78 78),Z472,Z472⟩,⟨(R Z1251 u120 120),Z4953,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5510,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R (R Z7005 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4340 u38 38) u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1411 u92 92),(R Z5066 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),Z5691,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3250,Z7429,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,Z7474,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1433 60),(R Z5103 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R Z5767 u38 38) u102 102),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z182,Z3557,Z7673,Z182⟩,⟨Z1068,Z4769,Z1068,Z1068⟩,⟨Z1621,Z5223,Z1621,Z1621⟩,⟨(R u56 Z2647 56),(R Z6558 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z351,Z3854,Z7797,Z351⟩,⟨Z1177,(R (R Z4877 u38 38) u102 102),Z1177,Z1177⟩,⟨Z1883,(R Z5364 u84 84),Z1883,Z1883⟩,⟨(R u56 Z2852 56),(R (R Z6850 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4146 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1305,Z4981,Z1305,Z1305⟩,⟨(R u43 Z2213 43),(R (R Z5551 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3124 45),(R (R Z7109 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R Z7530 u92 92),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R (R Z4560 u38 38) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1514 u94 94),(R Z5128 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z5827 u38 38) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3606,(R (R Z7704 u30 30) u94 94),(R u65 Z231 65)⟩,⟨Z1101,(R Z4790 u84 84),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5250 u38 38) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2718 113),Z6685,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3879,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1193,(R Z4915 u78 78),Z1193,Z1193⟩,⟨Z2018,(R Z5401 u84 84),Z2018,Z2018⟩,⟨(R u113 Z2937 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,Z4208,Z579,Z579⟩,⟨(R Z1333 u30 30),Z5005,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2242,Z5606,Z2242,Z2242⟩,⟨(R Z3181 u30 30),(R (R Z7229 u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7574,(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R (R Z4646 u38 38) u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1583,(R Z5159 u78 78),Z1583,Z1583⟩,⟨(R u49 Z2531 49),Z6190,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3658,(R Z7755 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1134,Z4817,Z1134,Z1134⟩,⟨(R u43 Z1789 43),Z5276,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6785,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4006,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1216 56),(R Z4938 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2049,Z5457,Z2049,Z2049⟩,⟨Z2992,(R (R Z6973 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z660 109),(R Z4274 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1382,Z5040,Z1382,Z1382⟩,⟨(R u45 Z2300 45),Z5661,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z7288,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3501,(R Z7647 u92 92),Z139⟩,⟨Z1003,(R (R Z4743 u38 38) u102 102),Z1003,Z1003⟩,⟨Z1604,(R (R (R Z5200 u38 38) u84 84) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2591 49),(R (R Z6366 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z3739,(R (R Z7777 u30 30) u94 94),Z331⟩,⟨Z1155,Z4847,Z1155,Z1155⟩,⟨Z1858,(R Z5338 u84 84),Z1858,Z1858⟩,⟨(R Z2834 u120 120),(R (R Z6809 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,⟨Z1255,Z4957,Z1255,Z1255⟩,⟨Z2175,Z5520,Z2175,Z2175⟩,⟨(R Z3047 u124 124),Z7013,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z776 u111 111),Z4374,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1416,(R (R Z5074 u78 78) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2327 109),Z5710,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3260 u111 111),(R (R (R Z7444 u30 30) u92 92) u94 94),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,Z7482,(R u65 Z25 65)⟩,⟨Z883,Z4510,Z883,Z883⟩,⟨(R Z1488 u30 30),(R (R (R Z5107 u38 38) u78 78) u102 102),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u49 Z2492 49),Z5778,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3569,Z7679,(R Z190 u84 84)⟩,⟨Z1076,Z4773,Z1076,Z1076⟩,⟨(R u16 Z1631 16),Z5233,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6582 u30 30) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z355 16),Z3861,Z7816,(R u16 Z355 16)⟩,⟨Z1181,Z4903,Z1181,Z1181⟩,⟨Z1887,(R Z5372 u84 84),Z1887,Z1887⟩,⟨(R u56 Z2858 56),(R (R Z6854 u30 30) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4157 u38 38) u78 78) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1310,Z4990,Z1310,Z1310⟩,⟨(R u43 Z2225 43),(R (R Z5564 u38 38) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3139 109),(R Z7132 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R (R Z7535 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨Z1518,(R Z5138 u78 78),Z1518,Z1518⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R (R (R Z7735 u30 30) u92 92) u94 94),(R u65 Z239 65)⟩,⟨Z1108,Z4799,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5258,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨Z1197,Z4922,Z1197,Z1197⟩,⟨Z2026,Z5421,Z2026,Z2026⟩,⟨(R u60 Z2950 60),(R (R Z6937 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4224 u38 38) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1353,Z5012,Z1353,Z1353⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5610,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3185,(R Z7253 u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,(R (R Z7597 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z991,Z4730,Z991,Z991⟩,⟨Z1587,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2551 113),Z6206,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3684,(R Z7762 u92 92),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1143 u94 94),Z4825,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1819 107),(R (R Z5286 u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2790 56),Z6792,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4016,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1221 56),(R Z4942 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u112 Z2080 112),Z5472,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z2996 u124 124),(R (R Z6983 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4308 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1397,(R (R Z5057 u78 78) u84 84),Z1397,Z1397⟩,⟨(R u45 Z2309 45),Z5665,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3236,(R (R Z7402 u30 30) u94 94),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z160,Z3517,(R Z7651 u92 92),Z160⟩,⟨Z1007,(R (R Z4752 u78 78) u84 84),Z1007,Z1007⟩,⟨Z1608,(R Z5207 u84 84),Z1608,Z1608⟩,⟨(R u113 Z2605 113),Z6450,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3767,(R (R Z7782 u30 30) u94 94),Z335⟩,⟨Z1159,(R (R Z4851 u38 38) u102 102),Z1159,Z1159⟩,⟨Z1867,(R Z5342 u84 84),Z1867,Z1867⟩,⟨(R Z2838 u120 120),Z6821,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z500,Z4096,Z500,Z500⟩,⟨Z1278,Z4965,Z1278,Z1278⟩,⟨Z2179,Z5525,Z2179,Z2179⟩,⟨(R u60 Z3070 60),(R Z7072 u92 92),(R u60 Z3070 60),(R u60 Z3070 60)⟩⟩,⟨⟨(R u16 Z782 16),Z4400,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1421,(R (R Z5078 u78 78) u84 84),Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z5723,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3264,(R Z7450 u92 92),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R (R Z7503 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z905,Z4518,Z905,Z905⟩,⟨Z1492,(R Z5114 u78 78),Z1492,Z1492⟩,⟨(R u49 Z2499 49),(R (R Z5794 u38 38) u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z7686,(R u1 Z195 1)⟩,⟨Z1090,Z4777,Z1090,Z1090⟩,⟨(R u16 Z1645 16),Z5237,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2688 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z3866,Z7834,Z359⟩,⟨Z1185,(R Z4907 u78 78),Z1185,Z1185⟩,⟨(R Z1913 u38 38),(R Z5380 u84 84),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u56 Z2864 56),Z6858,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4164 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1317,(R (R Z4994 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u107 Z2230 107),Z5576,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3147 109),(R (R Z7140 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,Z7552,(R u65 Z63 65)⟩,⟨Z958,Z4600,Z958,Z958⟩,⟨Z1575,(R Z5146 u78 78),Z1575,Z1575⟩,⟨(R u113 Z2519 113),Z6018,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z264,Z3632,(R (R (R Z7739 u30 30) u92 92) u94 94),Z264⟩,⟨(R Z1121 u30 30),Z4803,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1771,Z5262,Z1771,Z1771⟩,⟨(R u56 Z2745 56),Z6736,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z386,Z3976,Z386,Z386⟩,⟨(R u56 Z1205 56),Z4926,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2035,(R (R Z5435 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u60 Z2962 60),(R (R Z6950 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4248,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1358 u94 94),Z5019,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z5617 u38 38) u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3198,(R (R Z7258 u30 30) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R (R Z7601 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z995,(R Z4735 u84 84),Z995,Z995⟩,⟨Z1591,(R Z5177 u78 78),Z1591,Z1591⟩,⟨(R u113 Z2555 113),(R Z6310 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z310,Z3710,(R Z7768 u92 92),Z310⟩,⟨(R Z1147 u94 94),Z4829,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1837,Z5312,Z1837,Z1837⟩,⟨(R u56 Z2796 56),(R Z6796 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1235,(R Z4946 u84 84),Z1235,Z1235⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R Z5486 u38 38) u102 102),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7001 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u16 Z732 16),Z4326,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1407 u92 92),(R Z5061 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z5678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3241,(R (R Z7414 u30 30) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z164,Z3525,(R (R Z7655 u30 30) u94 94),Z164⟩,⟨Z1042,(R Z4756 u78 78),Z1042,Z1042⟩,⟨Z1612,Z5212,Z1612,Z1612⟩,⟨(R u113 Z2616 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z342,Z3813,(R (R Z7788 u30 30) u94 94),Z342⟩,⟨Z1163,(R (R Z4860 u38 38) u102 102),Z1163,Z1163⟩,⟨Z1874,(R Z5350 u84 84),Z1874,Z1874⟩,⟨(R u56 Z2844 56),(R (R Z6830 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4124 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1284,Z4969,Z1284,Z1284⟩,⟨Z2202,(R (R Z5534 u38 38) u102 102),Z2202,Z2202⟩,⟨(R u60 Z3076 60),Z7083,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4420,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1425,(R (R Z5086 u78 78) u84 84),Z1425,Z1425⟩,⟨(R u109 Z2361 109),(R (R Z5731 u38 38) u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 (R u56 Z3269 56) 60),(R (R Z7454 u30 30) u94 94),(R u60 (R u56 Z3269 56) 60),(R u60 (R u56 Z3269 56) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3279 56),(R (R Z7459 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1430,(R Z5096 u78 78),Z1430,Z1430⟩,⟨(R u112 Z2478 112),(R (R Z5761 u38 38) u102 102),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z174,Z3547,Z7663,Z174⟩,⟨Z1064,(R Z4766 u78 78),Z1064,Z1064⟩,⟨Z1617,Z5220,Z1617,Z1617⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6538 u92 92),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z347,Z3830,(R (R Z7793 u30 30) u94 94),Z347⟩,⟨Z1173,Z4874,Z1173,Z1173⟩,⟨Z1880,(R Z5361 u84 84),Z1880,Z1880⟩,⟨(R u56 Z2849 56),(R Z6847 u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4138 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1301,Z4978,Z1301,Z1301⟩,⟨(R u43 Z2210 43),Z5544,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3111 45),Z7095,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R Z7523 u92 92),Z35⟩,⟨Z927,(R (R Z4557 u38 38) u102 102),Z927,Z927⟩,⟨Z1509,(R Z5125 u78 78),Z1509,Z1509⟩,⟨(R u113 Z2508 113),(R (R Z5821 u38 38) u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,(R (R Z7701 u30 30) u94 94),(R u65 Z225 65)⟩,⟨Z1096,(R Z4787 u84 84),Z1096,Z1096⟩,⟨(R (R Z1675 u80 80) u94 94),Z5247,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2712 113),Z6674,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,Z3876,Z7848,Z365⟩,⟨Z1190,(R Z4912 u78 78),Z1190,Z1190⟩,⟨Z2006,(R (R (R Z5391 u38 38) u84 84) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2921 113),Z6882,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4188 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1328 u30 30),Z5002,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2239 107),Z5597,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3169,(R (R Z7193 u30 30) u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,Z7565,(R u65 Z68 65)⟩,⟨Z980,(R (R Z4628 u38 38) u102 102),Z980,Z980⟩,⟨Z1580,(R Z5155 u78 78),Z1580,Z1580⟩,⟨(R u49 Z2528 49),Z6158,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z3653,(R Z7746 u92 92),Z276⟩,⟨Z1128,Z4814,Z1128,Z1128⟩,⟨Z1781,Z5270,Z1781,Z1781⟩,⟨(R (R Z2781 u102 102) u120 120),Z6779,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z398,Z3992,Z398,Z398⟩,⟨(R u56 Z1210 56),Z4931,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2046 u111 111),(R (R Z5446 u38 38) u102 102),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2989,(R Z6961 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u45 Z634 45),(R Z4268 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1365,(R (R Z5030 u38 38) u102 102),Z1365,Z1365⟩,⟨(R u45 Z2297 45),Z5652,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3208 u94 94),(R (R Z7264 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7631,(R u65 Z127 65)⟩,⟨Z1000,Z4740,Z1000,Z1000⟩,⟨Z1601,(R Z5197 u84 84),Z1601,Z1601⟩,⟨(R u49 Z2576 49),Z6354,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3719,(R (R Z7774 u30 30) u94 94),Z328⟩,⟨Z1152,Z4839,Z1152,Z1152⟩,⟨Z1850,(R Z5331 u84 84),Z1850,Z1850⟩,⟨Z2830,Z6803,Z2830,Z2830⟩⟩,⟨⟨Z475,(R Z4060 u84 84),Z475,Z475⟩,⟨(R (R Z1252 u84 84) u120 120),Z4954,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5511,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7006 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4366,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1412,(R Z5067 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5707,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3252,Z7430,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3300 112),Z7479,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4480,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1466,(R Z5104 u78 78),Z1466,Z1466⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z5772,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z185,Z3560,Z7674,Z185⟩,⟨Z1070,Z4770,Z1070,Z1070⟩,⟨Z1622,Z5224,Z1622,Z1622⟩,⟨(R u60 Z2648 60),(R (R Z6570 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z352,Z3858,Z7798,Z352⟩,⟨Z1178,(R (R Z4881 u38 38) u102 102),Z1178,Z1178⟩,⟨Z1884,(R (R (R Z5365 u38 38) u84 84) u102 102),Z1884,Z1884⟩,⟨(R u56 Z2853 56),(R (R Z6851 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4148 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1306,Z4982,Z1306,Z1306⟩,⟨(R u43 Z2214 43),Z5557,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3125 45),Z7115,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R (R Z7531 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),Z4562,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1515 u94 94),(R (R (R Z5130 u38 38) u78 78) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z5837 u38 38) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7728,(R u65 Z232 65)⟩,⟨Z1102,(R (R (R Z4791 u38 38) u84 84) u102 102),Z1102,Z1102⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5251,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2719 113),Z6690,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3880,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1194,(R Z4919 u78 78),Z1194,Z1194⟩,⟨Z2020,(R Z5402 u84 84),Z2020,Z2020⟩,⟨Z2942,Z6916,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z582 16),Z4214,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1341,Z5006,Z1341,Z1341⟩,⟨(R u43 Z2244 43),Z5607,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3182 u30 30),(R (R Z7239 u30 30) u94 94),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R (R Z7579 u30 30) u94 94),Z87⟩,⟨(R Z986 u84 84),(R (R Z4648 u38 38) u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1584,(R Z5163 u78 78),Z1584,Z1584⟩,⟨(R u49 Z2532 49),(R Z6194 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3665,(R Z7759 u92 92),(R Z296 u102 102)⟩,⟨Z1137,(R (R Z4818 u38 38) u102 102),Z1137,Z1137⟩,⟨(R u43 Z1792 43),(R (R Z5277 u38 38) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2785 u102 102),Z6786,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z404 u80 80),Z4008,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1217 56),(R Z4939 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2055 56),Z5463,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2993 u124 124),Z6977,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4278 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1383,Z5041,Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z5662,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3232,Z7291,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z141,Z3505,(R Z7648 u92 92),Z141⟩,⟨Z1004,Z4749,Z1004,Z1004⟩,⟨Z1605,(R Z5201 u84 84),Z1605,Z1605⟩,⟨(R u113 Z2602 113),Z6382,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3756,(R (R Z7778 u30 30) u94 94),Z332⟩,⟨Z1156,Z4848,Z1156,Z1156⟩,⟨Z1860,(R Z5339 u84 84),Z1860,Z1860⟩,⟨(R Z2835 u120 120),Z6810,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,⟨Z1258,(R (R Z4958 u38 38) u102 102),Z1258,Z1258⟩,⟨Z2176,Z5521,Z2176,Z2176⟩,⟨(R u60 Z3063 60),Z7029,(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4378,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u60 Z1417 60),(R (R Z5075 u78 78) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5711,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3261 u111 111),(R Z7445 u92 92),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,Z7487,(R u65 Z26 65)⟩,⟨Z894,Z4512,Z894,Z894⟩,⟨(R Z1489 u30 30),(R Z5108 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2493 49),Z5788,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3570,Z7680,(R Z191 u84 84)⟩,⟨Z1082,Z4774,Z1082,Z1082⟩,⟨(R u16 Z1633 16),Z5234,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6586 u30 30) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z356,Z3862,Z7817,Z356⟩,⟨Z1182,(R Z4904 u78 78),Z1182,Z1182⟩,⟨Z1888,(R (R (R Z5374 u38 38) u84 84) u102 102),Z1888,Z1888⟩,⟨(R u56 Z2859 56),(R (R Z6855 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1311,Z4991,Z1311,Z1311⟩,⟨(R u107 Z2226 107),(R (R Z5565 u38 38) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3141 109),(R Z7136 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R (R Z7536 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z941,Z4586,Z941,Z941⟩,⟨Z1572,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R Z5990 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3617,(R (R (R Z7736 u30 30) u92 92) u94 94),Z244⟩,⟨Z1111,Z4800,Z1111,Z1111⟩,⟨Z1731,Z5259,Z1731,Z1731⟩,⟨Z2731,(R (R Z6722 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z382,Z3884,Z382,Z382⟩,⟨Z1198,Z4923,Z1198,Z1198⟩,⟨Z2028,(R (R Z5423 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u60 Z2958 60),Z6939,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4226,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5013 u38 38) u102 102),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2251 43),Z5611,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3186,(R Z7255 u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R (R Z7598 u30 30) u94 94),(R u1 Z100 1)⟩,⟨Z992,Z4732,Z992,Z992⟩,⟨Z1588,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2552 113),Z6214,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3686,(R Z7763 u92 92),Z300⟩,⟨Z1144,Z4826,Z1144,Z1144⟩,⟨(R u107 Z1827 107),(R (R Z5290 u38 38) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2792 56),Z6793,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1222,(R Z4943 u84 84),Z1222,Z1222⟩,⟨Z2082,(R (R Z5473 u38 38) u102 102),Z2082,Z2082⟩,⟨Z2997,(R (R (R Z6992 u30 30) u92 92) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R Z696 u30 30),(R Z4312 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1400,(R Z5058 u78 78),Z1400,Z1400⟩,⟨(R u45 Z2311 45),Z5670,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3237,Z7406,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z161,Z3519,(R (R Z7652 u30 30) u94 94),Z161⟩,⟨Z1008,(R Z4753 u78 78),Z1008,Z1008⟩,⟨Z1609,Z5209,Z1609,Z1609⟩,⟨(R u113 Z2612 113),(R Z6454 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z336,Z3769,(R (R Z7783 u30 30) u94 94),Z336⟩,⟨Z1160,Z4852,Z1160,Z1160⟩,⟨Z1869,(R Z5343 u84 84),Z1869,Z1869⟩,⟨(R u56 Z2841 56),Z6824,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z501,Z4100,Z501,Z501⟩,⟨Z1279,Z4966,Z1279,Z1279⟩,⟨Z2195,Z5530,Z2195,Z2195⟩,⟨(R u60 Z3073 60),(R (R Z7073 u30 30) u94 94),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4414,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u60 Z1422 60),(R (R Z5079 u78 78) u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2339 45),(R (R Z5725 u38 38) u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u60 Z3265 60),(R Z7451 u92 92),(R u60 Z3265 60),(R u60 Z3265 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,Z7506,(R u65 Z30 65)⟩,⟨Z906,(R (R Z4524 u38 38) u102 102),Z906,Z906⟩,⟨Z1503,(R Z5116 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2502 49),(R (R Z5795 u38 38) u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3577,(R (R (R Z7688 u30 30) u92 92) u94 94),(R u1 Z200 1)⟩,⟨Z1091,Z4782,Z1091,Z1091⟩,⟨(R Z1647 u30 30),(R (R Z5239 u38 38) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u49 Z2694 49),(R (R Z6598 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z3868,Z7837,Z360⟩,⟨Z1186,(R Z4908 u78 78),Z1186,Z1186⟩,⟨(R u109 Z1930 109),(R (R (R Z5382 u38 38) u84 84) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2865 56),Z6860,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4166 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1321,Z4995,Z1321,Z1321⟩,⟨(R u107 Z2232 107),Z5586,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),(R (R Z7141 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,Z7553,(R u65 Z64 65)⟩,⟨Z959,Z4616,Z959,Z959⟩,⟨Z1576,(R Z5147 u78 78),Z1576,Z1576⟩,⟨(R u113 Z2521 113),(R (R Z6066 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3633,(R (R (R Z7740 u30 30) u92 92) u94 94),Z268⟩,⟨Z1122,(R (R Z4805 u38 38) u102 102),Z1122,Z1122⟩,⟨Z1772,Z5266,Z1772,Z1772⟩,⟨(R u56 Z2749 56),(R (R Z6739 u30 30) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z389,(R Z3978 u78 78),Z389,Z389⟩,⟨Z1206,Z4927,Z1206,Z1206⟩,⟨Z2038,Z5437,Z2038,Z2038⟩,⟨Z2965,Z6954,Z2965,Z2965⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4249,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5020,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z5625 u38 38) u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3201,(R (R Z7260 u30 30) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R (R Z7602 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z996,Z4736,Z996,Z996⟩,⟨Z1592,(R Z5192 u78 78),Z1592,Z1592⟩,⟨(R u113 Z2556 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3713,(R (R Z7769 u30 30) u94 94),Z320⟩,⟨Z1148,(R (R Z4830 u38 38) u102 102),Z1148,Z1148⟩,⟨Z1840,(R (R (R Z5319 u38 38) u84 84) u102 102),Z1840,Z1840⟩,⟨(R u56 Z2797 56),(R (R Z6797 u30 30) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1241,(R Z4950 u84 84),Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5487 u38 38) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7002 u30 30) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z750,Z4328,Z750,Z750⟩,⟨(R Z1408 u92 92),(R Z5062 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5681 u38 38) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,Z7419,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z165,Z3531,(R (R Z7656 u30 30) u94 94),Z165⟩,⟨Z1044,(R Z4757 u78 78),Z1044,Z1044⟩,⟨Z1613,Z5213,Z1613,Z1613⟩,⟨(R u113 Z2617 113),Z6522,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3823,(R (R Z7789 u30 30) u94 94),Z343⟩,⟨Z1164,Z4861,Z1164,Z1164⟩,⟨Z1875,(R Z5352 u84 84),Z1875,Z1875⟩,⟨(R u56 Z2845 56),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4126 u78 78) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1286,Z4970,Z1286,Z1286⟩,⟨Z2203,Z5535,Z2203,Z2203⟩,⟨(R u60 Z3077 60),(R (R Z7086 u30 30) u94 94),(R u60 Z3077 60),(R u60 Z3077 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4422,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u60 Z1426 60),(R (R Z5087 u78 78) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5736,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u60 Z3271 60),(R (R Z7455 u30 30) u94 94),(R u60 Z3271 60),(R u60 Z3271 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37935 ok37935)
