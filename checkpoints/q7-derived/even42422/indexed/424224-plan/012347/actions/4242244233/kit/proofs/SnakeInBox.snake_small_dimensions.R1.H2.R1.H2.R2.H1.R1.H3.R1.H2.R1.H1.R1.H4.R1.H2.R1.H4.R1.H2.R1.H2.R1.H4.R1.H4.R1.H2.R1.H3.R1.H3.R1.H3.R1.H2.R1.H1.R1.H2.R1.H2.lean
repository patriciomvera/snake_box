import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30764 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 216393) (lf 3589) (lf 3589)) (node (lf 5299825134215644166) (lf 7261747920015406) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31325522569) (lf 6696731277808648) (lf 31325522569) (lf 31325522569)) (node (lf 12673603213496360) (lf 7331291494119466) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27015844487) (lf 219513) (lf 27015844487) (lf 27015844487)) (node (lf 25681546895) (lf 14045642004552) (lf 25681546895) (lf 25681546895)) (node (lf 8389164252632206) (lf 6626088192068620) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 119505) (lf 9021519246172228) (lf 119505) (lf 119505))) (node (node (lf 4464137) (lf 17488621141116) (lf 4464137) (lf 4464137)) (node (lf 50163367) (lf 17620544847892) (lf 50163367) (lf 50163367)) (node (lf 108183) (lf 7331287736023054) (lf 108183) (lf 108183)) (lf 65922747)) (node (node (lf 40185481) (lf 47212572) (lf 40185481) (lf 40185481)) (node (lf 17062194719) (lf 15352410447934) (lf 17062194719) (lf 17062194719)) (node (lf 25475665) (lf 8315765919867940) (lf 25475665) (lf 25475665)) (lf 206089))) (node (node (node (lf 99979) (lf 212309) (lf 99979) (lf 99979)) (node (lf 15490603) (lf 33870116916) (lf 15490603) (lf 15490603)) (node (lf 8247326714725514) (lf 8386818101245960) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 9023165023965226) (lf 61707947) (lf 61707947))) (node (node (lf 37558923) (lf 37766672) (lf 37558923) (lf 37558923)) (node (lf 25146254995) (lf 15971274248200) (lf 25146254995) (lf 25146254995)) (node (lf 11828556983734288) (lf 6626912825795596) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 16271059509) (lf 9023585662327912) (lf 16271059509) (lf 16271059509))) (node (node (lf 54862473) (lf 27686640656) (lf 54862473) (lf 54862473)) (node (lf 5658706694147429402) (lf 15972892200996) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 56994457) (lf 8174064210298900) (lf 56994457) (lf 56994457)) (lf 34023008957)) (node (node (lf 7612941) (lf 17344721098780) (lf 7612941) (lf 7612941)) (node (lf 17480430476446) (lf 16799286225004) (lf 17480430476446) (lf 17480430476446)) (node (lf 118435) (lf 8317002870458404) (lf 118435) (lf 118435)) (lf 210207))) (node (node (node (lf 43324037) (lf 213345) (lf 43324037) (lf 43324037)) (node (lf 16009741) (lf 48820282) (lf 16009741) (lf 16009741)) (node (lf 28105348749) (lf 8389841758244872) (lf 28105348749) (lf 28105348749)) (node (lf 17074789935) (lf 9023440975616050) (lf 17074789935) (lf 17074789935))) (node (node (lf 27552717445) (lf 51207214) (lf 27552717445) (lf 27552717445)) (node (lf 8201194005) (lf 14525347691532) (lf 8201194005) (lf 8201194005)) (node (lf 124627) (lf 9020274779388940) (lf 124627) (lf 124627)) (lf 126583)) (node (node (lf 11422415381) (lf 21246262296) (lf 11422415381) (lf 11422415381)) (node (lf 6697975103968410) (lf 15349720840234) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114379) (lf 8175713477752852) (lf 114379) (lf 114379)) (lf 17347436095)) (node (node (lf 8141337) (lf 34132786206) (lf 8141337) (lf 8141337)) (node (lf 30791801541) (lf 5850382196022280) (lf 30791801541) (lf 30791801541)) (node (lf 26511909) (lf 9023988852385828) (lf 26511909) (lf 26511909)) (lf 203051))) (node (node (node (lf 52240007) (lf 197999) (lf 52240007) (lf 52240007)) (node (lf 14914706959) (lf 34144844876) (lf 14914706959) (lf 14914706959)) (node (lf 8318657665534092) (lf 8313701114325004) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 8953285932850350) (lf 9023167439884348) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 27821153927) (lf 83552) (lf 27821153927) (lf 27821153927)) (node (lf 64318101) (lf 14525079779342) (lf 64318101) (lf 64318101)) (node (lf 45639) (lf 5780426573490190) (lf 45639) (lf 45639)) (lf 13238136269230168)) (node (node (lf 14430743) (lf 11978407427100) (lf 14430743) (lf 14430743)) (node (lf 32799261) (lf 17620552712242) (lf 32799261) (lf 32799261)) (node (lf 32815701) (lf 7329778860313636) (lf 32815701) (lf 32815701)) (lf 131713)) (node (node (lf 85667) (lf 66649128) (lf 85667) (lf 85667)) (node (lf 8106588688450694) (lf 5992631513925640) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62771943) (lf 8176265649489958) (lf 62771943) (lf 62771943)) (lf 210235)))) (node (node (node (node (lf 4650039322884967428) (lf 215373) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31052353159) (lf 17478134054958) (lf 31052353159) (lf 31052353159)) (node (lf 8177644761352328) (lf 8315212405953544) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 120427) (lf 8597928898754602) (lf 120427) (lf 120427))) (node (node (lf 27017941637) (lf 211325) (lf 27017941637) (lf 27017941637)) (node (lf 89745) (lf 34124394592) (lf 89745) (lf 89745)) (node (lf 10892384841) (lf 8385306809617420) (lf 10892384841) (lf 10892384841)) (node (lf 30729779) (lf 9023580830489668) (lf 30729779) (lf 30729779))) (node (node (lf 10876099081) (lf 21244165136) (lf 10876099081) (lf 10876099081)) (node (lf 64843431) (lf 15347303339044) (lf 64843431) (lf 64843431)) (node (lf 126663) (lf 9020137608869902) (lf 126663) (lf 126663)) (lf 17346914925)) (node (node (lf 56963721) (lf 52465692) (lf 56963721) (lf 56963721)) (node (lf 34275686071) (lf 14527778299972) (lf 34275686071) (lf 34275686071)) (node (lf 54887) (lf 6909078220601380) (lf 54887) (lf 54887)) (lf 208141))) (node (node (node (lf 68101) (lf 221525) (lf 68101) (lf 68101)) (node (lf 31590276779) (lf 27428165686) (lf 31590276779) (lf 31590276779)) (node (lf 10891859469) (lf 8175849306094600) (lf 10891859469) (lf 10891859469)) (node (lf 32823885) (lf 9023577340828714) (lf 32823885) (lf 32823885))) (node (node (lf 44899979) (lf 42807320) (lf 44899979) (lf 44899979)) (node (lf 6556824359486610) (lf 17620541702152) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 28105874065) (lf 8597237677450252) (lf 28105874065) (lf 28105874065)) (node (lf 34021435093) (lf 9023998784497774) (lf 34021435093) (lf 34021435093))) (node (node (lf 13381139) (lf 33860679696) (lf 13381139) (lf 13381139)) (node (lf 25685227187) (lf 16797525927972) (lf 25685227187) (lf 25685227187)) (node (lf 63069) (lf 6626089265810452) (lf 63069) (lf 63069)) (lf 34560400061)) (node (node (lf 5119330265992800268) (lf 41439262) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 102083) (lf 17624990548084) (lf 102083) (lf 102083)) (node (lf 124611) (lf 8388196248887332) (lf 124611) (lf 124611)) (lf 218399))) (node (node (node (lf 51714693) (lf 220075) (lf 51714693) (lf 51714693)) (node (lf 20623907112972) (lf 27432884296) (lf 20623907112972) (lf 20623907112972)) (node (lf 31864494789) (lf 9023572777425928) (lf 31864494789) (lf 31864494789)) (node (lf 66969323) (lf 9020281221839932) (lf 66969323) (lf 66969323))) (node (node (lf 27417449604) (lf 51211318) (lf 27417449604) (lf 27417449604)) (node (lf 10844766129637396) (lf 15971275296780) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 6128983214411523140) (lf 8177086793555980) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66973427)) (node (node (lf 4974933053048890372) (lf 25004373016) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8809037429298330) (lf 14527771484202) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128723) (lf 9020275853130772) (lf 128723) (lf 128723)) (lf 6886012573489609790)) (node (node (lf 25443865) (lf 14179586563112) (lf 25443865) (lf 25443865)) (node (lf 8036082504795268) (lf 6905913366551560) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 8174478943081510) (lf 61196965) (lf 61196965)) (lf 216367))) (node (node (node (lf 70153) (lf 207215) (lf 70153) (lf 70153)) (node (lf 45962895) (lf 33876932686) (lf 45962895) (lf 45962895)) (node (lf 14919441935) (lf 5992632050796556) (lf 14919441935) (lf 14919441935)) (node (lf 67493609) (lf 9023579756747836) (lf 67493609) (lf 67493609))) (node (node (lf 23529856651) (lf 83576) (lf 23529856651) (lf 23529856651)) (node (lf 32930876053) (lf 16247764342798) (lf 32930876053) (lf 32930876053)) (node (lf 61011) (lf 6625951021549582) (lf 61011) (lf 61011)) (lf 33355379)) (node (node (lf 41759383) (lf 14177439071260) (lf 41759383) (lf 41759383)) (node (lf 33872508084) (lf 14318905892924) (lf 33872508084) (lf 33872508084)) (node (lf 32815645) (lf 6274522567693348) (lf 32815645) (lf 32815645)) (lf 17346916961)) (node (node (lf 13914661) (lf 24204830766) (lf 13914661) (lf 13914661)) (node (lf 10890807817) (lf 7329637663262728) (lf 10890807817) (lf 10890807817)) (node (lf 62770887) (lf 8319477040074790) (lf 62770887) (lf 62770887)) (lf 220475)))) (node (node (node (node (lf 83589) (lf 215375) (lf 83589) (lf 83589)) (node (lf 15829951136902) (lf 24474840116) (lf 15829951136902) (lf 15829951136902)) (node (lf 20748875) (lf 8175024672367624) (lf 20748875) (lf 20748875)) (node (lf 28087851) (lf 7331841249937450) (lf 28087851) (lf 28087851))) (node (node (lf 13764332424324) (lf 219517) (lf 13764332424324) (lf 13764332424324)) (node (lf 7933290003) (lf 15346490689544) (lf 7933290003) (lf 7933290003)) (node (lf 10892382737) (lf 6696731814679564) (lf 10892382737) (lf 10892382737)) (node (lf 8813030826419378) (lf 9023170124238928) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 38084237) (lf 23391656976) (lf 38084237) (lf 38084237)) (node (lf 93364) (lf 15349719267364) (lf 93364) (lf 93364)) (node (lf 25473621) (lf 8317824551395342) (lf 25473621) (lf 25473621)) (lf 6849983639570143292)) (node (node (lf 15481371) (lf 49180) (lf 15481371) (lf 15481371)) (node (lf 25683648159) (lf 17620557430852) (lf 25683648159) (lf 25683648159)) (node (lf 118501) (lf 8386821859342372) (lf 118501) (lf 118501)) (lf 202005))) (node (node (node (lf 18092549) (lf 217431) (lf 18092549) (lf 18092549)) (node (lf 16105366963338) (lf 47771702) (lf 16105366963338) (lf 16105366963338)) (node (lf 10891856397) (lf 8316999112361992) (lf 10891856397) (lf 10891856397)) (node (lf 66444005) (lf 8597929972496434) (lf 66444005) (lf 66444005))) (node (node (lf 72205) (lf 34332) (lf 72205) (lf 72205)) (node (lf 8527424342803602) (lf 14521858017292) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 54893257) (lf 7331287467587596) (lf 54893257) (lf 54893257)) (lf 34021419701)) (node (node (lf 47001235) (lf 14587887921168) (lf 47001235) (lf 47001235)) (node (lf 33738290867) (lf 15347303863334) (lf 33738290867) (lf 33738290867)) (node (lf 63003) (lf 6626364143719444) (lf 63003) (lf 63003)) (lf 34019326653)) (node (node (lf 16530959) (lf 25005945886) (lf 16530959) (lf 16530959)) (node (lf 5840188786643076100) (lf 5990982246471688) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28627557) (lf 8389845516341284) (lf 28627557) (lf 28627557)) (lf 197927))) (node (node (node (lf 6907426824589445) (lf 207203) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6319525391) (lf 52490312) (lf 6319525391) (lf 6319525391)) (node (lf 31867640517) (lf 6624438924614668) (lf 31867640517) (lf 31867640517)) (node (lf 62770895) (lf 9020693538703420) (lf 62770895) (lf 62770895))) (node (node (lf 10615528971) (lf 52528712) (lf 10615528971) (lf 10615528971)) (node (lf 64318131) (lf 17620542750732) (lf 64318131) (lf 64318131)) (node (lf 29181184661) (lf 8319473550413836) (lf 29181184661) (lf 29181184661)) (lf 64868023)) (node (node (lf 28628560517) (lf 28494047256) (lf 28628560517) (lf 28628560517)) (node (lf 8202775069) (lf 16383600024618) (lf 8202775069) (lf 8202775069)) (node (lf 128667) (lf 9021512803721236) (lf 128667) (lf 128667)) (lf 34291445439)) (node (node (lf 25442833) (lf 48788520) (lf 25442833) (lf 25442833)) (node (lf 20746823) (lf 9016975707610120) (lf 20746823) (lf 20746823)) (node (lf 64342725) (lf 8175028698899494) (lf 64342725) (lf 64342725)) (lf 205107))) (node (node (node (lf 9808650761) (lf 205173) (lf 9808650761) (lf 9808650761)) (node (lf 62742183) (lf 33878505556) (lf 62742183) (lf 62742183)) (node (lf 6020685853485732878) (lf 6907425731921932) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 131823) (lf 9020693807138878) (lf 131823) (lf 131823))) (node (node (lf 27829026447) (lf 66160252) (lf 27829026447) (lf 27829026447)) (node (lf 7395364375) (lf 15346493835284) (lf 7395364375) (lf 7395364375)) (node (lf 6165082517612825622) (lf 9018488341415950) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 32298555)) (node (node (lf 48049811) (lf 20508) (lf 48049811) (lf 48049811)) (node (lf 8471211567) (lf 16247776401468) (lf 8471211567) (lf 8471211567)) (node (lf 33880910028) (lf 8174478674646052) (lf 33880910028) (lf 33880910028)) (lf 199555)) (node (node (lf 30783392389) (lf 26889195566) (lf 30783392389) (lf 30783392389)) (node (lf 5911824443228325896) (lf 8596275067897864) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 9023439365003302) (lf 8671741968485542) (lf 8671741968485542)) (lf 200005)))) (node (node (node (node (lf 83591) (lf 203089) (lf 83591) (lf 83591)) (node (lf 14103629321) (lf 27696077876) (lf 14103629321) (lf 14103629321)) (node (lf 61709003) (lf 6909074462504968) (lf 61709003) (lf 61709003)) (node (lf 65920747) (lf 8317828309491754) (lf 65920747) (lf 65920747))) (node (node (lf 3938827) (lf 213375) (lf 3938827) (lf 3938827)) (node (lf 5516420680164066322) (lf 15349711927304) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040392721) (lf 8315212942824460) (lf 13040392721) (lf 13040392721)) (node (lf 16808995413) (lf 9023994757965904) (lf 16808995413) (lf 16808995413))) (node (node (lf 54862479) (lf 24465402896) (lf 54862479) (lf 54862479)) (node (lf 95803) (lf 14315684667428) (lf 95803) (lf 95803)) (node (lf 31769177) (lf 5992633124538388) (lf 31769177) (lf 31769177)) (lf 6849983638762731580)) (node (node (lf 49102491) (lf 14045636759580) (lf 49102491) (lf 49102491)) (node (lf 13150432353438) (lf 17620560576592) (lf 13150432353438) (lf 13150432353438)) (node (lf 117411) (lf 8598065532402724) (lf 117411) (lf 117411)) (lf 212253))) (node (node (node (lf 18098693) (lf 218459) (lf 18098693) (lf 18098693)) (node (lf 28595749) (lf 27429214266) (lf 28595749) (lf 28595749)) (node (lf 5984022775292528652) (lf 8388192490790920) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17349179197644) (lf 8599304362041394) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 20191749) (lf 51199006) (lf 20191749) (lf 20191749)) (node (lf 15719492147) (lf 15347297047564) (lf 15719492147) (lf 15719492147)) (node (lf 14390073069712) (lf 8597924872222732) (lf 14390073069712) (lf 14390073069712)) (lf 17350255028404)) (node (node (lf 11416119827) (lf 12527360030744) (lf 11416119827) (lf 11416119827)) (node (lf 25684694683) (lf 17622160179238) (lf 25684694683) (lf 25684694683)) (node (lf 113355) (lf 7330601346556948) (lf 113355) (lf 113355)) (lf 9024618898766012)) (node (node (lf 15281266963606) (lf 28495620126) (lf 15281266963606) (lf 15281266963606)) (node (lf 30789702341) (lf 8172413332232200) (lf 30789702341) (lf 30789702341)) (node (lf 28625477) (lf 8601226628356132) (lf 28625477) (lf 28625477)) (lf 207143))) (node (node (node (lf 10231303) (lf 204137) (lf 10231303) (lf 10231303)) (node (lf 14910510607) (lf 28507678796) (lf 14910510607) (lf 14910510607)) (node (lf 8318658068976836) (lf 5850795049756684) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62758575) (lf 8599305704218684) (lf 62758575) (lf 62758575))) (node (node (lf 4866635141830415366) (lf 54101582) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 49638037) (lf 15346760698894) (lf 49638037) (lf 49638037)) (node (lf 8600134121530516) (lf 8601223407130636) (lf 8600134121530516) (lf 8600134121530516)) (lf 13238136269760616)) (node (node (lf 14592728181394) (lf 34131213336) (lf 14592728181394) (lf 14592728181394)) (node (lf 16793237021) (lf 14525089216562) (lf 16793237021) (lf 16793237021)) (node (lf 25475661) (lf 9023436949084180) (lf 25475661) (lf 25475661)) (lf 9024756340341950)) (node (node (lf 20003) (lf 55617576) (lf 20003) (lf 20003)) (node (lf 52792967) (lf 7328538151626760) (lf 52792967) (lf 52792967)) (node (lf 118375) (lf 8175715893671974) (lf 118375) (lf 118375)) (lf 210231))) (node (node (node (lf 4758337232222555140) (lf 213369) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23533014671) (lf 66649184) (lf 23533014671) (lf 23533014671)) (node (lf 32132404879) (lf 8385169370662924) (lf 32132404879) (lf 32132404879)) (node (lf 121577) (lf 9023442586228798) (lf 121577) (lf 121577))) (node (node (lf 74257) (lf 17344202864712) (lf 74257) (lf 74257)) (node (lf 10915272581729302) (lf 14527765717012) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 126681) (lf 6626363338413070) (lf 126681) (lf 126681)) (lf 66451131)) (node (node (lf 78361) (lf 12805191785500) (lf 78361) (lf 78361)) (node (lf 17062196783) (lf 16792815713852) (lf 17062196783) (lf 17062196783)) (node (lf 48671) (lf 9018903611069476) (lf 48671) (lf 48671)) (lf 207763)) (node (node (lf 15692243223684) (lf 45662254) (lf 15692243223684) (lf 15692243223684)) (node (lf 31325523653) (lf 7329775102217224) (lf 31325523653) (lf 31325523653)) (node (lf 16267921961) (lf 8597241703982122) (lf 16267921961) (lf 16267921961)) (lf 209221))))) (node (node (node (node (node (lf 34309) (lf 221513) (lf 34309) (lf 34309)) (node (lf 5299825683971458054) (lf 7262022797924398) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8177645701663940) (lf 6907837511914504) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198025) (lf 8175716430542890) (lf 61198025) (lf 61198025))) (node (node (lf 27017941639) (lf 221561) (lf 27017941639) (lf 27017941639)) (node (lf 32128196263) (lf 17482160599116) (lf 32128196263) (lf 32128196263)) (node (lf 8389164252630158) (lf 6696456936770572) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 131793) (lf 8319481066606660) (lf 131793) (lf 131793))) (node (node (lf 10876100105) (lf 20438855696) (lf 10876100105) (lf 10876100105)) (node (lf 50163351) (lf 17622155460628) (lf 50163351) (lf 50163351)) (node (lf 114375) (lf 8175712672446478) (lf 114375) (lf 114375)) (lf 65918651)) (node (node (lf 40184457) (lf 47737884) (lf 40184457) (lf 40184457)) (node (lf 17062190623) (lf 16247776925758) (lf 17062190623) (lf 17062190623)) (node (lf 25473617) (lf 8597240898675748) (lf 25473617) (lf 25473617)) (lf 208137))) (node (node (node (lf 83603) (lf 214357) (lf 83603) (lf 83603)) (node (lf 15488523) (lf 34138553396) (lf 15488523) (lf 15488523)) (node (lf 105037) (lf 9020136803563528) (lf 105037) (lf 105037)) (node (lf 8812479994762410) (lf 8390121199556650) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 40704651) (lf 42803216) (lf 40704651) (lf 40704651)) (node (lf 32664021683) (lf 15972884860936) (lf 32664021683) (lf 32664021683)) (node (lf 11828556983210000) (lf 7330600272815116) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 16807930421) (lf 9023997979191400) (lf 16807930421) (lf 16807930421))) (node (node (lf 14313150027912) (lf 28491950096) (lf 14313150027912) (lf 14313150027912)) (node (lf 5660817894048293930) (lf 16246159497252) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56988313) (lf 8314801699702804) (lf 56988313) (lf 56988313)) (lf 34023004861)) (node (node (lf 16005653) (lf 27674057756) (lf 16005653) (lf 16005653)) (node (lf 8949980942916766) (lf 17623919951980) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 124651) (lf 9020690317477924) (lf 124651) (lf 124651)) (lf 213279))) (node (node (node (lf 51712645) (lf 215393) (lf 51712645) (lf 51712645)) (node (lf 28604965) (lf 33871689786) (lf 28604965) (lf 28604965)) (node (lf 31863445189) (lf 9023160460562440) (lf 31863445189) (lf 31863445189)) (node (lf 12886153764588622) (lf 9023990731434034) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 19364385924) (lf 47269428) (lf 19364385924) (lf 19364385924)) (node (lf 15719492133) (lf 15349981412364) (lf 15719492133) (lf 15719492133)) (node (lf 108179) (lf 7331837223405580) (lf 108179) (lf 108179)) (lf 33354359)) (node (node (lf 4973805503337735172) (lf 39866392) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8809175004832938) (lf 14525355555882) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128735) (lf 8316450967156756) (lf 128735) (lf 128735)) (lf 6886012574028586078)) (node (node (lf 8141329) (lf 7261745772531742) (lf 8141329) (lf 8141329)) (node (lf 28642216581) (lf 5991119685426184) (lf 28642216581) (lf 28642216581)) (node (lf 62247653) (lf 6626366559638566) (lf 62247653) (lf 62247653)) (lf 204075))) (node (node (node (lf 43855495) (lf 201071) (lf 43855495) (lf 43855495)) (node (lf 10633247847109646) (lf 28508203086) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 8318658068973708) (lf 8595176093132812) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62773993) (lf 8390123615475772) (lf 62773993) (lf 62773993))) (node (node (lf 23529857679) (lf 49219) (lf 23529857679) (lf 23529857679)) (node (lf 25414683285) (lf 15349713500174) (lf 25414683285) (lf 25414683285)) (node (lf 61017) (lf 5851894829828110) (lf 61017) (lf 61017)) (lf 128635)) (node (node (lf 14433815) (lf 41434140) (lf 14433815) (lf 14433815)) (node (lf 34006726325) (lf 17622163324978) (lf 34006726325) (lf 34006726325)) (node (lf 24422941) (lf 8314941286140964) (lf 24422941) (lf 24422941)) (lf 17347443321)) (node (node (lf 87715) (lf 14595394670632) (lf 87715) (lf 87715)) (node (lf 102985) (lf 6274106492733448) (lf 102985) (lf 102985)) (node (lf 64869095) (lf 8317003138893862) (lf 64869095) (lf 64869095)) (lf 212283)))) (node (node (node (node (lf 69253) (lf 216397) (lf 69253) (lf 69253)) (node (lf 12530342511750) (lf 17340694589486) (lf 12530342511750) (lf 12530342511750)) (node (lf 8177645701663880) (lf 8385581150655496) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29153899) (lf 9020141366966314) (lf 29153899) (lf 29153899))) (node (node (lf 27017945737) (lf 212349) (lf 27017945737) (lf 27017945737)) (node (lf 89232) (lf 14518635730952) (lf 89232) (lf 89232)) (node (lf 13040393805) (lf 9018625511934988) (lf 13040393805) (lf 13040393805)) (node (lf 65923827) (lf 9023993147353156) (lf 65923827) (lf 65923827))) (node (node (lf 21242381) (lf 37769232) (lf 21242381) (lf 21242381)) (node (lf 8668436843023510) (lf 14523743364132) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 102039) (lf 7331837491841038) (lf 102039) (lf 102039)) (lf 17346914877)) (node (node (lf 14863981684872) (lf 53516316) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684696735) (lf 15971289976900) (lf 25684696735) (lf 25684696735)) (node (lf 58987) (lf 7331290688813092) (lf 58987) (lf 58987)) (lf 206095))) (node (node (node (lf 3412485) (lf 210263) (lf 3412485) (lf 3412485)) (node (lf 12805221467274) (lf 27696602166) (lf 12805221467274) (lf 12805221467274)) (node (lf 14649955909) (lf 8386955540200456) (lf 14649955909) (lf 14649955909)) (node (lf 12815647313021004) (lf 9023989657692202) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 53288587) (lf 51195928) (lf 53288587) (lf 53288587)) (node (lf 8527424343074466) (lf 17622152314888) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 54894281) (lf 9019450145661964) (lf 54894281) (lf 54894281)) (lf 34021435061)) (node (node (lf 39660179) (lf 34129116176) (lf 39660179) (lf 39660179)) (node (lf 25685227179) (lf 17620549042212) (lf 25685227179) (lf 25685227179)) (node (lf 42571) (lf 6696458010512404) (lf 42571) (lf 42571)) (lf 34560391869)) (node (node (lf 81439) (lf 23395327006) (lf 81439) (lf 81439)) (node (lf 104131) (lf 17624993693812) (lf 104131) (lf 104131)) (node (lf 124579) (lf 8599302482993188) (lf 124579) (lf 124579)) (lf 203041))) (node (node (node (lf 43330181) (lf 197987) (lf 43330181) (lf 43330181)) (node (lf 20630354285580) (lf 27701320776) (lf 20630354285580) (lf 20630354285580)) (node (lf 28105345677) (lf 9023985094289416) (lf 28105345677) (lf 28105345677)) (node (lf 62772943) (lf 7331843665856572) (lf 62772943) (lf 62772943))) (node (node (lf 27418237572) (lf 48842298) (lf 27418237572) (lf 27418237572)) (node (lf 49638067) (lf 16246153205772) (lf 49638067) (lf 49638067)) (node (lf 6128138514200037396) (lf 8317824282959884) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64874167)) (node (node (lf 24333593235) (lf 26883428376) (lf 24333593235) (lf 24333593235)) (node (lf 8809174868251802) (lf 15971283161130) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108187) (lf 8317000722974740) (lf 108187) (lf 108187)) (lf 6885977045520137278)) (node (node (lf 25443857) (lf 23379074088) (lf 25443857) (lf 25443857)) (node (lf 8036632260609156) (lf 7328125834763272) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 8315216432485414) (lf 64346853) (lf 64346853)) (lf 197939))) (node (node (node (lf 9808646663) (lf 209263) (lf 9808646663) (lf 9808646663)) (node (lf 62742187) (lf 34145369166) (lf 62742187) (lf 62742187)) (node (lf 14918915599) (lf 6274107029604364) (lf 14918915599) (lf 14918915599)) (node (lf 62771921) (lf 9023992073611324) (lf 62771921) (lf 62771921))) (node (node (lf 27824823947) (lf 61507) (lf 27824823947) (lf 27824823947)) (node (lf 8597930391455892) (lf 16385203297294) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 60999) (lf 8174063404992526) (lf 60999) (lf 60999)) (lf 33355371)) (node (node (lf 40185479) (lf 14589757504540) (lf 40185479) (lf 40185479)) (node (lf 66157242) (lf 14527776202812) (lf 66157242) (lf 66157242)) (node (lf 58043085) (lf 6626366291203108) (lf 58043085) (lf 58043085)) (lf 67501821)) (node (node (lf 13912581) (lf 7471479764576302) (lf 13912581) (lf 13912581)) (node (lf 14112033289) (lf 8174062599686152) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 8389845784776742) (lf 62770855) (lf 62770855)) (lf 209815)))) (node (node (node (node (lf 99973) (lf 216399) (lf 99973) (lf 99973)) (node (lf 8104935922943110) (lf 25011713076) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28088907) (lf 8315762161771528) (lf 28088907) (lf 28088907)) (node (lf 65919723) (lf 8176266186360874) (lf 65919723) (lf 65919723))) (node (node (lf 13764334260870) (lf 221565) (lf 13764334260870) (lf 13764334260870)) (node (lf 15450533427) (lf 15346759126024) (lf 15450533427) (lf 15450533427)) (node (lf 13040393745) (lf 6907838048785420) (lf 13040393745) (lf 13040393745)) (node (lf 125557) (lf 8390126299830352) (lf 125557) (lf 125557))) (node (node (lf 28089589389) (lf 24196966416) (lf 28089589389) (lf 28089589389)) (node (lf 47802520) (lf 14525353983012) (lf 47802520) (lf 47802520)) (node (lf 23374409) (lf 8319473818849294) (lf 23374409) (lf 23374409)) (lf 6849983639570135100)) (node (node (lf 15482395) (lf 61468) (lf 15482395) (lf 15482395)) (node (lf 34275684015) (lf 15971293122640) (lf 34275684015) (lf 34275684015)) (node (lf 120549) (lf 8597928093448228) (lf 120549) (lf 120549)) (lf 205077))) (node (node (node (lf 9705989) (lf 218455) (lf 9705989) (lf 9705989)) (node (lf 8245948290253962) (lf 33870641206) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14651005453) (lf 9020686559381512) (lf 14651005453) (lf 14651005453)) (node (lf 62245581) (lf 9020142440708146) (lf 62245581) (lf 62245581))) (node (node (lf 7610893) (lf 99868) (lf 7610893) (lf 7610893)) (node (lf 92725) (lf 15346491738124) (lf 92725) (lf 92725)) (node (lf 28105347729) (lf 8175712404011020) (lf 28105347729) (lf 28105347729)) (lf 32943483573)) (node (node (lf 47003283) (lf 17336668057616) (lf 47003283) (lf 47003283)) (node (lf 25416259227) (lf 15349719791654) (lf 25416259227) (lf 25416259227)) (node (lf 6237280849675981850) (lf 8596688995374100) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 9024618900871388)) (node (node (lf 5155429569463331854) (lf 26885001246) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5840189336398889988) (lf 6624300948789256) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30724709) (lf 8600951750447140) (lf 30724709) (lf 30724709)) (lf 200999))) (node (node (node (lf 69127) (lf 209251) (lf 69127) (lf 69127)) (node (lf 14910510631) (lf 33875359816) (lf 14910510631) (lf 14910510631)) (node (lf 29715958413) (lf 7328126371634188) (lf 29715958413) (lf 29715958413)) (node (lf 62770863) (lf 8177093236006972) (lf 62770863) (lf 62770863))) (node (node (lf 10615528967) (lf 53560908) (lf 10615528967) (lf 10615528967)) (node (lf 25414690469) (lf 17622153363468) (lf 25414690469) (lf 25414690469)) (node (lf 32939281045) (lf 8600948529221644) (lf 32939281045) (lf 32939281045)) (lf 17487962426550)) (node (node (lf 28635902613) (lf 39895064) (lf 28635902613) (lf 28635902613)) (node (lf 16793237045) (lf 16795916888106) (lf 16793237045) (lf 16793237045)) (node (lf 8811378329097370) (lf 8319474624155668) (lf 8811378329097370) (lf 8811378329097370)) (lf 34291441343)) (node (node (lf 25440785) (lf 52465704) (lf 25440785) (lf 25440785)) (node (lf 20745735) (lf 5780425768183816) (lf 20745735) (lf 20745735)) (node (lf 64342693) (lf 8315766188303398) (lf 64342693) (lf 64342693)) (lf 211253))) (node (node (node (lf 9808654857) (lf 207221) (lf 9808654857) (lf 9808654857)) (node (lf 50159247) (lf 34146942036) (lf 50159247) (lf 50159247)) (node (lf 6020685853485730830) (lf 7329638200133644) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 122577) (lf 8177093504442430) (lf 122577) (lf 122577))) (node (node (lf 6132957785691270) (lf 66668158) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 10911423350197270) (lf 14522665423892) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 111315) (lf 6626088460504078) (lf 111315) (lf 111315)) (lf 66976507)) (node (node (lf 41758343) (lf 26862440476) (lf 41758343) (lf 41758343)) (node (lf 8471211551) (lf 16385215355964) (lf 8471211551) (lf 8471211551)) (node (lf 49759) (lf 8315216164049956) (lf 49759) (lf 49759)) (lf 199939)) (node (node (lf 24202527876) (lf 27426068526) (lf 24202527876) (lf 24202527876)) (node (lf 5912387942937561096) (lf 9018487536109576) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 119401) (lf 9023989120821286) (lf 119401) (lf 119401)) (lf 202053)))) (node (node (node (node (lf 99975) (lf 206161) (lf 99975) (lf 99975)) (node (lf 14103628297) (lf 28501387316) (lf 14103628297) (lf 14103628297)) (node (lf 53843595) (lf 7331286930716680) (lf 53843595) (lf 53843595)) (node (lf 62772939) (lf 8388197054193706) (lf 62772939) (lf 62772939))) (node (node (lf 11278859) (lf 215423) (lf 11278859) (lf 11278859)) (node (lf 5516420955041973266) (lf 14526151952392) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040390673) (lf 8385581687526412) (lf 13040390673) (lf 13040390673)) (node (lf 16808995381) (lf 8390129521055848) (lf 16808995381) (lf 16808995381))) (node (node (lf 38083209) (lf 25002275856) (lf 38083209) (lf 38083209)) (node (lf 8471737907) (lf 14527769911332) (lf 8471737907) (lf 8471737907)) (node (lf 31765065) (lf 6274108103346196) (lf 31765065) (lf 31765065)) (lf 34560407285)) (node (node (lf 49100435) (lf 14595394670620) (lf 49100435) (lf 49100435)) (node (lf 17480431529134) (lf 16248990390376) (lf 17480431529134) (lf 17480431529134)) (node (lf 120551) (lf 9020278000614436) (lf 120551) (lf 120551)) (lf 215325))) (node (node (node (lf 18106885) (lf 221531) (lf 18106885) (lf 18106885)) (node (lf 16012813) (lf 27697650746) (lf 16012813) (lf 16012813)) (node (lf 5984585725245949964) (lf 8599298724896776) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 122479) (lf 9021516830253106) (lf 122479) (lf 122479))) (node (node (lf 20199949) (lf 83496) (lf 20199949) (lf 20199949)) (node (lf 7126927893) (lf 14523737072652) (lf 7126927893) (lf 7126927893)) (node (lf 43603) (lf 9020137340434444) (lf 43603) (lf 43603)) (lf 16868812368052)) (node (node (lf 7121154581) (lf 39860248) (lf 7121154581) (lf 7121154581)) (node (lf 33738815147) (lf 14523744937002) (lf 33738815147) (lf 33738815147)) (node (lf 128733) (lf 8315763772384276) (lf 128733) (lf 128733)) (lf 8918858818762940)) (node (node (lf 15281266963598) (lf 41467934) (lf 15281266963598) (lf 15281266963598)) (node (lf 27567426181) (lf 8313150821636104) (lf 27567426181) (lf 27567426181)) (node (lf 28625445) (lf 9023439096567844) (lf 28625445) (lf 28625445)) (lf 208167))) (node (node (node (lf 37556871) (lf 207209) (lf 37556871) (lf 37556871)) (node (lf 8468057615) (lf 53526604) (lf 8468057615) (lf 8468057615)) (node (lf 7754883078391948) (lf 6624851241478156) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34288293551) (lf 9021518172430396) (lf 34288293551) (lf 34288293551))) (node (node (lf 21378702987) (lf 55658068) (lf 21378702987) (lf 21378702987)) (node (lf 64322229) (lf 14522663851022) (lf 64322229) (lf 64322229)) (node (lf 8599858840176788) (lf 9023435875342348) (lf 8599858840176788) (lf 8599858840176788)) (lf 13238136269760600)) (node (node (lf 7471476828873860) (lf 7191376222523416) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16017949) (lf 14526162962482) (lf 16017949) (lf 16017949)) (node (lf 32817757) (lf 9023986704902164) (lf 32817757) (lf 32817757)) (lf 9024756338244798)) (node (node (lf 22051) (lf 49192) (lf 22051) (lf 22051)) (node (lf 60661447) (lf 8313700577454088) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 8316453383075878) (lf 29151847) (lf 29151847)) (lf 213303))) (node (node (node (lf 4758337233298133510) (lf 214393) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 32123999911) (lf 66123896) (lf 32123999911) (lf 32123999911)) (node (lf 32132402831) (lf 8596275604768780) (lf 32132402831) (lf 32132402831)) (node (lf 131821) (lf 9023992342046782) (lf 131821) (lf 131821))) (node (node (lf 2285640201) (lf 28479367235) (lf 2285640201) (lf 2285640201)) (node (lf 50163379) (lf 16246155302932) (lf 50163379) (lf 50163379)) (node (lf 111255) (lf 8315213211259918) (lf 111255) (lf 111255)) (lf 66975475)) (node (node (lf 6564361) (lf 45636636) (lf 6564361) (lf 6564361)) (node (lf 17062196767) (lf 17617452574268) (lf 17062196767) (lf 17062196767)) (node (lf 114383) (lf 6626916047021092) (lf 114383) (lf 114383)) (lf 198921)) (node (node (lf 7394316839) (lf 45674542) (lf 7394316839) (lf 7394316839)) (node (lf 31325523593) (lf 8314937528044552) (lf 31325523593) (lf 31325523593)) (node (lf 16267907625) (lf 9019454172193834) (lf 16267907625) (lf 16267907625)) (lf 211273))))) (node (node (node (node (node (lf 5639) (lf 211277) (lf 5639) (lf 5639)) (node (lf 5299825684776764422) (lf 23385391150) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 7614145052117128) (lf 7330049980126216) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61197001) (lf 8316453919946794) (lf 61197001) (lf 61197001))) (node (node (lf 20573393541) (lf 199555) (lf 20573393541) (lf 20573393541)) (node (lf 32123997839) (lf 17344989544526) (lf 32123997839) (lf 32123997839)) (node (lf 8389164117101710) (lf 7329775639088140) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17624191848656) (lf 8601230923323460) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 21242383) (lf 37763088) (lf 21242383) (lf 21242383)) (node (lf 64847543) (lf 15346766466084) (lf 64847543) (lf 64847543)) (node (lf 126687) (lf 8316450161850382) (lf 126687) (lf 126687)) (lf 8954181570909370)) (node (node (lf 29165431433) (lf 48788508) (lf 29165431433) (lf 29165431433)) (node (lf 25684700847) (lf 16385215880254) (lf 25684700847) (lf 25684700847)) (node (lf 33866321) (lf 9019453366887460) (lf 33866321) (lf 33866321)) (lf 199949))) (node (node (node (lf 99987) (lf 217429) (lf 99987) (lf 99987)) (node (lf 5372024291182003210) (lf 25012237366) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 10891859525) (lf 6909211901459464) (lf 10891859525) (lf 10891859525)) (node (lf 121453) (lf 8601227433662506) (lf 121453) (lf 121453))) (node (node (lf 44898955) (lf 37783056) (lf 44898955) (lf 44898955)) (node (lf 25146779283) (lf 16246152157192) (lf 25146779283) (lf 25146779283)) (node (lf 28105874121) (lf 8175025209238540) (lf 28105874121) (lf 28105874121)) (node (lf 6705727369736931380) (lf 9023586199198828) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 6040083) (lf 37797904) (lf 6040083) (lf 6040083)) (node (lf 5660817894048293914) (lf 16247770109988) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 47699) (lf 8596276678510612) (lf 47699) (lf 47699)) (lf 34560404205)) (node (node (lf 16005645) (lf 27680349212) (lf 16005645) (lf 16005645)) (node (lf 35395) (lf 16799554660462) (lf 35395) (lf 35395)) (node (lf 120515) (lf 8177090014781476) (lf 120515) (lf 120515)) (lf 215327))) (node (node (node (lf 39131781) (lf 217441) (lf 39131781) (lf 39131781)) (node (lf 28592653) (lf 34140126266) (lf 28592653) (lf 28592653)) (node (lf 27567950477) (lf 8601222870259720) (lf 27567950477) (lf 27567950477)) (node (lf 12886153764588590) (lf 8175856285416508) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 14038137640068) (lf 51210292) (lf 14038137640068) (lf 14038137640068)) (node (lf 15719492117) (lf 14526153000972) (lf 15719492117) (lf 15719492117)) (node (lf 109141) (lf 8176262159829004) (lf 109141) (lf 109141)) (lf 31780407)) (node (node (lf 4974931403244577796) (lf 23393754136) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 8809175004832922) (lf 15349989276714) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114331) (lf 8597925945964564) (lf 114331) (lf 114331)) (lf 6886012574028577854)) (node (node (lf 25443869) (lf 17338547093534) (lf 25443869) (lf 25443869)) (node (lf 8036632798268098) (lf 6624438387743752) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 6696735304340518) (lf 64344805) (lf 64344805)) (lf 212269))) (node (node (node (lf 52252295) (lf 203119) (lf 52252295) (lf 52252295)) (node (lf 45962919) (lf 54050894) (lf 45962919) (lf 45962919)) (node (lf 10892383815) (lf 9017388561344524) (lf 10892383815) (lf 10892383815)) (node (lf 67493613) (lf 8601229849581628) (lf 67493613) (lf 67493613))) (node (node (lf 27824824975) (lf 99936) (lf 27824824975) (lf 27824824975)) (node (lf 32932981413) (lf 15349981936654) (lf 32932981413) (lf 32932981413)) (node (lf 45591) (lf 5992632319232014) (lf 45591) (lf 45591)) (lf 33356411)) (node (node (lf 14429703) (lf 13765120637980) (lf 14429703) (lf 14429703)) (node (lf 49640628) (lf 15349993995324) (lf 49640628) (lf 49640628)) (node (lf 32815693) (lf 8385310030842916) (lf 32815693) (lf 32815693)) (lf 17347443297)) (node (node (lf 91811) (lf 26868748328) (lf 91811) (lf 91811)) (node (lf 10890808901) (lf 6625950216243208) (lf 10890808901) (lf 10890808901)) (node (lf 61198023) (lf 8177090283216934) (lf 61198023) (lf 61198023)) (lf 215355)))) (node (node (node (node (lf 71301) (lf 210255) (lf 71301) (lf 71301)) (node (lf 15829952974498) (lf 17478134067246) (lf 15829952974498) (lf 15829952974498)) (node (lf 8177645701662856) (lf 9018899852973064) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28628523) (lf 7331428933073962) (lf 28628523) (lf 28628523))) (node (node (lf 10464723799172) (lf 213919) (lf 10464723799172) (lf 10464723799172)) (node (lf 91699) (lf 15343269451784) (lf 91699) (lf 91699)) (node (lf 10892384785) (lf 6274519346467852) (lf 10892384785) (lf 10892384785)) (node (lf 64349875) (lf 8319482677219408) (lf 64349875) (lf 64349875))) (node (node (lf 21242377) (lf 13763241594896) (lf 21242377) (lf 21242377)) (node (lf 48065177) (lf 15348377084964) (lf 48065177) (lf 48065177)) (node (lf 126615) (lf 8387368662370318) (lf 126615) (lf 126615)) (lf 16807942717)) (node (node (lf 79387) (lf 54041628) (lf 79387) (lf 79387)) (node (lf 34275686063) (lf 16246167885892) (lf 34275686063) (lf 34275686063)) (node (lf 54851) (lf 8175715625236516) (lf 54851) (lf 54851)) (lf 208143))) (node (node (node (lf 5509637) (lf 213335) (lf 5509637) (lf 5509637)) (node (lf 16105367754402) (lf 28501911606) (lf 16105367754402) (lf 16105367754402)) (node (lf 14649955853) (lf 9020274242518024) (lf 14649955853) (lf 14649955853)) (node (lf 66444011) (lf 7331292567861298) (lf 66444011) (lf 66444011))) (node (node (lf 44906123) (lf 17948) (lf 44906123) (lf 44906123)) (node (lf 8527149196461202) (lf 15343538936844) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105872017) (lf 6697968765270028) (lf 28105872017) (lf 28105872017)) (lf 34021427925)) (node (node (lf 40708755) (lf 7191375148781584) (lf 40708755) (lf 40708755)) (node (lf 25416263339) (lf 17622159654948) (lf 25416263339) (lf 25416263339)) (node (lf 63059) (lf 8314939138657300) (lf 63059) (lf 63059)) (lf 34021431997)) (node (node (lf 8138255) (lf 24200636446) (lf 8138255) (lf 8138255)) (node (lf 100933) (lf 5216926054750216) (lf 100933) (lf 100933)) (node (lf 8530729332999330) (lf 9021514951204900) (lf 8530729332999330) (lf 8530729332999330)) (lf 198949))) (node (node (node (lf 51718789) (lf 200035) (lf 51718789) (lf 51718789)) (node (lf 89647) (lf 28506630216) (lf 89647) (lf 89647)) (node (lf 29717011085) (lf 5780013988191244) (lf 29717011085) (lf 29717011085)) (node (lf 62772911) (lf 8176268602279996) (lf 62772911) (lf 62772911))) (node (node (lf 73231) (lf 51213370) (lf 73231) (lf 73231)) (node (lf 47539877) (lf 16247763818508) (lf 47539877) (lf 47539877)) (node (lf 6128983214411523092) (lf 8388193027661836) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66973415)) (node (node (lf 28628560531) (lf 27420301336) (lf 28628560531) (lf 28628560531)) (node (lf 96829) (lf 16246161070122) (lf 96829) (lf 96829)) (node (lf 128715) (lf 9020688169994260) (lf 128715) (lf 128715)) (lf 34560931519)) (node (node (lf 7614993) (lf 47212584) (lf 7614993) (lf 7614993)) (node (lf 8036632797480068) (lf 8172550771186696) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 9018903879504934) (lf 62245573) (lf 62245573)) (lf 199987))) (node (node (node (lf 5509489161) (lf 218023) (lf 5509489161) (lf 5509489161)) (node (lf 50159271) (lf 55623764) (lf 50159271) (lf 50159271)) (node (lf 6020685853485732934) (lf 6625950753114124) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 122601) (lf 7331843934292030) (lf 122601) (lf 122601))) (node (node (lf 23529856647) (lf 99960) (lf 23529856647) (lf 23529856647)) (node (lf 93751) (lf 17622153887758) (lf 93751) (lf 93751)) (node (lf 36375) (lf 8314800894396430) (lf 36375) (lf 36375)) (lf 33355323)) (node (node (lf 48050839) (lf 21237873692) (lf 48050839) (lf 48050839)) (node (lf 66157236) (lf 15971287879740) (lf 66157236) (lf 66157236)) (node (lf 66435797) (lf 6696735035905060) (lf 66435797) (lf 66435797)) (lf 67501308)) (node (node (lf 26503717) (lf 24473267246) (lf 26503717) (lf 26503717)) (node (lf 14114132489) (lf 8314800089090056) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 8390120662685734) (lf 64868007) (lf 64868007)) (lf 222127)))) (node (node (node (node (lf 71303) (lf 198993) (lf 71303) (lf 71303)) (node (lf 5513169417) (lf 26890768436) (lf 5513169417) (lf 5513169417)) (node (lf 20223499) (lf 8597237140579336) (lf 20223499) (lf 20223499)) (node (lf 62248651) (lf 9020691122784298) (lf 62248651) (lf 62248651))) (node (node (lf 13764334260868) (lf 210303) (lf 13764334260868) (lf 13764334260868)) (node (lf 5514450355327091730) (lf 14522662278152) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040392777) (lf 7330050516997132) (lf 13040392777) (lf 13040392777)) (node (lf 16808995443) (lf 8601232533936208) (lf 16808995443) (lf 16808995443))) (node (node (lf 38084233) (lf 12388864649232) (lf 38084233) (lf 38084233)) (node (lf 93336) (lf 15349987703844) (lf 93336) (lf 93336)) (node (lf 31765077) (lf 8389842563551246) (lf 31765077) (lf 31765077)) (lf 6849983639568037948)) (node (node (lf 41760403) (lf 66123804) (lf 41760403) (lf 41760403)) (node (lf 34275683999) (lf 16246171031632) (lf 34275683999) (lf 34275683999)) (node (lf 124645) (lf 9020140561659940) (lf 124645) (lf 124645)) (lf 206101))) (node (node (node (lf 18094597) (lf 210267) (lf 18094597) (lf 18094597)) (node (lf 16012837) (lf 34139077686) (lf 16012837) (lf 16012837)) (node (lf 14649952781) (lf 8177086256685064) (lf 14649952781) (lf 14649952781)) (node (lf 66443981) (lf 8317004749506610) (lf 66443981) (lf 66443981))) (node (node (lf 10342375949) (lf 27400357404) (lf 10342375949) (lf 10342375949)) (node (lf 8201201189) (lf 14522126453772) (lf 8201201189) (lf 8201201189)) (node (lf 54893201) (lf 8316449893414924) (lf 54893201) (lf 54893201)) (lf 17350255036628)) (node (node (lf 7400970914441363) (lf 8954167179147280) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33738290859) (lf 15972892725286) (lf 33738290859) (lf 33738290859)) (node (lf 114397) (lf 9018901463585812) (lf 114397) (lf 114397)) (lf 9024618900871356)) (node (node (lf 21381328527) (lf 27421874206) (lf 21381328527) (lf 21381328527)) (node (lf 5840189336935760900) (lf 6905775927597064) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576901) (lf 9023164218658852) (lf 27576901) (lf 27576901)) (lf 202023))) (node (node (node (lf 3936775) (lf 199017) (lf 3936775) (lf 3936775)) (node (lf 8468059663) (lf 34143796296) (lf 8468059663) (lf 8468059663)) (node (lf 31863442061) (lf 8313288797461516) (lf 31863442061) (lf 31863442061)) (node (lf 66969295) (lf 8317830725410876) (lf 66969295) (lf 66969295))) (node (node (lf 10615537167) (lf 53577292) (lf 10615537167) (lf 10615537167)) (node (lf 32932981427) (lf 14521858541582) (lf 32932981427) (lf 32932981427)) (node (lf 8600134121530564) (lf 9023160997433356) (lf 8600134121530564) (lf 8600134121530564)) (lf 17345866345)) (node (node (lf 12389946041476) (lf 39907352) (lf 12389946041476) (lf 12389946041476)) (node (lf 16021021) (lf 17620550615082) (lf 16021021) (lf 16021021)) (node (lf 113245) (lf 9023162071175188) (lf 113245) (lf 113245)) (lf 34290392767)) (node (node (lf 19795243184144) (lf 53516328) (lf 19795243184144) (lf 19795243184144)) (node (lf 54366919) (lf 6273006981097480) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 6909078489036838) (lf 60132005) (lf 60132005)) (lf 214325))) (node (node (node (lf 4757210232804084740) (lf 203659) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 62750383) (lf 61536) (lf 62750383) (lf 62750383)) (node (lf 6020685853350202382) (lf 8174063136557068) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 67492585) (lf 9021518440865854) (lf 67492585) (lf 67492585))) (node (node (lf 7259957204161670) (lf 66684542) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 10915272581735462) (lf 14525081352212) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 114393) (lf 6907563439311886) (lf 114393) (lf 114393)) (lf 66451187)) (node (node (lf 48053911) (lf 27669319708) (lf 48053911) (lf 48053911)) (node (lf 17062196791) (lf 16792815707708) (lf 17062196791) (lf 17062196791)) (node (lf 48719) (lf 8385584908751908) (lf 48719) (lf 48719)) (lf 203659)) (node (node (lf 30648912546) (lf 27694505006) (lf 30648912546) (lf 30648912546)) (node (lf 5912387943877872648) (lf 6274243931687944) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16267923017) (lf 6626916852327466) (lf 16267923017) (lf 16267923017)) (lf 204101)))) (node (node (node (node (lf 75403) (lf 209233) (lf 75403) (lf 75403)) (node (lf 20354934524936) (lf 47235124) (lf 20354934524936) (lf 20354934524936)) (node (lf 61710027) (lf 8175711867140104) (lf 61710027) (lf 61710027)) (node (lf 62772907) (lf 9021515756511274) (lf 62772907) (lf 62772907))) (node (node (lf 11279883) (lf 217471) (lf 11279883) (lf 11279883)) (node (lf 25146780339) (lf 14527762571272) (lf 25146780339) (lf 25146780339)) (node (lf 11827525788405776) (lf 8596687921632268) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 16271067733) (lf 8601235755161704) (lf 16271067733) (lf 16271067733))) (node (node (lf 28089588361) (lf 26881331216) (lf 28089588361) (lf 28089588361)) (node (lf 8202774059) (lf 15352403632164) (lf 8202774059) (lf 8202774059)) (node (lf 31765017) (lf 6625951826855956) (lf 31765017) (lf 31765017)) (lf 34560407229)) (node (node (lf 49100427) (lf 14183613110300) (lf 49100427) (lf 49100427)) (node (lf 17480431529118) (lf 16248993536104) (lf 17480431529118) (lf 17480431529118)) (node (lf 124647) (lf 7331840444631076) (lf 124647) (lf 124647)) (lf 217373))) (node (node (node (lf 37032581) (lf 207763) (lf 37032581) (lf 37032581)) (node (lf 28604971) (lf 28502960186) (lf 28604971) (lf 28604971)) (node (lf 5984586550283113484) (lf 9021511193108488) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 14926257711) (lf 8319478650687538) (lf 14926257711) (lf 14926257711))) (node (node (lf 4830534739116168196) (lf 99880) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 15717393957) (lf 14525079255052) (lf 15717393957) (lf 15717393957)) (node (lf 109267) (lf 7331424906542092) (lf 109267) (lf 109267)) (lf 8883330578753716)) (node (node (lf 11422413333) (lf 13764315330584) (lf 11422413333) (lf 11422413333)) (node (lf 25145726619) (lf 12942100428842) (lf 25145726619) (lf 25145726619)) (node (lf 113307) (lf 8597238751192084) (lf 113307) (lf 113307)) (lf 9024618093459644)) (node (node (lf 15281266961550) (lf 41480222) (lf 15281266961550) (lf 15281266961550)) (node (lf 30791799493) (lf 9016838268655624) (lf 30791799493) (lf 30791799493)) (node (lf 30722629) (lf 8601364067310628) (lf 30722629) (lf 30722629)) (lf 220457))) (node (node (node (lf 43848327) (lf 209257) (lf 43848327) (lf 43848327)) (node (lf 14914706983) (lf 53538892) (lf 14914706983) (lf 14914706983)) (node (lf 8317833031813260) (lf 6906326220285964) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34288291503) (lf 8319479992864828) (lf 34288291503) (lf 34288291503))) (node (node (lf 27821153931) (lf 55674452) (lf 27821153931) (lf 27821153931)) (node (lf 47532693) (lf 15347297571854) (lf 47532693) (lf 47532693)) (node (lf 8600133718083732) (lf 9023573314296844) (lf 8600133718083732) (lf 8600133718083732)) (lf 13237654830239832)) (node (node (lf 14592727393412) (lf 7472851201331224) (lf 14592727393412) (lf 14592727393412)) (node (lf 32799285) (lf 16246163167282) (lf 32799285) (lf 32799285)) (node (lf 25475613) (lf 5992772710976548) (lf 25475613) (lf 25475613)) (lf 9024755801373886)) (node (node (lf 26147) (lf 61480) (lf 26147) (lf 26147)) (node (lf 54365831) (lf 8595175556261896) (lf 54365831) (lf 54365831)) (node (lf 27577895) (lf 8386822127777830) (lf 27577895) (lf 27577895)) (lf 214327))) (node (node (node (lf 4758337233298133508) (lf 215971) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 25681548943) (lf 66649208) (lf 25681548943) (lf 25681548943)) (node (lf 8389164252632262) (lf 9018488072980492) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 121553) (lf 8177094309748804) (lf 121553) (lf 121553))) (node (node (lf 4464141) (lf 17483252431956) (lf 4464141) (lf 4464141)) (node (lf 48064167) (lf 16247765915668) (lf 48064167) (lf 48064167)) (node (lf 108231) (lf 6626913094231054) (lf 108231) (lf 108231)) (lf 66975467)) (node (node (lf 20574972553) (lf 14179586563100) (lf 20574972553) (lf 20574972553)) (node (lf 8470158879) (lf 17620555333692) (lf 8470158879) (lf 8470158879)) (node (lf 130783) (lf 7330603494040612) (lf 130783) (lf 130783)) (lf 200969)) (node (node (lf 7392742919) (lf 33868544046) (lf 7392742919) (lf 7392742919)) (node (lf 28104297097) (lf 8385306272746504) (lf 28104297097) (lf 28104297097)) (node (lf 12674634408839240) (lf 6697972791801898) (lf 12674634408839240) (lf 12674634408839240)) (lf 213321))))) (node (node (node (node (node (lf 34323) (lf 212301) (lf 34323) (lf 34323)) (node (lf 31052357287) (lf 17340694577198) (lf 31052357287) (lf 31052357287)) (node (lf 8177095005538440) (lf 8174474916549640) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31333140680) (lf 8386822664648746) (lf 31333140680) (lf 31333140680))) (node (node (lf 27015844485) (lf 201607) (lf 27015844485) (lf 27015844485)) (node (lf 8386960790473870) (lf 17482429022286) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 107089) (lf 8314938064915468) (lf 107089) (lf 107089)) (node (lf 124531) (lf 9023443391535172) (lf 124531) (lf 124531))) (node (node (lf 4463113) (lf 14038120544272) (lf 4463113) (lf 4463113)) (node (lf 48058007) (lf 14522669618212) (lf 48058007) (lf 48058007)) (node (lf 114327) (lf 8386818906552334) (lf 114327) (lf 114327)) (lf 129661)) (node (node (lf 56963733) (lf 14593515615260) (lf 56963733) (lf 56963733)) (node (lf 25684700831) (lf 17622166470718) (lf 25684700831) (lf 25684700831)) (node (lf 6345578553394901072) (lf 6697971986495524) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 203021))) (node (node (node (lf 6836920372497540) (lf 218453) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25144678027) (lf 26891292726) (lf 25144678027) (lf 25144678027)) (node (lf 14651005515) (lf 7331424369671176) (lf 14651005515) (lf 14651005515)) (node (lf 32823915) (lf 9023439901874218) (lf 32823915) (lf 32823915))) (node (node (lf 53287563) (lf 51191824) (lf 53287563) (lf 53287563)) (node (lf 32664022707) (lf 16247762769928) (lf 32664022707) (lf 32664022707)) (node (lf 54894285) (lf 8315762698642444) (lf 54894285) (lf 54894285)) (node (lf 6705727163172169780) (lf 9023998516062316) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 13380115) (lf 37810192) (lf 13380115) (lf 13380115)) (node (lf 5660817894048289818) (lf 16795915315236) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 47691) (lf 9018489146722324) (lf 47691) (lf 47691)) (lf 34560404157)) (node (node (lf 8194894349) (lf 34124394524) (lf 8194894349) (lf 8194894349)) (node (lf 101059) (lf 17624188387438) (lf 101059) (lf 101059)) (node (lf 120483) (lf 8317827504185380) (lf 120483) (lf 120483)) (lf 217375))) (node (node (node (lf 43326085) (lf 218465) (lf 43326085) (lf 43326085)) (node (lf 28604941) (lf 8881055292500026) (lf 28604941) (lf 28604941)) (node (lf 31863445133) (lf 9023435338471432) (lf 31863445133) (lf 31863445133)) (node (lf 12885122300288046) (lf 8316593774820412) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 27418237578) (lf 47793718) (lf 27418237578) (lf 27418237578)) (node (lf 15717386773) (lf 14527763619852) (lf 15717386773) (lf 15717386773)) (node (lf 15725791765) (lf 9020687096252428) (lf 15725791765) (lf 15725791765)) (lf 33353271)) (node (node (lf 4974933052512019460) (lf 24467500056) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8809175004828826) (lf 14526160865322) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108235) (lf 9020138414176276) (lf 108235) (lf 108235)) (lf 6886012574026480702)) (node (node (lf 8139281) (lf 45636648) (lf 8139281) (lf 8139281)) (node (lf 7473132551373956) (lf 6694807132445704) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 7330054006658086) (lf 61196997) (lf 61196997)) (lf 216365))) (node (node (node (lf 6977933276680327) (lf 205711) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 50159275) (lf 54063182) (lf 50159275) (lf 50159275)) (node (lf 14919441995) (lf 5851894561392652) (lf 14919441995) (lf 14919441995)) (node (lf 122605) (lf 9023442317793340) (lf 122605) (lf 122605))) (node (node (lf 27829019279) (lf 61475) (lf 27829019279) (lf 27829019279)) (node (lf 32932981397) (lf 15352397864974) (lf 32932981397) (lf 32932981397)) (node (lf 42567) (lf 6274107298039822) (lf 42567) (lf 42567)) (lf 32831035)) (node (node (lf 40185491) (lf 14039999593500) (lf 40185491) (lf 40185491)) (node (lf 33872508084) (lf 14526165583932) (lf 33872508084) (lf 33872508084)) (node (lf 24418845) (lf 9018628733160484) (lf 24418845) (lf 24418845)) (lf 17347441249)) (node (node (lf 84517) (lf 33855434792) (lf 84517) (lf 84517)) (node (lf 14114132549) (lf 6907425195051016) (lf 14114132549) (lf 14114132549)) (node (lf 61197991) (lf 8317827772620838) (lf 61197991) (lf 61197991)) (lf 219451)))) (node (node (node (node (lf 75397) (lf 213327) (lf 75397) (lf 75397)) (node (lf 15828877395078) (lf 8954171205679150) (lf 15828877395078) (lf 15828877395078)) (node (lf 104011) (lf 7330599735944200) (lf 104011) (lf 104011)) (node (lf 29152811) (lf 8316591358901290) (lf 29152811) (lf 29152811))) (node (node (lf 13763258682500) (lf 215421) (lf 13763258682500) (lf 13763258682500)) (node (lf 7933291059) (lf 14521856968712) (lf 7933291059) (lf 7933291059)) (node (lf 13040393801) (lf 6626363069977612) (lf 13040393801) (lf 13040393801)) (node (lf 65922739) (lf 8600957656027216) (lf 65922739) (lf 65922739))) (node (node (lf 19499129481) (lf 14175560028176) (lf 19499129481) (lf 19499129481)) (node (lf 47802520) (lf 14525085546532) (lf 47802520) (lf 47802520)) (node (lf 8670640303869078) (lf 8177087061991438) (lf 8670640303869078) (lf 8670640303869078)) (lf 6849983639570143324)) (node (node (lf 8141339) (lf 55617564) (lf 8141339) (lf 8141339)) (node (lf 34275686047) (lf 16795923703876) (lf 34275686047) (lf 34275686047)) (node (lf 6381115388755739682) (lf 8316453114640420) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198933))) (node (node (node (lf 9703941) (lf 214359) (lf 9703941) (lf 9703941)) (node (lf 16103756350602) (lf 47759414) (lf 16103756350602) (lf 16103756350602)) (node (lf 14651005509) (lf 7331836686534664) (lf 14651005509) (lf 14651005509)) (node (lf 62248653) (lf 8386823738390578) (lf 62248653) (lf 62248653))) (node (node (lf 53302923) (lf 83484) (lf 53302923) (lf 53302923)) (node (lf 8527424074368146) (lf 14519710525452) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 54894225) (lf 6909074999375884) (lf 54894225) (lf 54894225)) (lf 34021427893)) (node (node (lf 47000211) (lf 14038125811728) (lf 47000211) (lf 47000211)) (node (lf 25416263323) (lf 14522670142502) (lf 25416263323) (lf 25416263323)) (node (lf 63051) (lf 9018626585676820) (lf 63051) (lf 63051)) (lf 34021423805)) (node (node (lf 16530967) (lf 24469072926) (lf 16530967) (lf 16530967)) (node (lf 11428729413) (lf 5779876012365832) (lf 11428729413) (lf 11428729413)) (node (lf 117349) (lf 8319476771639332) (lf 117349) (lf 117349)) (lf 208165))) (node (node (node (lf 51726981) (lf 202083) (lf 51726981) (lf 51726981)) (node (lf 8468059687) (lf 52478024) (lf 8468059687) (lf 8468059687)) (node (lf 31864494733) (lf 5991120222297100) (lf 31864494733) (lf 31864494733)) (node (lf 66969319) (lf 8317006091683900) (lf 66969319) (lf 66969319))) (node (node (lf 10611335695) (lf 52512328) (lf 10611335695) (lf 10611335695)) (node (lf 47539861) (lf 16795909023756) (lf 47539861) (lf 47539861)) (node (lf 32940337861) (lf 9021511729979404) (lf 32940337861) (lf 32940337861)) (lf 66973367)) (node (node (lf 24333593221) (lf 27688737816) (lf 24333593221) (lf 24333593221)) (node (lf 16021045) (lf 16247771682858) (lf 16021045) (lf 16021045)) (node (lf 104091) (lf 8599300335509524) (lf 104091) (lf 104091)) (lf 34560925375)) (node (node (lf 25442841) (lf 47737896) (lf 25442841) (lf 25442841)) (node (lf 101959) (lf 8383657005292552) (lf 101959) (lf 101959)) (node (lf 62245541) (lf 6626916315456550) (lf 62245541) (lf 62245541)) (lf 202035))) (node (node (node (lf 9804456457) (lf 199029) (lf 9804456457) (lf 9804456457)) (node (lf 45960847) (lf 55636052) (lf 45960847) (lf 45960847)) (node (lf 6020121941324106766) (lf 6696319497816076) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 67493585) (lf 8176268870715454) (lf 67493585) (lf 67493585))) (node (node (lf 27824823943) (lf 66143868) (lf 27824823943) (lf 27824823943)) (node (lf 8470160935) (lf 14521860114452) (lf 8470160935) (lf 8470160935)) (node (lf 60951) (lf 8596275873204238) (lf 60951) (lf 60951)) (lf 32302651)) (node (node (lf 41758355) (lf 17475986537500) (lf 41758355) (lf 41758355)) (node (lf 97855) (lf 16246165788732) (lf 97855) (lf 97855)) (node (lf 66435789) (lf 7330053738222628) (lf 66435789) (lf 66435789)) (lf 197891)) (node (node (lf 5263726380768838660) (lf 25010140206) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5912387943877872708) (lf 8385168833792008) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 8601226896791590) (lf 60657319) (lf 60657319)) (lf 198981)))) (node (node (node (node (lf 75399) (lf 201041) (lf 75399) (lf 75399)) (node (lf 14103629349) (lf 27427641396) (lf 14103629349) (lf 14103629349)) (node (lf 54368971) (lf 6697968228399112) (lf 54368971) (lf 54368971)) (node (lf 62248619) (lf 8177090820087850) (lf 62248619) (lf 62248619))) (node (node (lf 71179) (lf 211867) (lf 71179) (lf 71179)) (node (lf 5516420955310679586) (lf 14525078206472) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 10891858449) (lf 8174475453420556) (lf 10891858449) (lf 10891858449)) (node (lf 16271074901) (lf 9023445002147920) (lf 16271074901) (lf 16271074901))) (node (node (lf 28089589385) (lf 8878850632083472) (lf 28089589385) (lf 28089589385)) (node (lf 92312) (lf 14526159292452) (lf 92312) (lf 92312)) (node (lf 25473609) (lf 9023436143777806) (lf 25473609) (lf 25473609)) (lf 6849877879488034876)) (node (node (lf 41760395) (lf 66649116) (lf 41760395) (lf 41760395)) (node (lf 34275679903) (lf 16247781644368) (lf 34275679903) (lf 34275679903)) (node (lf 117443) (lf 8316590553594916) (lf 117443) (lf 117443)) (lf 211229))) (node (node (node (lf 9710085) (lf 212315) (lf 9710085) (lf 9710085)) (node (lf 11291149) (lf 26892341306) (lf 11291149) (lf 11291149)) (node (lf 5984586550283113540) (lf 8317823746088968) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34019330765) (lf 8317829383233586) (lf 34019330765) (lf 34019330765))) (node (node (lf 20193805) (lf 42810398) (lf 20193805) (lf 20193805)) (node (lf 8201201173) (lf 14522663326732) (lf 8201201173) (lf 8201201173)) (node (lf 54891153) (lf 8386818638116876) (lf 54891153) (lf 54891153)) (lf 17350255036596)) (node (node (lf 76309) (lf 10878086297624) (lf 76309) (lf 76309)) (node (lf 25684698795) (lf 16246160021542) (lf 25684698795) (lf 25684698795)) (node (lf 113363) (lf 6626913899537428) (lf 113363) (lf 113363)) (lf 9024618900863164)) (node (node (lf 15277104901262) (lf 27690310686) (lf 15277104901262) (lf 15277104901262)) (node (lf 28642218693) (lf 7327988395808776) (lf 28642218693) (lf 28642218693)) (node (lf 27576869) (lf 8390120394250276) (lf 27576869) (lf 27576869)) (lf 204071))) (node (node (node (lf 10228231) (lf 201065) (lf 10228231) (lf 10228231)) (node (lf 14914706987) (lf 27702369356) (lf 14914706987) (lf 14914706987)) (node (lf 31867640461) (lf 5780426305054732) (lf 31867640461) (lf 31867640461)) (node (lf 66969263) (lf 8388199470112828) (lf 66969263) (lf 66969263))) (node (node (lf 4865508142411944966) (lf 54085198) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 49638053) (lf 15346492262414) (lf 49638053) (lf 49638053)) (node (lf 7755433910044820) (lf 8390117173024780) (lf 7755433910044820) (lf 7755433910044820)) (lf 6777925770117435480)) (node (node (lf 14588969297028) (lf 33862776856) (lf 14588969297028) (lf 14588969297028)) (node (lf 32799291) (lf 17622161227818) (lf 32799291) (lf 32799291)) (node (lf 25475669) (lf 8601224480872468) (lf 25475669) (lf 25475669)) (lf 9024756340350174)) (node (node (lf 18979) (lf 54041640) (lf 18979) (lf 18979)) (node (lf 60658375) (lf 6624850704607240) (lf 60658375) (lf 60658375)) (node (lf 8601235784829092) (lf 7331290957248550) (lf 8601235784829092) (lf 8601235784829092)) (lf 220469))) (node (node (node (lf 4758336132710927364) (lf 211321) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 62742159) (lf 66123872) (lf 62742159) (lf 62742159)) (node (lf 27836386959) (lf 8314800625960972) (lf 27836386959) (lf 27836386959)) (node (lf 62247633) (lf 9023167708319806) (lf 62247633) (lf 62247633))) (node (node (lf 7259959083209862) (lf 14595423774792) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10915272581735446) (lf 14526155098132) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 111303) (lf 8314938333350926) (lf 111303) (lf 111303)) (lf 66451179)) (node (node (lf 48049799) (lf 28476198940) (lf 48049799) (lf 48049799)) (node (lf 8471207455) (lf 16795921606716) (lf 8471207455) (lf 8471207455)) (node (lf 65119) (lf 8596691142857764) (lf 65119) (lf 65119)) (lf 206083)) (node (node (lf 30644978820) (lf 28499814446) (lf 30644978820) (lf 30644978820)) (node (lf 5912387943877871624) (lf 6626087655197704) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267922985) (lf 8315766725174314) (lf 16267922985) (lf 16267922985)) (lf 206149)))) (node (node (node (node (lf 83595) (lf 211285) (lf 83595) (lf 83595)) (node (lf 87595) (lf 47247412) (lf 87595) (lf 87595)) (node (lf 54367883) (lf 8316449356544008) (lf 54367883) (lf 54367883)) (node (lf 65918635) (lf 8319477576945706) (lf 65918635) (lf 65918635))) (node (node (lf 19682827) (lf 219519) (lf 19682827) (lf 19682827)) (node (lf 32662973107) (lf 15352396292104) (lf 32662973107) (lf 32662973107)) (node (lf 11828556983736336) (lf 9018900389843980) (lf 11828556983736336) (lf 11828556983736336)) (node (lf 16271067701) (lf 9023448223373416) (lf 16271067701) (lf 16271067701))) (node (node (lf 54862477) (lf 27418204176) (lf 54862477) (lf 54862477)) (node (lf 8471209515) (lf 15971281588260) (lf 8471209515) (lf 8471209515)) (node (lf 56994505) (lf 7329639273875476) (lf 56994505) (lf 56994505)) (lf 34023009005)) (node (node (lf 12803069781130) (lf 14595931543580) (lf 12803069781130) (lf 12803069781130)) (node (lf 17480431525022) (lf 16799283079276) (lf 17480431525022) (lf 17480431525022)) (node (lf 118467) (lf 8176265381054500) (lf 118467) (lf 118467)) (lf 220445))) (node (node (node (lf 39129733) (lf 211297) (lf 39129733) (lf 39129733)) (node (lf 28595725) (lf 48807994) (lf 28595725) (lf 28595725)) (node (lf 5984586550283110412) (lf 8319473013542920) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 14925209135) (lf 8601228507404338) (lf 14925209135) (lf 14925209135))) (node (node (lf 27552717451) (lf 45696558) (lf 27552717451) (lf 27552717451)) (node (lf 15717393941) (lf 15349712975884) (lf 15717393941) (lf 15717393941)) (node (lf 108227) (lf 8316587332369420) (lf 108227) (lf 108227)) (lf 17350251358388)) (node (node (lf 11416119813) (lf 20432566296) (lf 11416119813) (lf 11416119813)) (node (lf 33737762475) (lf 14525087119402) (lf 33737762475) (lf 33737762475)) (node (lf 114387) (lf 9019451219403796) (lf 114387) (lf 114387)) (lf 130687)) (node (node (lf 7824008685366414) (lf 33864349726) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 28641168005) (lf 5780013451320328) (lf 28641168005) (lf 28641168005)) (node (lf 30722597) (lf 9023576535522340) (lf 30722597) (lf 30722597)) (lf 199979))) (node (node (node (lf 43851399) (lf 207213) (lf 43851399) (lf 43851399)) (node (lf 14910508559) (lf 33876408396) (lf 14910508559) (lf 14910508559)) (node (lf 8318658068976780) (lf 8172963624921100) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 34288279215) (lf 8389848737566780) (lf 34288279215) (lf 34288279215))) (node (node (lf 21378702983) (lf 49187) (lf 21378702983) (lf 21378702983)) (node (lf 64318117) (lf 12938342332430) (lf 64318117) (lf 64318117)) (node (lf 45651) (lf 9023985631160332) (lf 45651) (lf 45651)) (lf 13238136269754456)) (node (node (lf 14592728181380) (lf 13764321644568) (lf 14592728181380) (lf 14592728181380)) (node (lf 16793233949) (lf 16247773780018) (lf 16793233949) (lf 16793233949)) (node (lf 24422989) (lf 6626091413294116) (lf 24422989) (lf 24422989)) (lf 8989227831901374)) (node (node (lf 84643) (lf 66123816) (lf 84643) (lf 84643)) (node (lf 60657287) (lf 9017388024473608) (lf 60657287) (lf 60657287)) (node (lf 29150759) (lf 9020140830095398) (lf 29150759) (lf 29150759)) (lf 219447))) (node (node (node (lf 20573393543) (lf 217465) (lf 20573393543) (lf 20573393543)) (node (lf 32123999887) (lf 34157427836) (lf 32123999887) (lf 32123999887)) (node (lf 7825252091006094) (lf 5992769489751052) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 131817) (lf 8317831799152708) (lf 131817) (lf 131817))) (node (node (lf 10876100109) (lf 31506499) (lf 10876100109) (lf 10876100109)) (node (lf 48064151) (lf 16795911120916) (lf 48064151) (lf 48064151)) (node (lf 126675) (lf 8315762967077902) (lf 126675) (lf 126675)) (lf 66975419)) (node (node (lf 40185493) (lf 23385365532) (lf 40185493) (lf 40185493)) (node (lf 17062194735) (lf 17622165946428) (lf 17062194735) (lf 17062194735)) (node (lf 114335) (lf 8175028430464036) (lf 114335) (lf 114335)) (lf 201993)) (node (node (lf 5299825684777029154) (lf 34136980526) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31329718981) (lf 6626362533106696) (lf 31329718981) (lf 31329718981)) (node (lf 12674634408839208) (lf 6909079025907754) (lf 12674634408839208) (lf 12674634408839208)) (lf 214345))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43186ce613849a33d9e673228e8261e5dbf15986d90ffc6ce61386626078cf261a879a101980a18f849a3b897d20eb85de10b83fe3d88f66442910e3d68f7e0f79dbe11285765db812e04e97b25e5808a798c22206144071b3984e12686626078ee25f483ae13484ca13597965fc987202c85de10b8cf6101987a3da8e8243a90ca3225e131b3984e198981e3b897d20eb856a11a980a13484ca5e597f202c85de10b840679383dd002c40a00284491b3cee25f486ce133980a11c986e1369e125fc46cf1b384da5fc46cf3b897d2133980a1b39dff11c986d1b3de6260d84ce602849a3b897d20eb86ce18c84e613a979661c813a3078bbe77f8449798c4ce6028ee211a97d11b3c4ce60286626078ee25f483ae13984ea5e598723078bbe4998f623d9910a4438f5a42686ce79898762df8d120f780062c75e6339686d51b3c6626078ee25f4856615e86ce3969875797ce5a1b35e5b0568aa576ac4ce30b8459065c14a76a418f063801a0655e5730b9dc1794cba235b5e431378bce7755e2b0e892755eec0ca107467b0549e51198c66260d867a17e97f217d9e2a0f28ee25f49e566029e5a121976e61b814a30b845e1359e4154fcb12102466319e9e2a196980a197866214e8ee25f4953a54f9e5a11c976e61b9e4a77c97b278e987616397ba0648092617898e1b68e6226e943577cc08a06497bb77c86d919ede2a3b897d219e986e12184725ee53d72a99d56222819119ecee25f49e2a79893d6197867a7975e6378a8ee25f4866219f9e5f60d846a60253d778a953a54f93d67929e5a5db4fef41e8fed796cee25f4846e12097b9794c4d211753d778a83ca3b897d24f5865a30b9836794845e05284825db5e5378a866e13284d679097f1793ddce3d65e4361c984e3b897d254f8cf233d986a61e9d8278dc42e3a093c14f5de4278a83ca3b897d254e980a7938016006846a11b98365db85961948092022855a613985e5ec8b2a2d18d1a78d8c7261d8e62163898e06389ba14493d5793d80a79083ca3b897d254e953e7949e5a165855a2ca8b4631c9df27935e5b7959809794de526025e573b897d211a9835794cee25f48192793c46e5db5e4b22388ae2a95e471eb8815790de2a150862178fc42e5fc5e3b39686d978dc49a12784165fc5e33097808a0aa5e2f3a08c8978ade2a0f28ee25f49e26602846a78b5e277899e2f1b29835789cee25f484821219e265db5e2b0f28ee25f4859660d848211a84865db980a789d86e788c14a30b8461787c7b20135e1b1d2898e1d95e172698d751e6cb963b897d2014807601b806661797b25db874e2698799783cb762db9e0e61b5e1310b9e0f33c9869782ca3e2875e070328421780c33a0cd804d3c2d10e3c25dff3e08eea4995dfb30798713b7cede0045df70cd868977cce623919d5577bc74e1e6c8aa1e65deb1d28b7a2638769779c8a22218aa5439c5ae7764f974428f953bcca9a22f4293353829239ecef24394e6b39a8a7639e5de31d38799777c0ca28750e343390e1776c3be02383e5775c0be1075dd32e983be16f83e9773d10a3d85dcb0ef809e2ea83f13baceea3da48f71d480c223d8bd21f057bb5ee9809231c3be1329dc60fb8b222c988c5771c016006841e2cd845d770c4ca116452b093852976fc1361128c1e306987276eccce61b5db71d3809e2ea87913cac74e0278baa1e54ef33bc8f2976ccf664438f99231c41e00a845d22ec8c629c88b976bc83622f58573c38fe743a8fe5437cd1a1574ee30ef981661790de006805202380965db97b261583ea159859a16f85ae607987660d83ba0938d12263834e0a48f1e3b88f9614d863218e8636602984e76ac4ce115585702597b2023976e014801e006874a0ef8b262ca8b5e2e48b9e2e983e261a986e61d886a263876a3f78ee23d89096615847e6025857117849a13584d213298725e597f23058bb602c83b22c7840a34485da156981d437d81661783be0f983ee15985ba16685be16b8b262d78b9e5ec981e61d983661b824e26383ba3448e1a35390de3b88f9614d863218e8636602984e1338459605c3be0278baa0fb580302381855f8cc4205784615eec65a60d52670ed80b212884013d0d12e3d052632e68e6548ad22a4988d46499578f02b8bba10057875e397865e784aa605578713084ae5e1578f600978e12c985543fd0fe400d0da40057a75e997ba15d97e15e9c57e15e97a5769caf67615da305281851ffc7fe1fc8a1d560d5825618a1d767cc3e1175d633818e022d64c37758837e206c32e01344072ee8405203c81a27b880d30ccc3630c8aa5766d082765d11a4105d9341190fa3cd5d8f2088871762cafa2878ea22a95d871ea8905760cdfe3ad5d7f37c8e7575ec82e22c5d7730e846575ccd9e1cf5d6f3688b5975ac3221a8864940bcc422a946873f8910e40b46831a18aa21a05d672ed8c1e3235d630b7832a0df5d5f0cc837117bc51e17b5d5b4de94ea0e5924d755c1460538aa5) (ReplayFast.packedGroup 6 0x25b81167e4c31628588157e1ca323b49f857e3cd8a36d5f8b3618ec63728ad21af8d367e1deda3895f8343c8dad3bbc91e3bb5e6f0ef9e6d7dfca367decbf636f4def37b8dea2d65f7725488b17dcca7a2a88e753ffd0fa3ff5f6f3189f6d3cfcfda3cf5f6f3168b597dac2d20458315761ccb27615f67379872e7c55f630c59f5f16c86c97d6cd5635798717d5cdbe43b912b44b8aee44a8e893e7d0ea3e74fc73768aee1ba8d8e3a24ee73b98fc57d4cdda1ba9e897d3cafa32a8eae3ad8a1236787320739e75781cafe1ea895a7815f4b3628dbd7a0ca427a045cf2bf872a1735f473338e657d0cafe32a81ca3ab8a1279d5f3f4068ff5761cafe7615f3b060804d761c1e2761499725d89953bbc7a21fa4013004907a3bb5f3737c9f357a0cd627a049b325e8ada26c5f371c69f15198cafa1985f330c582da1885e5f1ea9e5d7cbc80a5feca160c5504f424904d5f7d8825f7842e5fe501b44b90197cacdf21b198757c9c07a06157f30f197f17c8c6fe7c05f172be9f157c7c97628a82823508ac62665dbf25e9dbd1ffc97a1ff5f1b2fd8a3603887a224887e97c5ced632b8eb57c4cade31a8e6526acade399477b1de89a92c5c71e2be8b157c3cafe2c55d5f2bf9d5d7c2dbb621999017a0c97a2b69e817c1cade39c5f030fd85f17bfc9567694f9344e90da3e45efb31a8ade39d5ef725e9e817b6cdb6445deda4455ef37b08db57bbcafe0ba83320df5eeb2b68e757b9c82e2a95ee30a6804d7b7cd522d65edb44690f17b5cdce34d9ed31a98e257b3ca7629e86897b2c97634c89993d4cafe3d446631c486617b1c5b218b585f29e8a6a6175ec376590f17afc10a03f804d7aec64a7adcfb67acd11a3f15eaf25d875e2645eab37290a53ecd12e3ec4cb732d9e9d7a9d7ba43b5ea31e8905744b90562785e9f3648d9a2d649b329089b17a6d13a409d0da4095e9731a9e9325a88bd17bcd8a17b5e8f28a8ad225d8d3238983462665e8b1479d697a1cafe1c79d5d7a0c2a626c5e7f2608aa579edd560135e77257890579ccc5a37b8e6579bcb920fa5e6b2a88e6d799c5866c24fbb43e8fb9797ccaa23e5e2737e8df62d65e1702282aa00e8191784c98237d8d21783cafa37f871e3af5e0707288fd77fc97a2b589b177ec97a26c5dbf1db89a976ec97a26a508f424908d76cc25e154412b2be872e32b8eb9049c126005812932eccb632e8b5961ec53a1a0587714e868961ccc923278b59617c2ea0dc581f0cb81b60db50433b990415fccc2e11757bb44b91295eccdf254fcade31a8e71429caee36387023a2509f1038615411c7aa2054fa344691153e6d11e3d889993e1d04638990fa4474f831fb8f7f4108f6f4468ff93d8d0fa4114f531c382ea7574f334458ee74469131343d0923d44c134468f312f6d08e42491012c6cdca3894b170b49d5d2c4c32e0dc47ff2b5876e26b479b03c8f624428ef51b3cbde2f68a1d198cdfe173cd9e3ac45330f08bde781452f0f086221848a1e2f797b9112cb4e2cd80ba107440702281910ffc08a7558185003cba22698d7d002cb8e1ff8c0d001c6ce613849a198981e3b897d20eb800661d857a344800a18c863e18d980a60d83c613484ca13597965fc987202c85de2ef840a3d9910e3e6853209397b216c9e25002c662607800661d8d123b897d22df857a12683ae101980a00297f213884de34398725e5813a1128f8243a8f9e427853600383fe2c7400b101980a198981e00198763448ee25f4857a1b3984e12683ae177852e3e890ce3db8f86173979613b98723078bbe00245cf04e80b254f8449101c662607800661d8d123b897d215e86ce613849a0eb84d213284d65e597f261c85de02c8bbe14b9db210240073b897d21019e0e001440717398721019db9173c66260786ce6138d0e5fc85de2c48b1a304849a3b897d20eb8c1e305980a61b83c6134879a5e580b21028f664438ee62c5863218d846260d812e004824e5ec85ce7974b171268ee25f483ae34397f22c4866260786ce61385de307980a134979602c840a3d9910e3e68c1661b8b1614b856615a9e3a60d4f6b07e8179343c4ca1389dfa602400734380050ffcbb60ff9869343cd0e61c84e25fc8bba3369869343cee25f48bbe2ed97f261a84ca60283ff33c9dfd001c6ce613849a198981e3b897d20eb83fe61b840661c80064298fd63dd847260284d213297965fc80b21778409101cee25f484d611c9809001c3fe61b86ce613849a198981e3b897d20eb80064438f9a11c980a13484ca5e597f202c85de1028f6a43a90ca78b987a101863218d983639386d5101c66260786ce61384ca5fc85de3b897d20eb848660d8e4e76f852a5ec85ce1b640071b3984e12690c6799800633f9869001d0c61268ee25f483ae3228e7e1019836784800601d806e2c7985e5ec8d0e2e885c278544073938ed90ffc6ce613849a198981e3b897d20eb8cf261a8406602863e0ff97f213884de61c979604e844a3df910e)) (q (ReplayFast.packedGroup 6 0x84fca2a34c8ac281551073eb910584ededa7b561371ea895620561333ac8eb63649fba61ca12f3578e6984accae3ae612731a9d79848ccaa7e5512b44a907d0afcade31a88b10acc2be00782b1847ccce39a611b34c8db5845cb8639a61130788909843c152767610b3728f992c7cb1e3f7610730e84f61174f4f3d388e5840cdda1bc8e8983fc14a11760fb32ca0f7253890183cc08677860ef1d58aa583accae76060e732a88f9838de263ab5f2b0cc9f29837c08e0fc60db3618db57b4cdce7b460d741d8fee1d860d377e9dba39982a2833cb9a1e460cb3628db9831c32e075836d830c7c228750172af9d8e40589917b0c9927b08dad82fcdce41a5ffb3729ffa7aa60bb35182821af9a8982dd06644060b32ce8d6d449cfd244960af20d88c1345cd1635b60ab31a8c621e460a70508185828cdfe3af609f2848815826c7aa23e609729788797eecc627ee60932089069823c9f22868315822c0921e360872a788bd820c0922e8879581fc7a276a5fff2ab8a2224a875e7ff607b070804d81dc37e076c1d2076804d81ccbf67d2606f37c86c639d5d7b2539d7981ac34e389454f1538d217fbcd8e7fb60672ea9de1422d02642260632459da9817c75a3499db9816c72a0dc4f831d78abe3e08995815def226660530248791813dd962666017255a015812cffe1f860472a688c1810cd9e1ca8ebd80fc71e80ecdfe3ac4f4f4098f4d80dc9de36d6033021807a22e602f022818514fcd9614f8d213a1ca5e3a1444f113868d400dd5606249e31df88091fac9e240087e980acb5a20e8c9623e602744c8fa278e60233728d863a1601f25d8816203879e1d6905a7658991806c3320df4f7f2ce8d691fbc7ee3df899130ccdda3618ece3a248f330c88f221060171ea88fd804c83622d600f1e888dd802c0861e342ef20c8aa50b8c2ee0b85d9b7668991801ce462a9501740590497d0caae3509f41800c8e67a68e8d7ffc99676590822c35fa32af875e7e889957fed06e44f5ff70b7804d7fccd867fbcdca3a25feb2e887917f9dec22645f9720b88f935fc7a22394d7335f8b2a35c5f8720888dd7d3caae3b48d327d0cb0e76689997c8c2de09a5e773798eb5797c01241d5e573768e8978ecad237386b23894f1f3b78f1d78bccaa771cde63ab5dc37ef8ead76ac822236578f026879144bc82e23f511b1ea8805443c07e02189ad0b8c2e2013486f21b88da4069009442c5b678e50fb2ad9f8543ddf427d34c372bf8c3543aca467e550db3639f21435cbb678b50cf2559e5d430caf679d50bb0f09e5514ac3c676a43bb0ee8529428c4325e350930f19dc53f6c3c277045370ee8535100c3b2100440b0ec84091d8c74a1d847671d287651dac74a1da48df2ba88dd266c976266499325d89912c3cae62c34e8b2bb8e890d9caf20d94e8f2bb8e8d3a1caee3a14e972bb8e9523acaea23a48e72ba88e5236caea23648e32ba88e10f7c3ae0f74fd33f68fd13decfda3de4faf3f68fad41bd09241b506742490653c8d0ea3c84eff43a8efd41cd10e41c4fe34438fe1405d0da4054f8f4368f8d417d0fa417509b43e90f53ead0fa3ea50634469061403d11a4034f8b4468f8941ad12e41a4fc344b8fc13f5cfd6435507b3f590b940ecfd640e4ff33f58ff140dd07a40d4f1741e8f153c0d07a3c04f274338f252c7d10a2c74edf4428edd425d10a4304b1f4258b1d41dd0a22c750734268b1d299d076299506f41c8a6541ad06a299506341b8a65278d062278505f41789e1419d066278505b41689e1098c5a2346826217f855976fca3e2b59dbd7f8c2d20dc4e932bb8e911decada1de5f6b2919f69761c9567615f173799f152c4cafe2c45db30f29db177ac07277a467b0f18679775c3c277550df0f290dd767c3c67675d832be9d8175dc3c675d43f30ef83f11e2c74e1e247971d38795348c982348426b26182690fac3be0fa43ef0ef83ed0f9c3be0f944230f08421109c3c210944570f18455107c3c2107441b0f08419105c3c210549bb25e89b926bc97a26b49b725e89b5210c756210478f1d3878d1e4c74e1e448ff2bd88fd1f0c7521f044670f18465116c3c611644630f18461117c3c611749032bd890123ecaf623e49072bd8905242caf62424ebf2be8ebd3abcafa3ab4eb72be8eb55f4cee25f4455f0f2855d158c3ca158455b0f28559154c3ca15445570f285550decafe0de436f2bf836d0dccafe0dc4eb32be8eb13aecafa3ae5eef1c39eed784cd927845e230f19e21790c3c279057e30f197e17f7c2ce0c5437f2bf837d7f6c7ae2875fd73d4861d7f4c7aa25688157f3c82e22f5fcb607804d7f1c1c60cc87160ddcafe0dd5fc32ad8dca3619f851dec97a35687797efcd5a35498717eecc5a7a75fb72f18c0d7eccaf61ea8a1d7ebc4326af581f2bf981d7eac75a31288b93e6cd4625d8ad21af8f997e9d04e4484f6f1e89d8e1f88f6e4034f9b38982823e65fa33df87dd7e7dec236e5f9b06d81be0135f97) (ReplayFast.packedGroup 6 0x428c3b2428553354c962210a9665582ca862be8a6a33da2f9555ca8a2a185ae166868a1338691551d52633f9672596842a5555527549960a5908432548552759a952610b954559ac42a10d96698edca0e27a83158eccb3611763af00881918e9e3a65c19e225a2846a58aa3ab023a2458e9c47a121968a58a814a118808e8e8cb260fb639f05284558e6cb928e5c08e0fb637758a8a062828a0e27aa37656055738e5957211c95998e5c46e122969d8e4d566584847e592638f2f3841914dcd1214d638b12297458e1c1766b4ca366b463832e4a37f02083ed8dee37a12284825b840eb3c080e98ded62212396498ddc48a5c163732bf9212492838a482636f0e593218cfcafe8d2a33e4dd636b45ca3670e291658d8cafa3b48ec653c635f4c893263b3932d8d6ced24c863578d1a3538d293228d3c39249d634b0e0838a4a962b72bfa2b58d1cafe8d0d3764b1a33f0e792818ced3721d793658cdcafa2bfa3368b8a2d38b493818cdcafa2bf935e51aa3331bd94498cbc596185632b4bda3274fc838a4d563232bfa31f53ba31b4dfa3170e293298c4d2764b183924c8630f4caa30b0e792ad8c1d4fe53b8ece53d630353b83964df62fb39d8ed98b3cafa2bfa2fa8b3a2dd598cbd610655b356c84be12995b956cd5b212c96618bfc0be10562fb2be8afe8b793621c194898b7cafa2bfa2de61d93fe4d5a2f71c093d9759c8d2759540b3b194098bccafa8bc58772a28a8661d62f34fc8eca4ff574f02e841d5d2c0ba10556e75b9974e38597498bbcbce1075e4f793a2bd8baca2e5264d4b2df8d1235262e70e293518b8c7021ba93618b7cafa2bf93de4d586f64ff62db4dea2d70e294e98b4c6e652262cf1bb86f24e062cb2f5841d8b1cbb630062c318087418afc0b212fa2b98aacafa2bfa2aa1d062bb2ef84018add38253ca2b30e2932d8aae2aa1cf62af484838248262ab2a28a8614e86918a9c4028a8cc028a7d07a3dd629b2bfa2974ed93528a4c38a4b845eb2f59dd5179c5ea27785e58a3c15213c845d615c06a1d8985605e628b03280be23f628730b86791fec7fa76d62833fc8f0589fcc823a3627b1e8891e237627732887b623e62732b5882e2538c661e088b17fccec67fc47f728587f60c5626f28b891e2c3626b28ba2672ad8b0d898d29676f9299897cd8a2fd8db9270d13a44f902642388da2708b0d896ca4204282a20c55fa30218b8e20087916e8cb9a2e88e696b4c92a7e859432e985be35d582330ea0fd5fad82210d842e5fa58236e8842a608591b01f8121635d8d66509bea1209919650c46a11b9941635dad26bd8476635623788d9b1611b996188dc47611a98e571bdc0264a84826b75c5b7169c6e64784726365c6f11fa235716d96a6c7846e702593364c84761209ae564cd93211a98ed651dc5a651848e71b625711f9ca90abc01a00e82ad894dc4211a9b69893e24e8949c1e11d997d894c47a1239921893dc8e6fe847e656620f2e7a20e0fb624b020a2472e783ed890d97611b9c1588fcba60fa623b0f4a22b350a22988dc48a6b5623330e84d6117622f0088185498cada356926276e622b7c782824148fae1645ab715e9ab52f6cbda36f622730e84596fbdbee889847211b994d889db0211f98d56fbdbee6b4848a646622300e82b9887dd568778185886cd4286162172e783e9884c08a0ae620f00880267a7620b2b381760d462072b68c623568e65880ceb63ae8d9a7895e573619e5587fcab22c361fb2ac892a2c341d707781d601361f702589b987cc09602789ad875ce728758e6d843e10e1a261ef28582e623fa1eb20f804d879c9062408a162a7837d1ffca3e1ff4c2b30a8841878ca3e20561df022809226b5f9b8689f99876cdee39c61d73799fba7705f9b7e6881b868837a0dd82e620661d37a78eb9873c08e85761cb1109c11871cdce38961c305081e932dceb232d8eb57e8c75e1e88aae4059d8e404900e3ff90821f78daa2c34ffb1e89fa21f78ffa86fd00e0d09d8d86ecdda44a61b72a688b186cc3320dd61af259880d86ac7ba07088fd869cb4635d6143361a141868c32a0b783717c8c32a7c845ef0c986a637385ed867cfbe3438365866cc0203ca1973c090b57d4df523b98fc5864ced2735618f20888e1860cdf21a25ff70b99ff517bc51e1b99eba17b5aab8609aa982de0b636f618b31d8ead7a8caea7a847eb2ba87a21fa618728a9f9e26661830d19cc117bc2c617b617f2108aa53d3c1aa3d3836517bc6e617b613b3b48ab684e44ff115846213f8dfa3af617b3148e2985dc82240688e184ecd3684e61732e983f185be04e3ed616b0269de1859cabe2664bc72f28bc6287615b2e98d75845cdee2e2a115850cece8565e67850a1667999c65859c57215e9b29850db828509cd5858cd8e44ad12a2c3615f2e783f11d1cafe2be8745856caae81561573508abe81561531d7899548bcd4248b614f36d8bdb2f68b0d852c68a7678681851c01a117614315a9c85))) (q (q (ReplayFast.packedGroup 6 0x3be4dc34268ffe370a05e1f764cf36787263af64cb367872684a64373678ead2b2caca90d64c734c8e25930ccae3af51273738aca44964bf1ef8be192eced619864b7275903e40688e992cc95a7695dab1c99f15412d02641249cf208901a41a89ce76a64af32aa4512d5cb5635b60b32c8a0b192ac6ce1084da72cf8b52369a3f9815ca2a8154cdf2428cde23f5ea77a99f8d03ecaf20c98dce03e64a7596960615d96c5819c09e81964a36e88789927cd8637686f67d5649b16ea49702583f1924c19a769648f025a15d922c25e1576487105841a03186cd21fcc2e118487721d8a4e21f648328a9ec991fcb262d18d6d91ec0b604664772c98b4635a64732e9a39591bcd9e3ae49eb27a8aa591acb962e689b982fcaf282f49c3208891632089c23a4646730b8459918c91687f645f7659ec9916c6ba916a45581ec1ba81e645b0f4911e3ea8591915cc521ae8e21914c95e240644f1ee8909782caf61ea9e09912ca322ac8d4238764471109c15910d09a836643f4318c8d449e4361ab8442449643b1bc912990dcdce90b643334c8e1d449d126193642f1aba17990adcb670e847a74b642732a8de63ab9fba39c63cb255a3c9766c7aa20f485702e811d03ecfa27658aca28a8d32264885603e4e1f24a875e7668b0d215c85638761a72c9a1a5908cbe6205641f1a7a41b110864d905c6f686e64134438315903d116271618b360a189825ca52825640b1578615901cd8a3619469900e40234d8d3250d64035108d4253859f768299da11a99f58ffc4622c983f18fec75225f8a1d7f7ca420a69fdd7f9ca2a7f963f713884da3af63f3150a3e58fbc9e628083158facb262cd8c0d8f9c2ce09a63e30b580cd8f7ca460459f318f6e2160fa8ba63995cef6169cee10d9b355fec9ee5fe63d71ec80cd8f4c8162028b8e77863cf02d807a04763731c68cae8284db33798cae3b58ead0d6d1327ac864903ec9762af906103dcd86406835a8dc400303d800203e49c736c89c637063cb32ca0997f9dfe637060bf0c9a0bd8f1c2d604183158f0c71675763bf2bc88221e887de3fd901a415835b0d688dd8e9caca1d79ef18dec2ea1c883798dccaee5ee90568d8ca5a3a263572a7836d854cabe854614328ca14113fc15213f48f329c88f17d0ca327d04f832898f818bdc7068bd63470b7836d1fdc9ee1fd511b2ab9119191cba2191633f02083e5816c2ea8165f2b1c39f29433cafa43341970f181951deca3e1de63371519e113a2cd863a2632324189021eea1e9364cd9a3649e2661c8eb5782c97a7825ef334c9ef226448db24787a223648f305588f17b6cd867b68b1921bc82221b63130cc8afe37c8ade2a95acb0cc836d5afd1e23b491d93e1d6be592857a5d0499b2888ac234c8ed23e18999620d1323e88b195f7d8825f7843210d9ac95c0c9665c062f31d38b522cb8a4226b9dba0a98d6d0bec2fa28762df0098b2e0fb5bd72a88e71620d8826f5842a6d8623725b970171be23671b62cf009804206181928adc96a0af62ab0f39c5a12199317d3c6722a95def3cf835161dcafa25f8752582cd9e582570b25382bf1d387560af57031d387520458a4620256cb25796715a2d1da3b391e959cc7561d4a0e5582c2da28755db455839e45955d746a875e46e55cf052846120fc1ba20f88fd446ca222c34e332559119191c9a61e546431918a621904e233888a5238c55cb28c9f4d56ec79622c558700a8185556c01600a8189555c38a4c6539f0248b9a77b521324b949d0e5c3964814c9b3298c9a2d644b74e78bf6513419f12d85122bf819e282d37648483a24b1419f12d955613384e62828af68dc819e0e594c9282ca0a56e555712d8af62bf95564db94ca14483964905557555955a12d958613495ca135970a2348cfa5c0555755696ca12d970659c84868e9955658a55875b28a8a2a1968a1a3a3a611d9585556cafa556a2b5571e2b24e0555b1b78a8a2a1955a571a3361a28afe4dd8a8629a89ea16785a277e93724de8ece5828e6e5d58d324df55c7186a345556c6de12d86f6556987651f861a0e49291556c7021b78af62a28a868cd9456517868e13584d21449232067892657595ce3a08d065764a0b571846a11e847656b95d28ea955912dca8a2a184b628286de1a3a2cd282c4b62a28a862818a0a28389ea8aa868e5a296ca11da3a656062ab12da2a95c3d3f24ff8ece4fd56e72f38b920fb8016107569f30e867959cd5868c496c912dd69e2a28a8628389ea12d814a115868a167a3560c5823614544b75a783c62a28a868cf98761a285468dea28630b845e00a80423338cf633c84162818a0a2f88b5a2e58c628c896e68bc970e576967212da2dd8bccaf62bea2f28d8a3bb53e8c82533637b166957d8cfe2ce11695865b28c2e8c4c48e5c162fb115845a006a3a1566c602105557f8de957e5598486566569f2be8afe1d0861a8cfa3115a0c14a5fc566b0f283c61a45667599968211c96e1599c46a121969d) (ReplayFast.packedGroup 6 0x7b0896a28a8d322b08af27b4930a1c487ca36b90ee44097ba423a26e0d7931a7fca4f64cb47133608d864cb8dfe1c486623af8caa334931a2479d1d7bccd322b08af218693060b18d8a1f29ec32fd92e11f2ca2a25d8dae7b090ee440905642387ca2c35ed328a8d322b09ed23d190f24208dae89b931a20b89de7bc8d8692b932d7bcc32606681ce0d986ee4bd5ed33738ac23e886ae389542303e896a8d49322459915e1f88a2a34c8ac2262811629194224c182da186831635c930209b9ef27b2a1423609d963d8932e43c911e2719ed22f9930a2038dfe1538772959542334ca3351f8e3521f88d675368b570e2931d1f8c0fa2bc896a7fe8b561f88ad290b8a36359942250e945e34d86be7e282c63629f8e53c90ee43c8fa23898a5a415879e1e8a12384894c9508c38a1f84d6703e9ffa25a8b561f8a42e28d8ad68bc8a420a99dfa3498d660e291c24ed945e5088d8a43b90f23ec97ba3e89f027aa9e3a4fc94f28dc947d1f8c0fa25a8b567fe8ad68bc897a4c8915e4c18a322ad8d8a4c4a4324c08d3617b9f8e4c2a14e43b891e5ee931a1f88af620b8caa37f8aa692b9f960ce83360308a16896804d90cd3063628ab628ca5764b890ee4408fb25ee908e7c087e289b92f64c6a3a7073a5212d5c7fe0a882a62d55ffb03e896a18682da896a3a62b48b5690c8a367fea45650e93b61afa52a7b690f253c8fa23679ed251fa45b1c4a50a19864570e2a3a57fecd360e294392d5ddbe86b9ffa2e28b5590ce3a690bc38a52763a70b6a25a18680fa25a8ad68bc897a4c8915e4c092e22ad8d367fe931294a90f24408fa24239ed289b930a4c6a34f2bd882e89ca2767588aa68d2e1aa7805ffb2908ad625e87fe1db8116945829a2028a067879d5620da54526fd7fa94c88091f8d3067aa932d0e4c7a224487e103ec9be03e94da28a8d3225d93222b494b60e492a62bc9ffa51782c6362a34a25b8116291a01e2f98dae7b090ee1d690561e788098d2cd8a5368a2a52da3a65275ffb34c83924a982da7fe949e0458a460c5861a4ed826e91694397feca2a34c93222b483924a9875e2648f62447861a915943903ec9be8d480fa412838a4c79ffa4c18d32045a3373629ef103ee35226f80fa412c38a4c540fb186838a0b68ab628c93024c79ffa03e8116291930a0c5826e84f9eca412a56d7fecab628c931e90c931138ac71a76049bf26f9ffa50e8d360e492a652da33652d93b634da52a271949e2f98e297fec9be0e2a34e4c5930234d9ffa8cdd0f23e8a45582fdfde0135ffb4b88d36271a52a2f9931238ad0ea09ba45926fcaf238aa34a0c78ad20e28a4218682a647291c252d93b65178d8a82f947e8fca58643ba072508949e26f896e04590ea8f1a42e82397fa2f98c06302880a2719d621df8d26013883e53288228cd9ffa53c63373aba33661c658751793b6960cfb295e9f030b186fa7c0642f33f90e982fd1c24728a422b48dce960a072508949e26f896e045a3c67f797fa202877e013883e532882282f911290b65833738ad243c8fa290b542381c9f4a5278be643a4e2b0e4932249d9316457916628c8ab6290861a95d930643b91025ee908e7aa8b0e4cb892a24593124c681167f78e294e6d42a4e6a072508657f34d9f8d95ec5124fc656f95b89d636087128288c7632aa0624c6657718682a64b893067d2a0722f990ea4c443930e483824c8512f254912d95cc96e205656f361932d959cd9e1c4a56595ac38a4c0656761ca0a1958d30a957c39e4a462932fda291956c3924a665570e293117cbc2c60d95ef32918ab628ca13e7bca14e09b875a2439f2d413c97634d8ab628c8af241340fb25d8d362ad8a3203e504f36282c67e3a14e7bc90ee1f2905503eded603e9112448908282f904e2c3884a93e655324a9499953cd8a85350437fc9042920654b1e188b5951c9661db88b5950ca46259881594fd7fa25b880981cca3681c63f30cda3f18e8c08e052a3a2117653b25a88b98dce3721c69e9e16885b611486817eacb2e0134e237ea8e2194dc82e25488bd94cc75a7f9611b28aa119079c0be07965031d7a50281f652f1df910e877a1f2028607f244a07d920cac2920652b2fd89c586bc76e045a1ad949c9fa2a9652320ba4ad947cfe2431651b7808aa5812e04a421651320c84523114d1735c8a9a29d8d161e0a511945ca9a29d9dbe1db8d16944cb9622c650f2ada14f28ca14d933ccae9336037272a035794c9ae7949df938ac96e32a9da61ea81ba070880a1df804d213c84e38a650b338a0a1941c9167e164f732aa4f58ccc7028cc6503412a4f993fc75e93eca2a2af89917f6cda27f661eb041a1e993dcd9e1c4a0a193ccb9a1e250f73b590f593bcde63b58db21cc8eb193ac7aa256a3d1939cbf65274f933578d562d644c73e484c57b0ca2a7b064e332c8901937cc4221064db2469d8d935dd622a964d33ff87dd83adc9621a9961817c71a83a5e1f1d49e1d2e1cb9a2e188053becf0a)) (q (ReplayFast.packedGroup 6 0x51794da14487020b18a2a9084f8f8d48492291811603e80f63d0896a2bca4564c18a2a0b185124bd86fa1dd932e7fa92e11ddcde63b587753d0cf3a8d480f603e82da1248116291861a0c5826e3d08f4e3e386b60e293b688e94d93e3e1564c84f4f92e86ca90c4f438d4861a95a94393cee35203e9e82188a35203d80fa2b7896a31a82da8968a4212481161db9fde20288b220d9e1e47089cb0e2915d124e55652740f703d84922728f4e50e93225368d427c79d9643c8f3794a93b5375ca020b59e79272c9ca03ea352374de8218849cb03d89ca52d4b571ed8a1d272cb568d480fa2b68a420b6a25a12487c67bc826e28d80f627293b64c894f20c78d867de90f23048d3f1ada2092d5c0fa8d48a4212487c603d8d9e61d91c23798a422b68f35272de8250e40f74128f3a03d84929128b5503dd04a272849224a8ab23ce8f8e0e2a40628c8b0e421909a41f97ba3ec8f424cb9306458915a1c090a60b19f8e3a485f22988a5e3758dd234f8bbe0d980f641c84be90f4f8f28c8ab2124892a2c3a35203e89ca421838a379909a2908ada1f18a324c19f8e3498ed68344f3b3d3a569272d04a2aca35212480fa272a2b2361892a28c8b0e421909a8a48dbd272cada29082da25e8afa3679876287879e3ce904a28c892a2ac8b0e27290853cecde62908ada1f18bf645d8f373b59dc283449cb2908dc1124cf4e1889daa527908a3d3943a52d8f36272a3520458a460b6831609b93b64c894f2361831e14493f205d86b60f487068828f2e3ce8f425ee8f8e0d98e9212c84913cde35276a949e0458a460b6831609b8f4e4c8943a42294f252d831e36185124fc86b61c1a20a3cb8f365ee909a3a48dbe3208be684d94c976ad08a9558f4e1889daa3d3a3520458a460b6831609ba1770e2a1574c7932e4c09fbf350a1417b0cd267e35dab3d386224128f4e0e2896e03ea3522b6970288d82da0459fde25e8a464cb915e3619daa4c28df214492f61c189c24c68af67b0852e070a3d5270cab22705dab3618ab228ca416917a49d422d08a5278f4e188a35229181160b6831609b8d9e4c88f4e50e94b603e8de68d483563b5a4ba76a9fbe3ab90f64fc94da31d94ca06a8a2a8559f1e208a4b5422e3524228116955508b4128f4e42285da188508b03e8a3290ba49285f80fa3b58a32379a352367a4ba76a8eae43d8c764228a467cc826e5558ab228c89167d08b0e4f4907e06aa175422cab24f8908a52564933b58ab2379945a367a4ba76a8eae43d93ee31d94c6422c1aa245a18e4228b0d90bc0fa8d483567efa17f0e293057efdfde2908ada25e8ed63798afa367a4ba61d8eae3ac90f632485f67ef803e0cfa17d7efcde63b5a2067ef9e1378498717cdcdda7ba4f4f8d48f4e7cda42e916d3b6362a07296090ed90bc61a5175f370e28f4e28da3527cd931624aa1fe421909a81c92e17cdc61a4c14f4f8d480fa7a08af23d3a42e1869f3653c945e1c082c65368a2a0458a46186945e25b8512908d3f24ed9feb4368fb27fa90ee1e7a4227d25f370e29f353d3df363d3a42d113de02113804d867c2ce0a583153d3e352045861a03e8de60c79e820d58ed625ba45a93b8db280e8eae1b78c7632a8f4e0e294ca51793b64fc82c606aa19e7c04f4f27789d6362945e51494564f689163d3645b2918a12823829e8f4642f90b9f3703ea3529158a2a7cd932e36193164c893121448116291896e4bd861a4c182c691690ee41f8dbe87fa45f2f9891684d9319916c7063618f425ee8e923a28c763208a624c6a4920d95f3703ea3529158a2a25d8af20d5a45a4c4861a7cd8116291896e4c192f60b18d8a4b89f023ec8fbe43b906636f879e908645b7a0a45a27c8a124c4811625b8816202a08e302a169916c61a93b64577a0931d427c70a42764333798ed654f5f5b3798ed61c49f5a3ab50f737990f58fcdd5606460db349a0d9364cd923ac637320ba1a98d8deb219363374f9892a4f863172e69de184fc91653561234ed83d250e5ffb02582b97b2cade7b25feb3618fbe3ee906644da3613ddcfd63dd5f572618aa57bcc9ae7fa9df903dca361e880f57bacd867d55ed302583e57b2cc6a81b5ec30139e027558aa60558245747c2968fc570329182a294b54230f283c2185504f09f9e5d358c3ca0f186811f8cd627ba47777c485b654f47133b58de67c440fb03ea31653b40fb1c480fa1f88a2a34c897625a8776413838a508945e362970243b9f8d5c0c2c62bc97ba4159eaa1e787a284894f1508c7e21c4838a28a89be50e8f9a3728dce53c947e36bcd9e91649bf186a3511ddc0fa25a87128d487e228a8d322b08af20458a461dd838a51782c6362a01e2f98dae26f90f209ba45d1dde352291811603e970225a87121f88a2a34c8ac226282da186831635c826e84f9eca3619d963d890f244789c678e8be620387721dd82ba011825e0e294f251f9e12959504f90b871303ea3524c887e226294224c49ef235c93024139306) (ReplayFast.packedGroup 6 0x3b4a50d0e1ca0a0e1a36e48243870e1838a492457300a801a047456b15c858269b858615a9a7968dc3420d198d915cc57268d9b2615f9af568dc56e1629b0515cda3668e85726925a6f1609a6e15e9a89160c58e160857671859338aa9c5a64c848e11e98d101bc07601b9a99942cb0a49264ff01c876993dc23601e9da1935cb7e163806e0f764b72a8837d838ccaa7a7a0e1804cb8e30341072919e1e0138106202528302da1c108bc22e3c9c32a0db42d70b581be0db49670458a462b5876e1ff89665c0880a0a69e1e05fa01139ed2a60e89205353d2260e894390a3c24e2638d120a38e7a353476b0a38f261da428709382850e5d2820e592a5927e49e92d9a4e15b9b0992dc58215a9a7d927db2a6a38576719649761187d67286493005802e0aea17d77bddee414645f096833d4cfcaae2ac8aba4cf613b362a1392f6ca322f6645b0548465915c71e0cca03a7608a1a5a7837d8a0cb6a1f580028a0876143ec6b237390f9913de3a447909a8465fab0ef9faa0fc643f0208b920fc49db27685f190bc1521156423261897a0ae6007398a005904ca420a8a411881cde63b585cd7b7cada8819ede39945d3174a495905c0aa01581f603c63ff2d88bba1f68c018f3cb6a428a3cb1d88fe23d963c7038892e3b85ef72909ef530fcc3e11848e340697ba238625f00a841d169c5a6196a25e157803a8ff637316fa171830c6ce8304f1f30f84590a2cf1e0a25f032ba8ab282442ab09682a935ec97a2608d79275cd8a7c048e323988e22758e857a6ca160db5d6f32c9d6d23ace927a688e98d8c2d20de634737f8ead8acd30250e838a4d6450318085018a4c656115625f007801a19684622d1855d88ec7d61d845031408415310cc42117613b28ca139887d4e23b294e523cca36897454b2a788f10cdc336152586b2889869153cd961536153289a15187bc21e8f3617f291a3c585dc32a8d160e725ea21d834cada8344f6f0b7a1ed1fbca261fb4ba32448f6d1f9c832311449320b8df259a8c6a253a0e61248e762e887e5855c71a82860fb261898215660f753e8eca53d60ef20ba44d839ce06325a0b72bd882e253a5267e5604b2d99e5d766c95a7665f7b3029f797fac6ee5125fe72ad9ed57decc062d65f57066a2797b9c97e83b5e9732a915979fd23a249949579edaf26dd847e63e5dc324d891e4904b1b2ad8b1976acc6a25888b1152c54a8f95d7b4949e824915d6f0739bcb254987720b89013fac91e4fa4f273c98fe961acaae26456332499455458c82e25388bd456c82e83d464725e8af620b894e89d864543fcaf67b947871e189ad429c82e8f244932bd882e253a27675e8c6631784913d3c82e83e4f4328480cd3cdcc021d88a4b3f890ad252c82e252a09926fcd4293f47e72bda276124464789ca4d5124cb5a7589e7d0d7c82e253a0e50afc82e433423b257a0e503ec7b643040f703ea35203d8ade12489be0d780d20af943a08e83064ed8bf64c8864653687cb3508a49191d3b62fd8ade2909dfe26b8d261d687e61e894ca20b908908ed3b62fd91c247280d205f823a08793227af86b60f4a22a5368a420a69dfe26b8d261d6888a1f9879e1e88f410afc2be3d389be124a56a0e292e22fd8af24c793062ab8d420b18d8a1f242bf3d3a3520d7810a26f849203e80f63cd82be09b87c625a8c6a22e86461c4a1750afcf363d3a3520d789be12487c603e80f60b6810a2b7896a31a908a0af88ba2a68a9e20d87962cc8ba27af8e7609a854a1b24f4f26f86228d4835e0c180fa8d480f6124835e29080d22b79dfe26b8d263d38f36422cade7a54f4f1d68a3620b8f4e1f98bf64b893ae2ae891e812a26d1f9ca3627190fe1f94f4f20c882e2a0874e25e879e1e891ae4294f370e29089292df1e76590f2271435f26f915a50e84920d794da3508f3653689be50e90f27659f1e4c8435f0d789be188435f03da35245691c24729fde29080fa31a896a26f84922b782da89683164ed826e292817e0d7804e1e8a3725324a4b0b6a25a7f7897a09188be22e8a8220d883201380c2429435f2fd93220c7943a28d8af20588f4e1ad94f23619f7a43c8c120d48a522929eea0d7a0b5456c9be188838a03e80f625a82be31a89be12487c62b7a3520d5908a09188ba22f85121d69dca2a38a8220b883620c81ee005803203080be42987962e392e22fd90ee2478b0250c94c63509fe543bd86a6d2842a6f250a70b68a421e08a1e3659d6d422c0fa03d896a0af89be1248a362b7817e0608f4e4c0915e4b883e64cb8bf60f48d869278dbe4c290ee4408df25ee908a4c68af620ba1aa0139e027d5508b4238d8628d8af224787a289b96324198a520d78e893e3c6aa51f49bf3e389be517a45a1244f8f0e2a35203e9e8203d931e2ab89be4c182c61dd932e9018c6a1248a362b78af24b88bf692787ca4c28d2681b4f4323f94c93cee36244c44933d086228d4849229181163d080fa03d896a3ce8af23e387760e294f2)))) (q (q (q (ReplayFast.packedGroup 6 0x426908e2c3890e2018be636f51ef80891e13a1cb524768b2e1d5897e8c48d6a7838eda2aaa67646ca03e75491fa36191ee3a1a26d47bd1f247b603f7838b4a2cf8cc21c584ee86c5e0f7a18a1a80f8ce2783666f99b9e0d99dcc0e3b0919a5a2a67380fa66f2869e8599ad07e7bb819a23866670108036960a62207a643b361a439998cdda1ba912990eca323768ece90e52030e8924547ed1fa34c920147ccd3247c665f34c9d51913cd3238962b729196097e0c8c208f88b16f0db7666d846e71356bf071a59d575cad68bc517b25f875229096093bbca422b689ad303cc0e997914d374cd329134c0f47291da46c8c0e5a28dd27e0a6623bb4dd32478dd13bbd1da47a8d86376968a28c912a1ba86f29994c0f46ca36a3038dd3468a2365764c0f45e91da2478bf630391e25af8ab689a90824218fa24268ffe7b5a0723bb918a46480e61869155303cb2e2cf87c6303917a4768bf61d380368ada2067d9919210891820fd9bc25758dd218a6667464a5d24605f8303d9171389ce263e89f81998caba4595bdb0ba8379173c72a17382ea92d4e1f2888e1d67bdbda6f388d267b665f47283a2459665b2a88e657b9cdf22bf83327b9662f290a62d995ca922a18a1d3bbca2e3bb5bd729e9bd5992cdf299266531448385993c3a249565f397ca0f654461178458e71992dece39c65f353f8ed253c60271379dd57cfcc1697c45c702585c60f95e1b08687da0005a9b2d987d6786541f7289a9a0d3998d21ecaea208906a21e43931e8875e20883927cf88dd506cec67fc8d3280954175058ece3b4941d505d41a3b29415991c08204866430d2834662f5e073d48621270c6fe270513b0db8a9e781502744e902681f663f1b197b198ec1e23d340eb01580e998dc28298d50032a9888240065c3355a5c198dcac6361a5a598cca9e22c662f0a989b598ac72e071a36121ed00a21e66270b483720db81c61cd66230b4a3c1987c72a91b61f387ca171830ddde830661b134a42d3b9cee63a5502f40b8695849cade84945cb172a23d985caf628766130b090d9934d02236aa4d168ac06268a660f3248c452e8c75e2e8660b18096611e3c09a1e346472b586457aedeba1794d9b10696623669dc53f2c41a8bf84162cf8016206433f3f28fba179404b010804a0cf9ee5886c28288647ef2af87ed981e21688f8e69886cac688661f788fa1f60f9660339c85b639961d72b68de687565ff1948596155526712880b249981ae3c58f7197ec23e225818d4f5c0924f565f72e3a0518a7c4e28b25dcf2eea29d42acbb630090aa77384a6428629f300a29e49965f32ef88d206c8c8e3f58f19966c0aa0188b721f4a2aa081a5993b7c3b604e80aa3b7476b2638b72093828e314876997bca4276e62a310ca2a197ac2221378515979c07a08da0a58a8cbba1f58b728a890a1786c07278662a710b8bba02ca2a5978c80215c45370938535798c1427984bff2ee8bfd977c30618b65db021a0cd975cb6636a8bf9496c862084925996ec5ca85c429326380720938d1215f829130dc1da30d41e713781e5854e5ba85461f7027a1f5810e05a2a8a041974c1c68de6003320a001973cc823768e8d972cbe62f66163376a16189ecd8e8624a533b38a322478a4e89e901a409907e44e8b0e2948e89293ca323618a5e2939129971cd8686265c337a853d85ecad21b0a179862e26e3208e8741f901a5ee8e8623660632b9a062862905d96fc6f290665bb40f901a81f64db0cc8aa5806c716806623b2b3816a9365d432b68aa508bc2d2607822e7af5d1328488096b0c6f23208dda3a545d32e985d168acb6a88e5a1f0cc8dfe1c7868d686dc066ec84a26815a176859ac210c90ed685c3ce10d90ed2ffc4028a78bfd5e5d796687579f68a9a1a1f5979d624d89275087d674457975e587d6685580b70887d66025b3b1f59b3996dcad61db88b196cdcd270584a66ef65af1cb81e23af8a9a2a8890a285837d96ad24a3b29255969cd4281565a30f283c61a5604f813901d967c2d20db659b3fc8f0603b65971f59855582cafa582522f10b9a7948ad22a48b9245351e40253d94de351943d1b9d3de4d586e64f64dd70b682d21cc42cf0b38dd548bcd3248b65931988f1e8898ead963c2220db5fa734c9e3a7e9a481962c32e0db47ef24b875e1fb612f318a12d826cc96826647b0c1807e08aa47914be486183852d961c65a15765830b49ac995dcbf62478bd90d6c51e0d68fc5906c3221aaa41995bdfba3339dc595acdce1aba419959cdce1ac832219265472a8a0590bbc2ee2d66533032841d94bdcce6caa52711c9c15948de9e771651705d9975943cc662d6510f4439ef191ac2ea0dc5f371bc9f357c0c91687f9f0241f60d71d2a0d58dbe46a26e9dfa22a8a3e81462ab21787d21d85e4f23489396c1c9f61839b05716c5ae0fa5b0714c84220318a1d6a2d3fa4fc8ed24fd5a7b79383dd484d2124925a6f0619a4b051836d282c922532458734c8583) (ReplayFast.packedGroup 6 0x59f96761a4834e0a486ae4c342b757983ae58398165a3898e0ad8a02279831627e89e60ad8be6204952a5a387d625e82f64ae42b70eb960e0208a962a4897a29ba3725a982b6579a37e8cf98162e785ae166968e5a68e7659f96761a4898e38682921aa948d0adc08225e898616e83060ad4d4b021a3152dfcb6e10b8bba30043df186a4910ebcd4a0eb90b2438956e3d6952a0178d7a2dfa3ce0f78f5e41e8cfe5a590c68ef4f5b42c83ae3528d7a2df8d262a48a6e438956e01ea5e633d8ce256d8e765a88f5a8f3a35269e965d438c48a120969a394967d42cc3ae3528d7a3498a9229b90e242c8cf639d50e333f8d4942cd69610b8436597952a3d6c3ae3528e525a68a9628091f697a82368d043af3528cfe5a583ae43891fe5a48eda5a68d4a33896a230590c635e8b7e2a489fe39f8ebe541a2aa59f90b23d68f5e425907a321891e30055072a489fe10b8436597952a8fd86025d251ff3418d49438ccf635243af3528cf60eb50c72ed8ce25a850b3935848a579956e41cc5b28d943af5a68d7a53b8e1a59f8d4a33f96962df83ae2a4898225e89fe3b68ce23418e7e5a88ebe3058bb6808967634490e241c90c642c91f7122956d438d1fe34c91f542cd6923228c8612688d256d8e130888515352d6aa3848d4a385e28283d94e9352ce12385967e5aa8d7a3498a922a3898225e89fa29b8e0e3998cce7c48cfa33c96a25a488fa5a58bb636a95063a09686808967635290e242ca5d61f187ce93c968d541d4d6541891654453cf2c293b5384cd7a3498a9227f8a6e3ab9f4635e8a9227f8eb23ab96aa3338cda5a696961418e1236a93ce10b965d39ec7d68334e175aa8d7a3498e1639e8a9229b869a39ba3065aa4e7b8aa8a9227f8cce3ab4d7b5a98e7a35ea59259f897a27e89e696b969233c9696120956e4e7968e20187ce17095e60d1931196bccfa39e65935a98e7a2e5a56f260897a35d4d7b16d8d7939ed6a68aa967e5a6848a55b85b68d98a96280a56e39e838601ea0a60db4e7b54a95e628089e60c582f639e927595bca9628089e69638236937c31635a642715c81858f3c566163a36657963c318c86d58efcc0234187da5a46367022a42135ece5a35e63532a58a02017952a08da0a68d0c36e0e163138aa964611e960d8aac48611a969927ac9e627a46871d8868624e5fe70819fe57cfc1fe7cf5fe72179fe5323cbbe8af8f76323628f21a971135ecb9635e5d4721997191fbcbf61fb5be76f99d4610c98958a0e5f23b38ec653b5eaf2899ead3aaca123aa88f9740e2826639d022199d0d496c7d249648ef2bd89fa23b8aa58a0e28274b886266d6283217886a66761e31cca4361cf5d7375c87317d3c6767d35f3f02c9f3d7f9dfe61f48fe640c9e4d7cfc4be04c9f3d84cd96e6c8848a731439b4a9924a0e6932161bc7d661b47671f587656c1ca1a6c160d33b5a56d833c0628f3609b018a281124cade1245f5b5c29f590a4cb7a0a4606b37ea60d293cece293603f367a5917f9cb728aa4d4b15e8d49387ced27f94ab32ac8e1d141c506982453715f8535808c5f697f5e2f20ea099777ced678b454b2a3854976ac0828dc5d53057a4dd310c15e310567359c80255b2d6ca009570b5c2802513cc4f27758b368a34dc328d8dc16e0c9128ef44935c28491273caea27355db3b5a425427ca428344b1b2b79da91d1ceca2c64427368909d031c74610980c677751fb0b4a25a7e651f301ea0a5153ce0215351ef02ea29d437dd3e6dd843662345eb02585ba0f945ab024939e22aa1e2833450b14285e9099c5aa197826643751e30108ae2937919146cc57615f9b811e1cad61e151ab16b9181468c1c690b51932bf8aa62808371010c3c600680420548819460c3ea0f98b2600684613a1e42e115832e0dd411329181120c54dbf4df8da74dc8d324de4d6b8d4a341303ced684c4b4b32fa5ad2aacde63b58eb5009c0268d991c925fc0f60e1402700991c90b0cd8a0b09055009d172303919a2bf9e0e00995da0b48a423d48da51d3cada7b94027476897e0098b522cb9ee635a9e0e3b6a67645991ba4788d321d391820e7a622455497f78391e91d3d1b22d28b3e1268c823309d51009d1b2476a676783874e47a8b522cb8d6a3b6802627d8b4a2cf91ba4788d328f08cc24608c82754474f00989f6783833299d91da28c91b21d5897e8c491aa45991ba47aa46236190827659f1e4629f2a46489c246087160dc40270099e0e99d91da46c8ae228c8afe46a916646ea4624209d967c7918a7ca8da60b4839e45540272aa9e0e99d91da46c87562d4897e2cba3123b68d6a00991ea45991ba47891a234c8dca247a26e74c95ca420889a3e8a06a66f40272588dbe7838afe46c874e009875200d880a3d48da60b491ea3a19fc60464e87320918136fd1da1d5897e8c49e0e2aaa6761d380262d287522cf80363a18dbe33089622029fc6999811936fcb522cb8d6a3b68a321d3875275491fa36191ee44d913e)) (q (ReplayFast.packedGroup 6 0x34f430b3489f6d0bec30a90882f957cc2822b19dee7c7481b0768819566c3223618ece3ce558f072a45147cc07a47c9a6d55bc3223618f39554c3223ce5543115a42e056836d3cecdda11086f23cea10126ecada26e553b87c9db954dcc6a063551300e801e0615503006a2214f2cba68374f7f2c88f7d4afcd2626a52bb81092b714283793a2cdca6208e8949ecb222cda1d1151c54634851ff2b5a0ad47dca467f451e32a78a7a060895207288b602182453a6cd322ac439720b9f750e3c3963a683a60e39375116c45e310845a0ce8aa53eac25a91786c60ae46e71b98faa1b886fa4d84fab7fa935d3e9cfa63ea9ada11f98dd3eac48a11c99213e9d97e6cb846e7074ea775584053a8cd1a8084e9b8ab83952dccb7201a876107ac15207a4e2f3368ce62054e1f3af8ce23ac4dfb0bd80ed35ee5564d9478b2878a6e08c822208a8a8e1e2880a22d8dfa35e958e5459596562885e3874d7b9958a1e1e2822a08c880a37e82222a38a6e22d851238b8ec23a68b0a35e95023a8971a1f495493a8cec211f82b65a7867a8fa8d093a6ca6e08c822a2a58a8e25e972a123847e12296d60ad963617185ca5a781520c58e6623ea2924788d6938bcd7a38b8cfe3a6971254e97261f594913a6ce9a54d97161f6949138bcd7a5c895525cc8e1f1f4949137ec22208c8a8e29b88b608a8cf68a18cf20ad8dfa2e783ee025831638b8ea23879722554960221887d20bd92b53a8d7123b895f25c982f60d087d649e4e1f3a895365c595ee2c287da3874ea32188e9b52487d21f3954138bd58e545958a568955e1f48b0a387c2f64af4dfb2a38a6e22d8dfa5639516562956256895921f48b0a10d93c937ecdfa11b951e58d962e1f488622c2950137ec46e595478b1448a1e29b8232088822a2a58a8e260897a8fea6561e288be3338cf22e68c5e7e588161e58016006802207b8b5a0dc959a2f8478b605822208c878a3d68e1e0ad8dfa11f846e591478b2a3898225e8cda33c8b8e387878a7788c460089f79387c97a08c82222a38a6e22f851208a969e054a61a19e88fa2c99de285a80160c581ee3d4862937ed59611c956137dcade22f4dc7088a1c1353dc32665846e6d3479b02b90a21f6805a1e64cbb37d8dfa32ea1d117bdc9217b9c65266cdf637e9872874463f829801687045ef18f9c15164c6e20fd9eb9155e40e78e438347d97ed031c0c60e08aa215585da18942770a082764a8455735aa05a4a3839e517433f0b6a0c218540c71558a763798df655b82a20a68dfe922826e290a2f235386d20e0833e4ae86b20c88dc603183868b68d36266937617b80f65178ec293293f21bba1221648fa63f0a41d266cd361ac838a387911e3ea9352216c3d216440c71ac8dfa37f8aa22a68a9229d8afa0b4a05a7f8836e3a68ea63a8872e76280c691680c221683a2266924e4749fc9266ced284ea5b24f6485b51793f21479c5e47f9b9d155cd4e3798dfe1b483820cf92ba1ac832237d8aa22a68dc629d8d4635c96f25ba885a8169fe21558e9a7189cd6544851e3b4945d216c3868b6885a4dc93760a08999216cad20e294da0a09f1e40f90523d8906a3cf911e0d48e2e0588c4a2169e9252d518b0e29379353cde650f8d4e3518d723798dfe1b483820cf92ba1ac8aa28ac943a7f88ed25834d4f461918a0e08df63798aa229d956e0a682a28ac8d4e579c2d20b59fc9544d43e14794614aecdfe0e0947e37f838a57993610e0c3822a8833e37f930a4c093263b0932284e9306816846725f92c50e0d3020cf932634d8dfe4c286a60e0927637986d237d8a76119a48a55b92b9119cde60cf8dfe1b4838249d93024c286a611993024c98d3629092bb4c88d7286444670e092764c08dfe4c28de60cf92ba14793060b68d9e4c986a61b48a922bea4ca4bd852e4c886163b486de11952bb4c093264c286a61b4a35a71943830e0932109ec27a4c743830bc833e37f8aa24c9930a4c0a13a4c1a05a35a433f379932a0e096860b48aa24ae965e3798dfe52186a21b4968659d8df637e8dc69878556519851e71795121b7872e75a833e4fe55135a195120e0568737994ee379967f0e2937d4e2cb8e2e29db90e0d67e0e7968659f8de60e093895a1caa2816862559fcde64ab567759d8ea63798aa24ab967e7f8937d59fcde60e294ed59dc39e37994ed597cde651040c71b380c5583ce9a73555e72a8a05a188433f47f833d47dd1f66ec55b77af831555bca42794552b0b48625544caa27f8550712c864d523c4a212c9bb94aece9a0dc51ff12f84a667ea45a6fa446737e8dfe72486023a99bbe734a5b212f84660549a1147dc4366af50e31c5a07535ecd7a8a3972913ec4fa90b50c72a489fe3ab8e1542cc5da18a4f5f57d973e26397190ebe24a0eb4f5b25e89fa279a31693c80862054d7b2189d450ebc5ae54b42b70eb960e77496a60ad83ae17a960d0adc3ae5838a962a4897a57998165a3898e0ad96962e4a39a79b9c5a55b859a) (ReplayFast.packedGroup 6 0x1b79f0d8a4de1222c628f2b18282969435b37683590a3c0720a35fe723ea32176bc17e76b5e2f381a5116c1c0627f947672da8765380ca026c144ff10ca3fd13ec4fa13f4b2f1d48b2d1a5cdfe1a54b7321a8b71151ce02151450302f85011e1ca421e15df32559e2d152ca82152444f358844d42ac43242a42cf28382cd0d6c6ea0d6428f2de828d28ee36677c42c328e82c13f2c3c23f2526704e92658a0cb6e8a95d6712c9d65685c0d26855a836a08342659622316d9ef5887cda2365602b7878815365ca12365a029875c8d212f8c8d874c02226661c31cb8cb5866c29a0cd48f781088f60de61931398f4d296c2da1c88a59848cc6a258a00e96d61137c88b5176bc96a76b60cf29082a67bd8b521689f212d5caf63688b55803c8361ff876e258829a04155b7208a00d2d4c2d260795b52cbcb2e2d4a0cd834e0d233e967177bced68754cbb1d4875677b4cb732e8cb5840e0928de60fb758902e2d6607b81ea4b1803c91280347870a8878583dc3321c5a5a243860df3399cb50bbdd620bb60930a682a2076477f1df89b520fc83e0035027320902689f558f31d958d7aec2d26078afe0cc8df283082d62a99eba21048ff23f80250e4ca262448391764c1c60b49d912bacaea8244f273c9800d833cc9a1d5a11200940038658001831dca66c5842e6eb60c3072a58182bca1e1b3a53181dc1e246e601b1c8a46906bcf1606b5f871e889124069f857d6cd5e31b89a9366cd9a6ef4c0f3039f5a2aa5feb3f086417f2cd9e1caa5463874c0f37f8c0d7ebc45e00683ed2d2c0b607a481b1cb8b4a86880262064b4b1cb8b4a0788a1a0de5fab1c79d817ddceba3ad8a1a92d46971c783321a5567b59ea58d220c8822268aa57d6ccaa0095e932a5836d764ca7a0db5d8b09088b96f2c1ca6f2512f072912d75cca7a7f841df83181de0135d4732a895e072a1e5706ced699c4c0f1b18c0d4afcc6a4af567b0caa211480c1be03351bb0b4a0193f4dd8a5364c4720e8c453a7ca46045a4e9001c92e0014de31b09975270cd8e2704d932a68a9e1a24a672078df5266c99a36448cf2339d8a7ce91ba1aa8a66378872a3679d91378d4e2373832288794e648093ee75ca56a7ac91323a3a27e0e88c765319a6e4914a670c8a20679994e648093ee3ce8d865374a5b86881da0de47a72968de279782ca1e99055233d1ba7ce9d8a52c83225169c1a7a49d4618c86d60b48aba2b994e237392024fb86e295a84427dd8fce3f494e642394de28c83a22c392465509c166fe967a3a78a6669b9c0e23394c5706d45a0c886aa7069f5a480c5124805f5b46d86324fb9f765398ed67d6a4317ddcd8e3ce5c1b3b086aa46d945a0b486320e88b0a491896a14493ee55086e21109c1a70087367d6d8721b25f4729d8a9a22d5f3b0e293717aecb4e0135eaf37b953d7a6c6aa9115e931ac94e175cc6f253958731c48d563578de62be970a31a8ade7d68d9261c89fe7a79d7220c87e62a9832e1155e675398ece5375e530729e9577dc6e290651bb4c791ba51e5d937f88aa238751bb52c9d920e29df646e5e13317a50d77de6224dc51bb46e8f524dc51bb1889d1e51693ee4dc94de0cc8d8a7849d4677d82d246e91b62ae83a20db924606f81b6072804e531829e8629f6a5265e133628a320cc8ade1b18c6a98fa432124a06e3b094e65318d261bf8c823a4a44244d5df72c594e577bc90a00948e332088e176ec17e7ce5d934c79d8b0e792a175ae4566875d475388ed25375d4332b872e3ad51f704591f5718dc627509b1a12398e9750c4861229965718d9a26d7848272e5a63184860e83045532bf855a154a0fa347a4d903ecca203e427b7eb97c909dc27609e927562dd42651086b24c0552b62d9a8611f9a613dbd8466ca8436730439765d9cce11f9c15003c62e54a81ca5a8895e0b4a58269b836e2a7960e7188f6e2578a9e5839c6286a8cb275d9faa00382363339931003c3ca2a7960e29e8caa25782465fe8cce33884066f58396385800e7999185718c10a896824688497f9717d44650e8ece50f5beb59885324305b9f86a882e5bc5a7b32a9a6d54ac1ca69e82ea54a5a7b6b286c969bc1ca25789024308a9e7a64f6f072804e3dba35686a59fb4ee93b63b393c1653d48a51f8ece52058835a4a2115ccca7a1a4572b3628bd95c9de1294856532908306443564f290897a877a3f1586c14a1015617577961615f964d578d61a578857e594404b00996a22bd81ca012572366c857e6535717857a17239a571301796e95bcc01600a81915bac0ae2eea1995b5c9ee27c8be15aacdf21a456a31d596a123ec7521d588fa00945431509df55a9c7521d5802625796a55a3c14a5a356a723e969e32c8c4223f4e6f2af9ead37acada37a8d5239b56a31d4960e0094c9b32c8026326569b00fa3ad5a5ca9a89d8ded5a4c03a00781915a3c07a064568725e9d4159dce82504565f2ce8da2902430b3968e460c2560f25788fd34fc2827c79d92))) (q (q (ReplayFast.packedGroup 6 0x7e884604b9c1611b997622788aa72d9ca201d87ce1d88fde3fb909642d9d663009a122528f6d04bcc8e7309b2a0ec9cd207e88465be96fe8a190ba1329a1218c96825fc8c4265d802a04b815a01988925d3974a2f785da2428cfa72d81fe95188d205e9ca23c38f1277992ea3e7903a19f83d224e9c660ee87c63be9a8d224dcc207e88466118f6e07d8ef61f6a4962249cb5344cb8201d842a02b87d28f2a2b9323ccf20ecdcd207e88467338c1632383b270583b611f847265d9b2a8e6a4728cfa37e7309cd66058b5e2ed92e672843b37338c162118d128e0a33e8df88c66059cc22d78ba66ef9ca22ed9cd60ec92e71d28b1f17a859a2c79a8d344dcce6ca848a93d9975323dcd27338c1607e88466118c8e4b99c160ed847e65d808e8e69cc22d88bb66059ca29258062835a4720f99cd61668d1271952e76119cce07e88462319bbe4b99cc22d8843260587f94b9c1fa8e6981634088b9323d8467349cce30581fa2119b2a2dd848a65d92fa6ef842a3239cc21fe88966469cb68759a11323dcd210a9cce11c9c16122997630581fa7699a1212f92e672888963239cb54b9dcce6c192e5769c2221348515646c09279852fb7339b2a12299762dd984673481fa21192fa7308f6e1fe889634247fb61187fa72852fb7338472705848a65d814a132845e2cda39e3109cd207e96fa5bf9e42684841e83b8d0272d9b062349ca22299f4e4be84c2724494b13780b6371894a87b4b1f7199dea3448b1d4ccc22a02d84d207a894a0478d0280c52f32f384ca5d352e73409cb545ae5e66844efb0c199193bdc05604ca4163be8179313dece22d47fb9259a2a292a2c507ec1fa1fea24a07e87fa34a99766ca8c4e72d8ef611b9c168a19a123339cd276988d24c64ef707e87fa34a9976976a50e72893321f3a50134ac23606347fb07e984634aa3aa65d8c4e72d87fa95aa5b534ac1fa94098463139cb634a997607e87da8654d2b3139cb66119b2a01781fa06381f20889a1202a8d2a1f1916a7308f6e20380f20248ef60648cce425814a7349d66705516b33c81f934ac1fa3139cb6611a51233c8f6e4b94c4f33e81f92fec23e06347fb76d9ca221887d24cc41fb733a23265d81fa72d88664c541fb88c997673392f20908d027308b6294c9b2a02087fa728806a21a916a48381fa1f18b723fb847e42da37e7058ba62319cd639a9bbe4d08bba3138bfa34aa0d507ec11e02d81f994ce23293cd9761229ccd4bce23265d9cce611a4f24bc81f208c9a1204c8d02730a53296d52f393ca23265d984673392f268481f6483886a96dd81672852f393c98463399cd23409cc24b884326ef850223184de02f84167249c1617e84ae17b86824bc64f388c997693c9ccd88cdcce063823e088823672d9a12611a2328e69cc21f69816728880e217933188cd8466ca8472705814a88c8192734809296bdb067284c8f2348c8d969c7f620265a341ea2c5965c4be8a0659333e9cb5865db2a611846e3339c16734a28633c9a127308f6e2db8bb6905a196300657304c81fe951656b1d68cf22035857084886261565571f38761951c7ce2188b6a61565332d8886a96564db04d81329369c15948c59a1a060532e6a051944c7da1f49cc297d9ca1943c8662189cce9769ca1940ccf273041fb07e9a1193cc48a6ca64eb51793f20fd93b5936e28668464d752d94da1d7949d934d2f6110930992dc72e32b9f7592ccb6a42a64934c2932e1ba93054b5d30a4bd86e24c152979259cc149fc0f649f5287481929603892854b3c4424fc52cb4b392ca1d792d5890e2426ca648311b997591ad2f64c286f24cb645f4c98d324c7640f34ca40d913cd86372a44d914c04221f633b52080f64d8511f3a48e8e3618dda5204f3f8ce9369298cac692090523d88f3e4478352298a4c5911d2a234c92a9910d47a5208d32521435b9638d69037c0de0d6641f05d99698fecf5235a61f32909dca87ca5ed0d6c35a4dda3fa03d94e98fec35a0e1634b254882e8d290fd0d6d4f20d6943a536a63653a435b4a994f250e91ca47094ea3619e0651f83220d695525178a5a4fc62138fe9375097c25e884641b059817648f640b6c8996e11b9c0d8ffcc5266d63fb25f94e98fdc8be09188367af497f0d5897d7cdcbf615540df0bc862d036c0da48580e648e40db03780da4e950db44d8fba43650271bc9025365c9563659e09077c1de0a69ef1617cbf67cd4f9b3738f99296c7220b4985e9048a598f3c6fe3a2cad23a263bf02488b18cbc2ea1ca8d9e8cb63af031a4cd6fae2fe6fa636732a90c18d6c11695c60832b78c6a849894a458a08239d6093426a0715a8c02607296a1438c3324384f7782487fd100c4023dd8c898d5e0d26f5622f834a6011dac0721da60bf896a0bd00fc03e88b60e70638ad6839635329ea32308a836d3feca2a2fd875e2448ff98c1c5967c862f32b59ef58abe502934a07d8aacac62b394b1303c71e30348772638875815c26e81562a7) (ReplayFast.packedGroup 6 0x5d998a28a882068a08d02658457339a84ff16fa605128c72e0e140a702983b21289bbe73484fe088823e1449a1272d8c4212f88d224093e913fc3b27349cce052818e60081862119b2a024807a2dd9ca2611842a1fe9cc23409cb6344849a14544a302983b2128822208f82361448d0a83f8c428e6890215c8c428e7814a2ef8e1613f95321028eee0249f4e229819115ccc42240814a7678d0a54f819202484ff8fa84fe65085dd13fd9fa5c3a3b27038b0a53c8c8253244a3029814a06383b21288516133941638544a354f97b230f40a7329a39a023a47260583e679897127339bbe7059cc27359ca268484a2029823e08d85123429cb6611938e21784fd029d816728a39a7309cce063980221180a639e8d0a611896215c5713329808e91c8e6a79898168e6971208f8236144880e6a28bbe686a23261557133299397023a4727988f6b39a8516385a4b60e14ca794b8f6a3398cda329822208d85120e0a0d65c48b0a4e54ca73298515769c6228818385329cf6a3398ca632b8cb213b818e00f8026769a0d67ab820a3c35eaf7ab953e2b78b2a6e88a9a8a44f6b3daa52d84ad2e24ed83a24854f6b3daa12a088823e45aa0d62c293f184ac5163dae52e144849a84a818e34289622258fee3da807a909612b144818e34088fa835a41690c853684aa2ba302a28a82984e6874612b8649f96284a129905cd0283585120638e1667e953e2b78a9a22c809279881863d39da6978a3b283a88d20819241215c23601e8855703dc0e60d63cb6eb9c021299cad8ecdbba6c8842a61062bf1f580758aec536282e2ba24d8a098aed496249949d8a2c20a7695c0f6c5842a6eb578b6c8847270350ab60d976607f97893e5cf966eb4f6b6af8f6a8a290aa1f5983d8a2e2a2837e0de5f24fef3fb9c9d8a0dcba701847e65958338a09c9a1f698318a0c7ce1f4983988cdd763b884326eb5d772c287ce52756632f58c3a1358ce6598841e14185fa00a9d7636b8d928a28cc187be1ee7c2a1d610b88666c761ef72e88666594b4b14d8b4a4b9d2e687581fe876da0610b99d1875d8da10b99656afddce72e57133da9da66869abe1288b6e5ff82061f69711865c3622c2937583bc23604960eb5f2983e837c4725ff5abf6b59abe12899d1835cf9e72a5ecf13084aa7035c8b70184ae7225deb72f9c0612c9a05744dbfa6c38472723591f65b991e12c98a16e1c41a1058b2200583ed6c4d96e64084a6647541352d94ba3b494bd49ad26a72a941265a5af7727995e11f9bfd650c9f2744540f6e19bb611f99010e0d9420e052fb68298a212299d1432d95e1229b113badb0e7238d1f1229959322c416106802a8ec4c1b4be940e1229cc612f9a09177ceae8d18f1d102dd823c78eb507ed93212684d213384ca1449c625028bba2ef842e6c79b2267498da6c38c1602c8e8232290ca3ba840a17685de6bd8d1e306816e07e4d1f5058eb600e8d1d502d40a6ed527b2c784da49e84213dacf6a6ed5dcf6c684727015943650842e10c97c942adcc672e9b1e702983e6ed8b6e42a5da76829bb3674847267c5a0f5ff984212c9789650db1a60e842a6ec5857726983210c9ba93aeceee2bea46e3ae89f2921548f87b89564a041e78bfa61e07954178178c3e3ad54132189c9d503db2212f99d1502d9021229abd4bed96e12f98a14badcaa6c5848a65852e764081fe679526b83a8866217995d45ad16a6ee9b8612c99e545ad16a52384a6683516b70384be67c4fef6c484726ff4f9f70084726c54f9772b84be6804f6b6af84726e14f671f5a2813c4e45e4ca4f0f96a92513c2c02a1174d1f19f8d1e1584bbf4ed93be3b493b9100cbbe1004ef72b7a1d93bbc9fe2a48ead323c05603c4b1f1c9a46d174c5d22c74c1b52f94c23b294b52e0d3264c88ed24ca4b1f16f99423bb862d292d3224ca8eca4cb494b5059412502940d224d6ee5b3898e57a4537494924e3b4924907ecc5249a40772e080761d88a4a2df417b97d9c9d04bc12e333853607e812e733817a73080a6339981622e45376ca81fa04b9cce05e9cc202983bb1229975029cb6221183b270583b630683ba6ca808e029a4720f998167359ca21d284fe61191ee6ef8bba2c744ff6059ca210c9a2a6ef8fde14185ea1668f966a39c6617b8535029c3ba6ca83b27058b62029984647b9bbe6059ca23399cb61f39dce45a40a70ee9b2a02388460299bbe2249cb613f90ae3f89a2a96d48930ec9c1621188967288e7a1289e6268440a703484e22f5850a107981668480a6728a49668a80623fc8f0603c820683743bb94983b3135982105eccda04bcc8e73083b204ba24a611a3aa6059976728a4969368b6a615a59104bc3b207e9b2a3239cc204b9bbe0ee9a128a19c1611b997622788aa05e9cb67288fee1f390b62df43bb6ca8c8e730812e6ef842e0ec9cd207e88468af8f663c28fe205e997693680663da417b2db884622788aa72d9ca201da55504bdcd23239cc22ed9b2a2db83b2)) (q (ReplayFast.packedGroup 6 0x90896e08c983e68287d612c93e106bc51604ec17a7029cc630780a600d993224f9cba65a8136126851213684de0e1813a8939a0a0d5983e43580aa07d81ae434493f65a9e423409a0a72a81fe34098165b9926a22e8512906920d05ec0a600d993205e84e247b98165b9a2823ba9af61f58857339926a22e880e524417b05e80a600d993214498165b9a28294e9af6342824225b82323ba87d62dd9632524886a647450372f850272245d38dc809e17441e716f8e6905ec0360299932145838613684de2bfa4b605e8e020de417b2c883ea16f8e6a385413b0f080ba020a2de8df8b222c9974e3c3927a385403700d9c0a07981f208d822208f983e6829caa2c2813a029823e72a8b0a08d983e0889a0a02a81f21388bd61079caa5bc88463369cba1f6894640c8fe63bf9a2a72798166c7805e10d80f104ec0aa04e9caa73184b223481b23c6903a3f5894224f9d661f187d2211817a72e45cf2b7a115079d40e029a29e00d81e6029939672e818e2118d0a731a5fa2588fee1459c0a307849a1368856744941260f41e706380a60f08bce7908d026828ef63e59caa60f820614d403702981e61388bd677581e633980a613891ee2f5940a0f0803607c841a10780165bc9b9e2118f963daa3960f98b2633085ce1868d693daddce8378f9e1f68b0a25190323bf8e16173866235a82f278684366b592ce51f40370798ce602984e22f583c2106841e00d955a7ab8e161738385079d40a342823e0298f6a1378142523a2fe0799802561970e84a967272f84366c856731809c8a10d9ad612b9b0d561c0a6137a2fe5ff98425c384ae180982d54cc43667e4f6b5028d0a08f80a6063a5fa1458846258849a13688563da9dce5e28fee744a0ea305941368aa51e4354f6b91c8f69503c016561540b8e680a63368ef6502a0e93bdde423368cba2f383c208d88565d3818e30284da32d8ef6385540b8e680a67909bb23408f9e081978a2348d02790940a2c294ca1449b9e8bb540b063915a4904f432868f414ccc39e4814f978b39ead3c3ce6a3e497151f9ceae1f99e9d3bcdc0289599613bbc5360598b813bad76611f97fd323de2a0e64c1b306996207d9a01306c21208198a12e3d7ca12297652d2c08285c499b2ef9dc667e48678f99ebd200c3a2494412f29ea63102dc0ae32340a720080b604b80a665d9cce1229b2a219981605da53a4ea486702d80a6200997604b8166485480302980b665d9cce6ef88662009846219812e0d09a8e16ea5dd200c12e10c9cc22e4a49a20048676ef812e6ca842a10b98467308d023369cb67349f3e684a47a200c3426a347ef875990113fc3ea0f98b2685142bf086976507eca763bc412b29da04502dc0a604a80b613f81fa60587ee144a53a80f8bbe0af9bb66409baa21a94111fbc51613384d21359f760e141fb02d8bbe13f80b604a80a607e851280f940a0afda8a0fda4ea5198ed251841fb02d80a607e82be34089620e081260c185362e083a26a0a4e653a42bf13f80b604a80a60af8cda1358caa0e08b4a83142bf02d812a13f81fa14d80a622e96720f18d0a2e3899a1339a8a0af93322008f967a5a2b90afc3863c39c0e987a4ea0fd940e24d82be51341fb13f80b602987ee3398d0207e838698785362e094120e88eed1fbc5362e0941205a886649a99027e8a1d513fc0b638541eb29ea08502dce6a13f80a602d87ee90c92e24ed93aa0e89216144938e502817607aa4324ea8de639c8ada29c926a658a4a224590ce4eb47ef67e80b704a83c602980b614496a6310908a5028c1a1fba03e77b8eea4f983f65144eeb49a88666e8a0f11fbc512310908a1fba35d306cd0209083811fbd40a32981768758d0265041eb339823230640b739a812a02995323baa4323799dc62aa8e7290d84ce29c80b607a8d0276985c268641eb3aa971252b94524f9923e52d83f62499bad02dcde639c8ada54c8aaa1339dc62868e6a90c8d266f593164829712340838203483867ea836e02da45a07a9df24c793261fb93115c4d7ae34255333368ce6831971287b9531686da826869a5210b9a393bac0a63ba8129686da360d0842e64059435c48ca65ebd26a7e888677039f0a5eb842a6c7886663657af60f88665d9571354f8a9a37d4eeb14584ce1358eea84c87fb3a087fa4cb54170b4837d1fed2560e894f104ac0a604a993260594161fe56334bd93fa4f98c5290747fb94e85126a2963233987f958cd16a08ca3ca49a95332c294b5505c0a62dd540f0fd963293a4eef05a8eed3c3d9025fb82126eb4eef93a9901329d4c252d8ece52e49738d7897264097ee6eb82122cbd24e4958ece49249736a084325d983425eb47fb49a941104ac51602999320ef83862cb940e1fe84e613b81e204a808286881d904ad9320ef83862cb98162dd8e16750812a8708a762a689f22848b92230881225c8d092ddc57264c47fb64c87fa8df8ba63da47fb145838692d849a64c98166bd85722928f0e059996a) (ReplayFast.packedGroup 6 0x2469315250d78210b977d24bd2fe4d38c824d248ff7bba58218a489f8ee93f51d4d36e4e08c824d5450b52694aa52894a6140cac234c8a2a7b643bb28aa44d046c11a11c846e66b413b71199361229ae9046db6e11f98f1029d21a7bf921d002c0a604684de002822a145400b029811a137800a0ee8cce04ea2fd0eec502046800a8a180a61379e420f08cce33ea0d23168c6223ea2fe384875290283ba59c970d140c0a604684de02f800a2e783ee6e1850a809801a2cd8bde14582321408c727e581ee9878e15140de4260584de1458232203a3aa142a2860f0a0d25c38b8e140976665887da2c2949d19bd83223f413b38586023ae411b046813a145411b02983c21388cba04680ba49e8e1602984e20f0811a32e80ba49e800a89284ca136813a19b8cfa31a8ca6063816e658889a902891a24c892e3a0949e7bf950d046c0a61388cba136813a0f0800a046889e385927a8808c66556489f046800a04e9535046c0a604e83c20028cfa046866f2cb853632b8cba24f413b02983c2002866e8ea823e08d813a144968233c8cce2508d4a77a9a0e10d899a67e9fba2ef466f02983c2002866e32e8cf21448c26380893e2508bbe22781f61024e033808e15227c89e6478d4a11b843667c9a0e7b3974a1808899380c66e144800a0298e0242e8c8a5fc8df218085fa0568689382c94652d4c270028cfa32e80a60f09b866058e0a24fa4367d18c25382c00a02988c6380c9422e3991d309cb9e6e18c72309a435352db2267484b26b54c8f30b8b9e7eb4c1f67c846e67447531d49765251c94624a8916525452b935852a2ffd4aa3b394a11d9c0621d942bf246893253240a719b80a5083c20e08582bd2fec21e4a04b870e793250e9c3a6323420f658820e60d48ff72998361f59c951d4d7fe11b97c90fcc0820fc466f333800914acca61d79e6693545073b291dd04ec7521d588fd029c506002813a1028b9e029440b8a18cba30b83c67a7a2028d18529029c0a6002813a0f18c2e141a28632e8cf233ea0d214497f291985de102a03e00a866e2ef89f22849e9e0e08b962e186223be85d5029c00a04e85060f1851633ca0d20298bbd1fbcc2e2ffa465141c13a00285062e78c2e1fb85127eb47ef0028cfa04ea286141a24a8ea811a2cb4507002850631a8e15141c00a2fe87ee04e40a704e800a8a180a614147ef67e83825a38b8e1fb4c1b98883852ffcdf21164bfb33c80090e9c3a60e649730b4838504ec00a04e89728928b9e0ef8cf233e85128ea83ee605880e25080966c4a3ca2e3a0d22ef8b826159d766a04b8f385a35e31a81763294973002813a8ea8b8e002a24a33e8cf22e783ee02588fa0ef8516139a20225c99f92e3c00a04ea3aa33ea24a04683be14da0d22cb4b7747091d23b491dd251d49e24494c9250d70e6a2917e834493f7ee9dc5227db1a659846e701489b6c39bfa11b995917bc89e2fe43bb45d99fa7a7899904ec13a0ee800a33c8cfa17b485724c93a917bc516088822a71b83824f343bb04e84e60ee8bbe7c599f9100cd4a38c43bb144800a33e8cf20e0a0c697987ee0028eee1fb8c6a9068216482413b45a83ba4e3800a33e8cf204ea0c610088d2141e1da67944030028cf233ea0c64fc93ea4569efe8cd43bb0028cf233e851210099e66749a02681842e4ed83ba4854403144800a33e8cf2029916a4ed92160ee9bae6c59c0272980b22db8bfe3b39cae30784010eec93224993aa45693ad029c00a33e8cf2831813a23480a504edbba72f842e6c840a70028cf233ea0c614480a64b9a509029c00a33c8cfa8318382144807a08291464909fe63d3803a062400b029813a231800900dc2f235a400b029813a5988036029813a6ca800a73384ca0ee8d0a122851608f99750eedcd2790a2ee3409a120329cb624188d24eb400b00d80a66ca813a1329cd2733800a3db844a83f83b9002c4ca5bf96fa2f39e424bca38e3809a126118612340800a96b9cb506bc3624d5413b00d9c16029813a2f584e2142841a684850617e9c9217b868212a93dd04ec13a00d9c1606b8036733885611f9975215e39a342823e14541af04e803602984de32e84da7059cce5bf96fa0f0851215c847e65da39a023a396600940e0638d0a0f98b222c98b2a051842249e889a400987a382417b0e8924d04ec03694b411b30690a900dc0a600d84ca17380a600d88c60469b1e132817a322a03e04e9cba342824254c983d046c0a600d88c61329092322a03e07d85ce04e817a342823e25b896a0469c621e481ae43245cf2f5a25e84141f72c88b263c2841d06bc7d6524886a54c98d905ec0a600d84ca145411b231811a08f82422e3411b23184ca768957e2e380ba5d3811e0468a460b69fda587848a55e413b00d80a613c8cba1328c8a80f83c22f392f2340a2ee14582465bc85ce385403705e80a600d993224f9cba605813a47b8ce660f9caa1f6885504ec03602999326059af605e9c0a24f9cba7318d0a04e81ae))))) (q (q (ReplayFast.packedGroup 6 0x8bf8501068cd4a0418f9e2b986c61a6932652091ce47491d653794625288aba110832225d86e234c8de643d8ed661c94ce52e891e1e8882205d875e21c8f32405900a4048dde3f0901a3ff8f62818864223688de1f78996277825231f81a22d9827e1e94d3352094621b8873653e837a3638f0a0729eb234c94cd352c1061b1917e4bd93f64fb93e229490f63b598724faa3864f94a534f693de1cd93fe0de86ea06681ca29493e92bcc3a248d8b2e55b924d274caba2b9844237686f20c895523c289d23618fce7ac94a2423906e44ca26e2078e8e56394cd200c61a131c4c618a45030fd9b89131cd6a0ba84c6140839e4cba0421ca92b68cb4503041a2064ac44c704183a635a82ea3ef86c61a68e7e37685020e7a46a4bda4d28d793263618f3a0c6836e06681ca1319319140d28a49d959a4aa4107140810653b46d7024a0a5041c1061b5850253f46d7140a31a1b585024ca851220046d7140932a20085021b594f6361932a2ae810638593fa2bc85b283094a686294d134cd1326b04af3140a30d17cc94e61d8cce458450317c810614094f117cc5f20418e16140a21117cc5f2140932117cc5021b5810638594ea17c839a2bc8eea5364af31a68d328a98e8917cc50253a86d647091ca1a68af217c9f0e53686de34c8f192bcc6d67f185020418e164a986d64fc8f5251786fe7fb91363eea6124ed477f3f29b89161cc763209a6e5324503041850257185863b2838a3f945871b585021619d1e3b2869a0e1937a7f0937a28c92c645c916e3498e22369936a0a99ef6314891629c890e24a936e4d99d9a86a877e013458735a85032bc86d614081064cba64e47a91e616ca0c23d485f252a94d653e94e6247a4061614af33ed85031408af23528eeb3baa6221454eeb0a98a420b4a58208a8315352c3a62bca3c235292763b28fbe7f193064bd86fe3c391363eea6124b84d4b2bc85028f08eca1a68fbe0e79fc61d1928e4aa928a349a3cd2bcc5028f081062bc8fd21254af38f092928f08af11d1cdca3b2839e7f1928a4a386fe7fb913244f8fa2423a17a898929a89a891e416929d140c69a14087460e98c273728eca7c38f521b78d4a3c383a244c93263ba931d1d1c5028f08495140cdca3b2a3c22ad869a419850216c8f527c3a0c23e786de3c3913244f8fa242387462c3a45e2af8c2632ed4a22e1c91e533450332e8eca1a68fbe7f190aa1408b8542ad27691192aa4a2a3ce4a350678f0869a51e8502520505b072912e2859ac940ecce269b50277f89003139836d3fbd2c63f9c97e4c94fd33f49d928884d4b352924d3f5d93e1229af1131cc82131a27d3f4c61a888873675c4fbf35a8f5295845033b285013edc1064cb839e4ac49cb272916d3e7ca228ba4f8b4c28f470e293611a5c3ca0f186964654d0f0e891452afe55223347271c98abe0094af30e793092b0ca3e82b49930d09ffd16cc5b27da45f329082a6177e3062d444673628ed211944974c283a248d44672b092450e9c3a64cc92090fec72e0dd837a2a88a1a930435f36283fa17c410704194ee1b5932a0d78b168c2435f8c781070d781064c9435f3e784960d7810611944972c586d50d9e2265508a1a177435f2e081071b58f9e041835e2c593790d7e2d6041c6d63e78b161b58f9e747861a2b4869a0d78ed228c83865b28af24d78d0e25a8e227e390f24409d963e8908e04183664dc410745b8a323b48992125875a0609dba05f81066e7936689b936d388cd268bc8dbd343d16e5b2936a314890e245892a4db936629181164119df233f8c06302a0e1314cc5205d8ad22c390824038fa2825a1792bcc38a0d7d3760e1835e25f449728a8d3238889910d7c31e1b58f9e186945e3b0a05e4fc84960d794da0d9c2a629085b677f435f1be8af20b18d8a25d8a2a2ef89d63ef8d0e41983661e781aa0d794c9125cf9e1b5861a5178ec281793f21be831e0b18d8a4709d1e2be869a52d81763148f4625e8a42921a4ea2ef89d63ed8fbe3e28d0e125836612c819a06a94ca2578caa92b9fe66448a728774f4752d831e2b4869a536897628a8d323d18c12765a20a264826e1d6a4d6291811694f4f472bc8f4641683661e7819a06aa3665324f9f1b59e0e35a4cbf77d9eb6275477f28f877d2e8cd8a8a34abf32f8b1d289c75e28987a28ab486f1d78abe21b416b1d78a2605a8ba288e82027e190093e5cdce0c890693dac16e8ff4f332448aea4029d8d21bc7a221b4cb72ba900a88e47271c98cb52b0cd322b0a11a445a1c53c6cec63a24f0f7fc9fee518439353894a6534839252f4f0b376864d3beddba22e4ef74ee80f64d44eef9038c2504ecdda409411b04681391bdc6f61bc935538cce328b494691c0d37e1c0946538ce33238c4eeb3e88c253aed69e86c4e338b8935d384e32e0ba872a4ae4ba32af8ba1352d2523529245380d2b24ab92a2352cdca7fc8f323094cbb3f4931d309cac2931494325097992e3d75e5dd84725d8499b4c6920a) (ReplayFast.packedGroup 5 0x5c81061b182524c2828e0e9920a7a0931e2888aae7d9861a4cba35e92493263768d8644a892624c931a98e9315094c10605c8ae61b18e0e1a68aba0e882527d9828e12591424529d7a495832225d8a22376924e2cb8d8618692321ba8fc644a913244d9eb276590624268f0a192881e30883261118522149923a76192424859f022329f4a7e3923e4178bee2d98b1a0b2875a797827e2654327247892a490a63a48f428f14481710a1d4ce52094fa518891e858425305c822714483a505cc1061319e821b181720e189ca3e282264bda4d24c792c61bb8326094932e43d8ed64c9931a61c897e4c58b0a0a18c7628993120458a460688a1638b42873b58de68788aa9094c69a3c29eb244c8c324c9422704186c605c8f8a27283861319e820e29372089938243d8ed64de936e61c936a8e19366068861a286a4ed089d35611083221a686f63c29eb244c8c324de41a329181167d84173145880213182d20d581067a082f21b1869a15981f216c8d4a0688226459915e4c2a4d24c793064b583aa4c48d8a3d58f2209490f63b598724c693162479ad205c82862898c7677189f27d785dd0a1caae89b9ffe41f82867fa425304186c64c2869a1cd82528d79fe20c68f39089c1061319e820b4880216c81a235286c62ae8226465946e512947a362828e43d8ed661c94768e194710a3c736522994e0dea18a0729475089c1061319e820b4880216c81a2352869a1408252089836e29e8a9e1e387a623791b60a3919d237c1063b596ca379859616da60279c8c625c947a70418ed61b190f637991ae88b478f0418ed637986c631a987225a9f5a00895b9089c4c620081067a082d216c8d4a1a681a214082521b195421e98b0a089428f8e191a5089c1061b182d255084421e385b2089819a0c88aba7a082f2383869a15988de05da38656d8822516901e40886e23049eb2403909a0d4864221c93b20a388f1237c1061b182d255084421dd94528bf93aa0fd8bf66e38d026e447771dd81051e3c1061b182d255085b2110944e27781768bf93a60fd822263f42270418ed61b190f67a091ae531949661c94ae05d875e089878e802a08a823992a3399dc5089d9260899c211e9c1063b586c643d84421e988de277891e08c9c39277c1063b586c6467987252448df05d891664f822670e47a70418ed61b191ae531949661c94ae05d875e64fa08a70a425304184421b182d2550873609445033b389d1094c2d20de946a1b893c2)) (ReplayFast.packedGroup 0 0x17305c828e0e14173)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,12706511501402121),(1,3753161511290544648),(2,34409087548),(3,7295555907166858),(4,7298155903778819076),(9,105667),(13,80921),(15,42803341),(16,25546276491),(18,17209448297617),(27,9020688169978373),(29,3699591431343653),(41,4292503163491078160),(45,4758337235311401481),(49,66975412),(54,26881307145),(55,8949217221441565),(58,7297240422642094598),(61,19495186975),(62,31058633358),(65,66157237),(68,13833189533829),(70,8390121213728878),(73,26883465353),(74,17280317884556),(75,16245767637147),(78,2310316863661569583),(90,2996110820129297),(92,49637985),(94,19358859805),(99,53551245),(101,25684432525),(103,58554549),(104,7085071775640721),(107,11978411891727),(117,3735817413582200452),(118,3500961729889246852),(119,71531252252367396711527904982933124),(121,9024617007114917),(122,16245767616140),(125,30781560487),(126,17280318675596),(131,7331287482267665),(137,45953121),(139,3771846210603000457),(142,17551302691985),(151,14592735259277),(152,64317079),(153,32932980379),(154,12252775786643),(157,28494031381),(158,1736990112678251876900),(161,314935727457297413317960176190),(162,203411527983025379720301572),(164,4370911592200213),(170,12390349482628),(171,28494080651),(172,28501422229),(173,55399466),(175,27670125073),(176,7444210364093853209),(179,2309813013807095421572),(181,10947106513543),(184,6838365632402564),(187,300138674135202012910626620570),(190,2272955696431133692548),(194,2337953021885343425698),(205,12875144177811),(207,595841864648240012910748825),(214,10603239907981),(215,5588725114962455559),(217,9024747731506847),(219,21381065870),(220,25543128214),(221,25543128206),(222,25543126158),(223,13078081645710),(224,4185966545633048617),(225,81040),(227,41496720),(228,2328116067797713296392),(229,4620002472355758140),(230,39919712),(233,39919713),(235,8353220331337736),(236,62740109),(238,1182883855703666108988),(247,14595554882183),(249,47270532),(250,59861157),(251,59853444),(252,30648912521),(254,34271477390),(255,4511425704483954829),(256,2190126127609518592649),(257,27419548298),(258,9024754727372971),(261,24473325190),(262,30917876903),(263,30915776134),(264,30917873286),(265,8140465103265430),(274,31586864777),(275,1182384384255813952801924),(277,25010198154),(278,4511848055746157739),(279,31452649098),(280,31455794826),(281,1002472116005468438818320),(292,8915898634172058),(293,25002295866),(296,34275679888),(301,13768354746934),(316,44912271),(318,17556532975247),(319,24204891813),(321,17339219508833),(322,4584538278581014588),(330,8951426472542789),(331,7825802243693735),(332,52260007),(333,33860682256),(335,17212682104501),(336,8809175004834451),(337,16937804199605),(338,32131618447),(339,32812922551),(340,3970287446398942866),(341,2310249386378032669),(342,16654588274322),(343,16655125145234),(344,16655125669522),(346,8597929985124405),(348,17626205092005),(352,4406377435939408),(353,5604296561049647),(356,1126334332071099257370),(361,16655527532197),(362,4277589541349825160),(369,49629845),(370,64322213),(371,32123737767),(372,34021434533),(377,21311373730854),(378,84629),(379,62235277),(380,15146121763980),(399,14179603914381),(400,11052161512006698),(401,3844364161122124954),(408,34426681015),(411,4186672297880359484),(414,61429391),(416,13081982624938),(417,923799119578130554884),(421,34268331578),(435,8142874722520726),(437,26478714509),(441,12806295993407),(448,8878989950908479),(452,34291968205),(457,9024753371012770),(465,302573256748844273804003033629),(467,17414667204255),(468,8951010118131230),(472,11406618723912196),(473,22279225379337),(474,2111524470803673109),(477,34279357109),(478,34017225417),(479,1755725441315544519718),(481,28642194053),(482,4439367833957769871),(484,15695473642116),(485,15696547383940),(486,969914851384154660873),(496,15833181032070),(498,4511928665008669),(504,8918857738975413),(505,620176533234577163348956322),(506,558200063828146558086152),(507,4565996804390870187),(509,16038668087956),(510,17474108317247),(511,28642218644),(515,15970888681608),(518,17546997218948),(527,3754291685651981457),(528,16108059989642),(531,1795682111209822756312636),(533,14031813627921),(534,10844766129639956),(537,917783781660757141558409),(539,1985389600142301769),(541,3064271006625493690892),(542,577126495305366597022732),(543,31858448010),(544,4511425017169654925),(548,4402950633113561660),(550,3429362083113761852),(551,17482441617519),(558,16245767637132),(561,44912293),(563,14581570246685),(566,11759152459977801),(568,7444458922175127054),(569,11759150178274318),(570,605636407630738981682190),(571,8811239142405263),(572,13237654550507049),(573,4600722195060965014),(574,62496963),(575,49102478),(576,16383207117966),(577,16383207115918),(578,16383071587470),(587,8951010108169756),(591,4620675451343701154),(592,2142818482716334627848),(593,27701322317),(594,17488615637550),(601,7508385767961233),(604,40185488),(607,33616415),(612,2309261744815749645),(613,11969020535539732),(614,14183630414364),(618,9024618900871373),(619,15147331848340),(620,17418832654996),(621,16796599290004),(622,17418832677012),(623,11971012995617333),(624,2310318100881632815),(625,25855734900840),(627,3811454284453059009050),(628,484322523815891385740713501),(629,10915477798539807),(630,10915273791532582),(632,3898618669983928453),(634,17209454072986),(642,27701322257),(654,4277237421538617997),(658,34157429276),(659,4476743352096318),(660,314887351461819425564939031086),(662,3843905249899789977),(664,1182847683689335498764),(665,8917891906082891),(682,34291965118),(684,4511584128113225),(687,7472843819360797),(688,2272956226264748347030),(690,26130613836347),(698,7444245411029359130),(700,2346092250773865913885),(707,12393708111573072),(708,25543126155),(709,34274623129),(710,17413595304644),(711,17626474049199),(715,34129117712),(722,32930613897),(724,1995748864086720455825),(725,8142461599575702),(732,22279759104525),(733,66143873),(735,24753123380773),(736,66126364),(737,14172343804489),(739,4257390680313174024),(744,4511926107007517),(751,66126376),(753,8213862748890262),(758,2310108441118816336),(766,14179603651209),(767,17481624502856),(771,8989426056512671),(772,213789),(774,25144668816),(775,3392699552106552333),(777,610301482420394845300638268),(778,16314218419850),(781,917894696594267584400516),(783,33737496202),(784,53304491),(785,8812479994764970),(787,984146665522159260886156),(788,2310247733346212381),(802,24473327271),(803,31855302309),(806,16662251265698),(809,34144846412),(813,576978741103031062115345),(814,14183087260241),(815,1127433210379773427229),(823,17688741645454),(835,21915288093),(836,1025256141130255059465),(837,8883743293020852),(839,3429360014127036453),(840,17212950832818),(842,53549705),(847,4263160526944794),(849,33878534261),(851,4258728101991733328),(856,25550747299),(857,55617567),(858,81048),(860,33887201460),(862,26885014088),(863,11759150178275854),(868,13975604524722),(869,1088251064248307531203734),(870,1211282343754042326415398),(875,66942647),(876,34291969199),(879,17345803774494),(880,1018956456831687858864558662),(881,14179603651206),(884,2310249386641487389),(885,13150430245527),(888,4618310318319483404),(890,17626206939836),(891,8918925657080994),(893,8917891906114700),(894,4758335926552497156),(896,1201809200811498205116440),(898,14183645102161),(900,17548881783455),(901,66713729),(903,34291182782),(905,310076433066994231655051324),(906,17626474051247),(908,17479759379519),(922,17626207213756),(923,23380213668425),(926,3699591022661129),(929,13081710778015),(931,13449243308645438),(932,13449243307596862),(933,13449173917031486),(934,2310249383822924361),(935,3826349694823768708),(936,32933509811),(937,4511425704498375309),(938,8989016565060799),(939,17626477227246),(940,17626477227198),(941,17626477223102),(942,16449505416863),(943,17557085609150),(951,7009926146103710212),(952,14315832778760),(953,11091820987079742),(955,2310249455768611388),(956,4258729339747606588),(957,21244477480),(958,1116400651202086797124230),(959,203529),(960,207625),(963,13452954295925310),(964,33878501916),(965,207631),(966,2292234987857541149),(967,33737497771),(969,3735324625006304394),(970,28506688165),(973,970295056187289522180),(975,7473132541086238),(976,16996028190855),(977,12803054531613),(979,27836898958),(980,49114783),(982,8354667478227141),(983,4403831274281687125),(985,1893942731509865993),(986,4619999168179771921),(987,2365369207839256508457),(989,1007758479850705944130191),(990,221993),(991,33887211220),(992,1876493624525727752),(993,4403832096503683125),(995,24989694493),(996,4566279105339288226),(997,3811507764698901149213),(998,2310247114462751261),(999,28506636889),(1000,213885),(1001,8316591373621310),(1002,2337338838533113451652),(1003,222005),(1004,211767),(1006,215863),(1008,211771),(1009,26268053304887),(1013,4617678650500766250),(1014,31455794855),(1016,201541),(1018,7259950879642158),(1019,41484316),(1020,208709),(1022,1117688337233120350749),(1023,215881),(1024,13148949918870),(1027,213837),(1030,211791),(1033,12047289496214),(1035,1182763120097559780877466),(1037,207697),(1038,34548301457),(1040,4477021452532756),(1041,8177645703238280),(1042,27405883423),(1043,72387552951062352637466172199942),(1045,7444104811786046486),(1047,7588219999861902358),(1048,7516303143849202714),(1050,7444245549811274778),(1051,7732475925962986522),(1052,28369562253),(1053,7281835314229838882),(1054,208745),(1058,17413595275916),(1059,220001),(1060,23398796933),(1061,199535),(1062,215929),(1063,2365749697146938036377),(1064,20217631100425),(1065,27836912303),(1066,1002823487941250733340696),(1068,77879),(1072,16383070511758),(1073,17626071410305),(1075,34279888073),(1078,13484349277884950),(1079,2365442813545666369577),(1080,1792709036090150429828),(1081,49629837),(1082,15969936550033),(1083,2143575159334322085929),(1085,17557478012049),(1086,2256065247200966173),(1087,8811239547181722),(1089,193333),(1090,64346813),(1091,3970782161138690185),(1094,24206461151824),(1095,13453229173824574),(1097,2310246355461496346),(1098,605636479971047367548990),(1102,7296999017226894),(1110,31998188174),(1112,16247378778764),(1118,17552106155673),(1120,25011771045),(1122,21237907997),(1124,8811238468959898),(1128,12804815659663),(1130,25415997093),(1132,4620282292405036565),(1134,12874072011406),(1144,7297273896444549),(1147,62738057),(1148,10946567281289),(1149,15970754441873),(1150,3843905729190507153),(1151,8318176627595403),(1152,3572702457211719815),(1156,13763247907405),(1162,8881054492453392),(1163,1025689329950241594884),(1174,3681984076846471689),(1176,9024618896928981),(1177,1838984329988415503),(1182,2365785300290408105094),(1183,5358006069639192),(1185,13764334202889),(1189,2365369490963500667452),(1199,17626208770677),(1202,3826243861036153884),(1205,12806295944732),(1210,4258729338942300220),(1214,4258023999280281614),(1231,28507685469),(1250,16042431721685),(1254,6780463245120565812),(1255,31865277069),(1266,32930613901),(1269,4511425704496542861),(1283,37821063),(1285,13078081647246),(1286,2292234983696791069),(1287,2364720688393940404253),(1288,16930540701334),(1344,28501420683),(1345,1483950328793361601541135),(1348,38609037),(1353,8178121091125289),(1354,4258024412402448404),(1358,7755433906366629),(1359,17626208770748),(1360,12805221465750),(1361,7857544456372265),(1365,27674319903),(1372,16247771699237),(1375,16247776430220),(1376,2272847610726866517004),(1388,7857819604278831),(1389,22962928652814),(1394,4406374609231892),(1395,31455794829),(1397,17345950353049),(1398,4602588412175284386),(1400,4403371605406804516),(1401,1792258112626897789572),(1404,2182737021564630028),(1410,8986886527348377),(1411,14252095644302),(1413,4402949392941738532),(1414,27425319565),(1427,4511425704901030541),(1428,7755226541011593),(1431,2134028233123330337938),(1433,16247776433189),(1434,17205151221402),(1437,4581788181887745582),(1438,3825396617554764429),(1439,17338547094045),(1440,31855302285),(1441,8918855859934362),(1442,34142487137),(1444,53552781),(1445,4566489796305585314),(1446,53560973),(1448,51199633),(1450,8914590545564826),(1455,12047289496209),(1458,66946705),(1461,16386434642598),(1465,31318429349),(1466,970258039749507813892),(1468,53549703),(1472,15146926027397),(1474,66427587),(1475,34136982062),(1480,2254760447494271019532),(1482,2310107478105301047),(1484,8811305308611754),(1490,24473325193),(1491,30915776137),(1505,4294123577359228424),(1506,4294053211561056828),(1507,15695473642133),(1509,2143576213353649967630),(1511,2199348791139014054414),(1513,4401293662086260232),(1516,17626196965563),(1518,211839),(1524,14311925762056),(1527,4295601049061874729),(1528,53310635),(1530,4185614698131509797),(1532,31855302282),(1534,26749511816),(1536,22183746186),(1538,1921998196476869644842),(1541,101029),(1543,21380014731),(1544,32123737741),(1548,4186249528665739836),(1559,1182883712694265601577),(1562,23380216818244),(1563,2180467588098120782405),(1564,2365785828813383752866),(1566,6697975105284778),(1568,14595956746893),(1572,2365478844541708590153),(1581,17342319852084),(1589,6626916879636530),(1606,51715725),(1612,16243074091148),(1617,4258729340821348402),(1619,34140127802),(1659,2199421272595589275174),(1661,4258024414550480910),(1662,66650664),(1669,4186670233060135433),(1671,17548748608671),(1674,22279223282185),(1682,10946566757003),(1688,4006810752267677351),(1691,31998164625),(1694,34279866001),(1696,4185965305452853277),(1698,33868546606),(1702,11407790846519817),(1706,4619861731911454749),(1709,2365583970761425308180),(1711,4259573764684042300),(1714,25140472974),(1716,2183160955518882316),(1729,3912966614556169),(1742,1921997983236976035849),(1760,558200063828077570197535),(1772,3392699552119420942),(1776,4620001234599870572),(1778,16383072353937),(1781,17626205091995),(1782,25549422222),(1785,2365586928871181183017),(1786,14249405009553),(1787,8315766739900466),(1798,34291938975),(1814,59865765),(1815,34138554932),(1816,8319480007563368),(1819,7331291516180560),(1851,2365369278208000687145),(1856,4620003850234953805),(1860,4258096021056289852),(1863,25146241683),(1872,17626477190815),(1873,17551299526289),(1876,27702433451),(1877,8811378329066123),(1878,41492600),(1879,25550470806),(1880,8847113526539938),(1881,12885122160547343),(1882,17626460944031),(1883,27836898961),(1886,6378904787920912),(1887,8918445423950011),(1888,17626474052795),(1889,27835850399),(1890,8317625650452617),(1891,5984022775561750540),(1893,213845),(1894,27835835019),(1895,33734350474),(1896,22989052548),(1898,64309897),(1899,16247378223755),(1900,12806297577109),(1901,27432946341),(1902,3699788614818142854),(1903,32805067465),(1904,14175565029961),(1905,17626478013678),(1906,51734693),(1908,125605),(1910,47270541),(1911,34291969231),(1912,15696548432516),(1913,4511953607518947994),(1915,8989429549594786),(1916,61710025),(1917,11056284545343005),(1918,16797136956052),(1919,16796599294612),(1920,6838640511356036),(1921,49113247),(1922,16933634019990),(1923,66942623),(1924,8530935485400226),(1925,14042972367501),(1926,9295900658642953),(1927,7085755747341444),(1928,31858448013),(1929,8989294401258658),(1931,8390129948653231),(1932,12393570708109),(1933,4580203647379197477),(1934,13378874294433309),(1935,1921456566119264700936),(1937,8178677569393288),(1938,4511953607518925965),(1939,6056748940984852495),(1940,17551303458449),(1941,13449243308358715),(1942,4511425704497862283),(1944,37558916),(1945,17483235115604),(1946,9024618089248923),(1947,61171877),(1949,17626478009534),(1950,4620001234599870500),(1951,7261743898468936),(1952,34013014681),(1953,34274623126),(1954,5660817893913029149),(1955,3511010781704006969885),(1956,28361698446),(1958,4618312379886493213),(1959,8989020060222626),(1960,7444104398663094806),(1961,13484426873843767),(1962,13449243309403679),(1964,213819),(1966,313731750881862328265608864388),(1967,3500503712831706249),(1968,13246177388834871),(1969,49623189),(1970,17418830575285),(1972,47270549),(1973,6849983639429609013),(1975,1211263844659203900015778),(1976,1968078747563299769476),(1977,17415606728351),(1978,2310319824512790590),(1979,25146769038),(1980,3970782161138690180),(1981,16797136153241),(1982,17419646114492),(1984,1182792796278001277466),(1985,9024618898758332),(1987,25550470809),(1988,17626208790733),(1989,34291940527),(1990,11548799724179985),(1991,23380884744733),(1992,23932512403),(1993,19364385929),(1994,17411174394527),(1995,10066998415078414),(1996,14867606349960),(1997,1182847685821391983133),(1998,14589760940061),(2000,2310106995455191572),(2002,13238136266076215),(2003,4006951489216804523),(2004,4512334934207005),(2005,11761420202710089),(2009,34291932831),(2010,13833995626641),(2011,8918308121838754),(2012,17418838702235),(2014,8530729728574626),(2015,13238136269738537),(2016,8318657665534097),(2018,4477021453314589),(2019,13238136269221943),(2020,4186954599240116360),(2021,16383207119558),(2022,6838846670840452),(2023,12006201807130712),(2024,31326309001),(2025,2310249382205471252),(2026,17626474051231),(2028,8670227180917398),(2029,33212975304),(2031,4476743353395732),(2033,25144671889),(2034,66940575),(2035,8318658069502604),(2036,8177645567419016),(2037,25145982616),(2038,4169151857939541654),(2039,28628559496),(2040,25543128217),(2041,4294759441364491396),(2045,6836922120737924),(2046,14592731589266),(2047,4510276845343252),(2048,605636478632801317969422),(2049,4565996803046603418),(2051,1968278351810740695684),(2052,31333126341),(2053,27836125838),(2054,24607800986),(2055,147315368538553383839426681022998),(2056,32530856627),(2057,60378767),(2058,1097585026463819270525060),(2059,20036262538),(2060,16245767606917),(2061,25855734900759),(2062,17626476149947),(2063,17626459626667),(2064,34288004767),(2066,145115121224402668822580431876),(2067,11794748480203284),(2068,16313948932749),(2069,2688657308465018965),(2070,34273574554),(2071,34426681007),(2073,28507736741),(2074,17555203658922),(2075,8918445423949493),(2076,13238136257932841),(2077,14250076356249),(2078,2198898610675049374340),(2079,22967089928777),(2080,4566455299665140412),(2082,14595962014349),(2083,33191962760),(2084,14821433001930281),(2086,1894190602793263113),(2087,8706511870202504),(2088,17556546616507),(2090,17417889745540),(2091,4439367835574685334),(2092,33887211188),(2093,8812477839940250),(2094,4402138085548386845),(2095,1007656318752479142023302),(2096,14250072158865),(2098,13237654558650423),(2099,2032985753218765894289),(2100,34291964578),(2101,4258729339753898044),(2102,13246177390424664),(2104,2365785162033944954018),(2105,8811377792983181),(2106,4258024414548883464),(2107,26883463817),(2109,2309344394049402512516),(2110,153671001157223430222937863046298),(2111,31452649101),(2112,1968079487948692468373),(2114,2310320026237037085),(2115,1755833985655236277391),(2116,1995749427243638925457),(2119,17626207215292),(2120,2337357418841751761540),(2121,34011454148),(2122,73768),(2123,17626203257013),(2125,15971963998856),(2126,4406374602403381),(2127,8951003659674189),(2128,4476745906694676),(2130,3429363253232874634),(2131,2310108442729429072),(2132,3876132708717076),(2133,17556546614959),(2134,16868808157349),(2135,31856872068),(2137,11970669802986004),(2138,15696548432533),(2139,10950323550071316),(2141,41756302),(2143,27017947271),(2144,8914728121099418),(2145,2183901960995908116),(2146,1182883607762180018735),(2147,11759150178277902),(2149,10875012677135),(2150,14662395310739),(2151,14867740567176),(2153,32945055924),(2154,14321487258247),(2155,8177439140557457),(2156,25550470798),(2157,8847524773337796),(2158,605636407174237379394619),(2159,3847806284220272228885),(2160,4620673727434933407),(2161,6849983638758520891),(2162,4402139596162364975),(2163,31856872077),(2167,15147331820165),(2169,8388202041261710),(2170,979405834208519798723204),(2172,15146920528537),(2173,29583829157),(2174,12393708110518857),(2175,12393708110520397),(2177,34291936927),(2178,9997661133616148),(2179,17556680594597),(2180,41484384),(2181,62220453),(2182,4265431901956637),(2183,4457592790163484322),(2185,32126885035),(2186,4263158245247005),(2189,27028959889),(2191,64317605),(2192,4618312384739606588),(2193,62212740),(2194,62212745),(2195,8316593791113278),(2196,4619860497108357181),(2198,14657823253125),(2200,8599644459274264),(2201,12393711870980176),(2202,12393711870976073),(2203,12393708111568457),(2204,30791802573),(2205,31058927306),(2206,1182882868545022357039),(2207,6886012574018337839),(2209,62215823),(2211,4511930544056861),(2213,80936),(2214,114216),(2216,3842321375841801),(2217,25140474431),(2218,28507683357),(2220,47266868),(2221,8986473002528409),(2223,3699591020825097),(2224,17480428375710),(2225,12674015933009960),(2226,32123735686),(2229,31473181),(2230,41480221),(2233,21231849501),(2235,31318429318),(2237,12530331975199),(2238,25010198181),(2239,24473325199),(2240,33864349713),(2244,16246161098813),(2245,16315023723140),(2248,10947105727113),(2249,23395327005),(2250,45693998),(2254,12803067150394),(2255,47270537),(2256,20708925582),(2258,605503771077880293263745668),(2259,272862804661098485441981129348),(2260,15208384373385),(2261,9024756727760027),(2262,8177644761330321),(2263,66650652),(2264,25543127694),(2266,51199073),(2267,8601302889474189),(2269,8318861800708158),(2270,24607800974),(2271,59853449),(2272,61164169),(2273,2183160955518882333),(2274,9023447015377421),(2275,31320530087),(2276,8318859116353572),(2277,59853453),(2278,61164173),(2279,25010198157),(2280,23398795917),(2281,17551303466641),(2282,62212749),(2283,34273585327),(2285,29970737288),(2287,4259152931316112005),(2289,3752809667569668625),(2292,1996074744839839223940),(2293,7083486392946823),(2294,9024618894551205),(2295,13836814198929),(2296,6977933679333511),(2297,12252776573075),(2298,61723336),(2299,28360124552),(2300,4511425704498371204),(2301,292686760778500389867329232012),(2302,49114776),(2304,17345809543797),(2305,34139075191),(2306,4294053211568921660),(2308,15146913442949),(2310,27418180109),(2312,28367202948),(2314,4620003849169076304),(2315,25010198159),(2316,34291948220),(2317,17626477223095),(2318,2292092597885236783),(2319,31320001161),(2320,17345811114554),(2321,14588962990616),(2322,2310106995454415413),(2324,16312066201247),(2325,17626460673695),(2328,12393708110519885),(2329,31858449579),(2330,17479757233692),(2332,64309901),(2333,33887213268),(2335,33887213236),(2336,4618310318302451237),(2337,7825802244218023),(2338,16655125145237),(2339,31856872085),(2340,17479759330844),(2341,2364720687567690043964),(2342,59853461),(2343,4618312934497517621),(2344,4620602260527876796),(2345,4619544387520626741),(2346,4006810749037784198),(2347,17551302664846),(2348,2003297550696467977),(2349,17626457521806),(2350,34291938999),(2351,8671741968469127),(2354,34426678959),(2355,34291150511),(2357,14595961962565),(2359,14864652773512),(2360,14321487273614),(2362,24473288743),(2364,4620002468326045733),(2365,44898953),(2366,11971017158466116),(2367,923853091921182337554),(2369,11758256690334734),(2373,4618310318306916381),(2374,605513308098504043514104964),(2376,6697975104754853),(2378,13238136269214249),(2379,4620002472362049596),(2381,8318657934729868),(2382,16245362598540),(2384,4186567089708147336),(2386,3970676264559777925),(2387,2310108302739021879),(2390,14039199815711),(2391,12802249225245),(2393,11056491107476509),(2395,32943220404),(2396,3699934615313933),(2397,1182775521371123126825),(2398,38060078),(2399,6777926045390630453),(2400,25140474510),(2401,8527630232802962),(2402,21380013195),(2403,10947105727117),(2405,3912690520836623),(2406,3840672102620681),(2407,21381067406),(2408,14327681421185064),(2409,2152944126853567031432),(2412,2365477294646656792623),(2414,32932973188),(2415,11056636599492125),(2416,34020880053),(2417,1182883713315296285231),(2418,4201866783256524880),(2419,6886012568242517551),(2420,24607800977),(2423,47262345),(2425,37558921),(2427,16797136160921),(2429,16039071025805),(2430,54889101),(2432,9024618898766005),(2433,17626192504997),(2437,8670227180915862),(2440,25144671897),(2441,4582214042942780049),(2442,17546996429457),(2443,16796192172697),(2445,4512343263570461),(2446,27836898975),(2447,17626196965045),(2448,8172963624942109),(2449,13766081188486),(2450,4620603907913119410),(2452,89758),(2453,17281662946454),(2454,9024618093459611),(2455,2365587137364595366997),(2456,605636407174237379393079),(2458,1668723441261932168388687),(2459,34288006815),(2460,34426680991)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30764,get4 s30764 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30764 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde81828bf908a07a8eda333850a96c8a511bcd4be7ff94a50d7caba2af93ee90e94e504cc2260b4981e04ca2362919f6a045835e896829a474859347e85121f886021e6435f089813288d91d25378512288828650f8f9a53d835e88186210d7c22604c85124fd82d21e9863253e889e1bc835e44742870459f6a29182d2607829e0a5861a1e687e104cc2260b486322ae813289685921bb802647494a250f94ce7e68a2e1a8a26e1b7907e3ec8fc240697ba1f794620a1851e7a2a62a179864229793f612988d91f7c6de974872a4fda5ce53e46c71448735164ca420c8861a7a082a64ee91d247694621b194f62d48dce7c8851214685924fd413318c8f9e246813252894de51882823e69f527ff94f653e94ba140a431069d19e7ff91a504cd43e04c81a652894de7ff94b9069c0122484133004891a3e782260c88aba47391d652894de518897609f827224894ba24aa1fe2ac875e41f9082421901a5ee900e3ff8fc653ea62a69e93f653387a281f9f0256d9d8e1f78bb631e8dde04c81a68124923528822618c82d2144896a4fd86aa55089d211094fa7009a7a2e1491b3e7a5d24fd94de20f943e1a88f9a53da20627494f9242d2262e89231237d4322e89455232d0824219d964269f1e4e6487b2a8813d21bc3a2119d25248c86b2119483f1868225200c6321a898b51fad2563f192311f8c04e78792011e9c1ca44e479b2bfa2fe7a4a4851e3c3460d298c9089c22618b476b14087471ad80091c3c6a2521435f44c9eb20d746f728c9f891bbc95e1bb8a160b7883d1bbc1ca6078f251b1c6b253d450753886b251e43fb14191e50e7d22290e9255089c012089839e3b09d6a004839e00286aa957439f0e7822600486c608980124a486aa0fe9f663b5a4321bb929a8e7a5150fed29208992ae0e892061bd928e1c3928a07183f91c3c3220e892063738aba77d86e23f38fc2449908e4449e3a349a44669ea26289b929d1bddfca08946ef4a49e9a4a24227089839e4aa8ece4ac46d35a8914d089c2261bb839e08992aa4ac86f64a286d24a39156454833200483a61c3929a270929e69b8c96328903a3e4a11d1c3c6fe3618a320048ade31a849281b929e3498c827a98e911bdd2b24a282261b4928e1bf92aa4ab86f61b08f1a0e98d261d146d31c386d11bdd2ae1b092b24aa8e021bd90a9089c2261da477f1aa994d1ddcc6a39a8e7634181f91dac39e004928a4a492b21aa835e37686f20029eb244c8e8e89f8c764a79a6e0e9475729e9e691b1c71e1b146f71b786d11b6c6c21b646ef7f183a51b6c6aa52146d30cc801216b9eee14ea10d1b2c6c200246c799b8eba687410775b8105193cad23e543679158365192ced624f432f1d5832d0bed70a0be45e315f8769177c01228e435f376a5bd0b2c2ca0d745d7244886d173cb628b145b7291a35913dc4f617345b300487e116bc01261e4597004a585161c01284b452700485d5148c0121b6450300486c9131c0121b4444722aa05110ec0128cf419f004819d0ebdee67ae432f1e1a00d0bec786848424b10c96e901fc07e0be41db381902d068c3ae885417310c879905ac1e200981d9002cec2002401300481724c8413f20b895286a90fe0cb832a478804d041cc6a2b78f4e253a1261b59fcd004c17204186c60048de604f8ed605a9d4236c83861dd8a1a068824a52d416b00481063b5813e37986c605a843a068851510ec10605c80123b591c21b1987252d8516092c10605c949e04f9e82536801253a8ac61b190f65328ffa4ed416b2868dd63ac413f0048d6a3848629004c17253c84c600493760e1851205c810653a86c651f945e37693f232f93b5004c10605c84467a094da2b1897653c86c651f84c651786ea3768aee0c8869a1408522492816604f94b606380125279d86532891a2ba882232d887a3cb906e8828fce263864e11c85ae16d98f5004c17204194f2131945e1118502148813e52d924a05982d253a9e8253686c651f91be47191c2472869a05a94ca32c81e20db8a7a2a78aa22428a121e787b60048ec2165830a980413f041817249281667a094da53a8a2a2b1897636386c651f86ea3768aee0c891c2472869a2b78c6a04f8a46258824a43c91327958e963b08c763428be63018c0a36e8dee4af424b0b48c124188352207826e22f91f20c5413f041817298e94ca4929e8253694ea28a897636386c651f86ea37683221a6949e4ed89227c68bf60388ff640187ea3f08f7a19285e210e401328a8ac625d8d8e1ba8dda2bb83223f1913244d8c127ac9062426905e0d4864e1928c2204f824a0b2a03609f85260049eea34e8bea41d45231318512140c17204186c61404447041817253c84c65178d8e1b1947e1ba8d6a0e6a57a376844696f450353c947e51786ea4fc873693a8e86110877d131c1061b1817251f94f253a8d861868dda35a839a97493f296f86f2111c5863b943ab1b79f164b5432724a92390a3d4d63b394cd094d3e2110946d) (ReplayFast.packedGroup 6 0x7d98ed648883f61aa8d9909cd2323628976450914a28c83222ae8ae649587ea37686ea44c9136418a1ba7ba9d964268fba209882a2128bf22fb9f8e0b2899634b8272413435f25d9232453801228c8a460b48ae62588ade31aa43249587ea376913244d9062765909a20788be2c6875a1dc9f8e2658d2609b9f7239d83160db9fe25a584e62fe42970e88132089804a186846505ec04a34383a20d7813205e804a18c914e48992320a584b77d4a13a49592520e4c50277b435f0e882260d78a4225e82d20e4872a23d96090e4c04a0d782264538a5a488817a48986a218c8af2495435f04c817a01283a20a5ca320c8922648e92461a895f29128f9a0a0816248f92527d08ade31a9162069417b0e88296089861a012817a28c8aba48e923248f892a2c39086426a07248542970898296186804a29082a605e898a77f8d260e88353089923275e8d8a43e4297012829604c83520e8801248e924648f835e1d78ed692886aa728435f48e924648f8e9a494435304c82963e7804a20fa4060e88aba48e925648c923e24aa6610a5c012012813220f829690c886d0a5c1323e7804a0a5a63a0e8923a495922261792150a5c83e2ae8f9e01281a62c3907e5ee83a21fa427f2f68bf64f041a77709e7d04cc17a012c32208982d204c8a3201281a67da87a609b82a6087918646b86a208b91a69189082304a20908bdf6a0a9821e461826e86b9dbe45d8be634989c64418859087df6a0a6811688d82d28968a426078591069c2260128a4225e813228c82d22bf81a61bb821e08b80322d0919e46991ae1f08296918422f08981a61bb802601291fa09f822601281a61bb802647e821e04c86322ae86c600991fa1b782d26078a4225e8a322bfa5d217d860a8448a1e0c1879e82f82d629e822e2518b0e41f90865ee9e5652a93c22fd8dc1087c22606986ee0128a4225e81320b48afe2ae821e00c8b4246791ae1f0a26e0a5ca1e4218d824269f7e45d421f08981a61bb802601291fa087827f1ca8621087c22601281a61bb802647e86de25a85120b4981e290813228c832218c8aba1cd85f6844826e0c1a0be1aa81be09181620d48f2e30497ba4209e562c394aa24794d5069c2260b4804a8968a4204c82a60c581a68d49ef1069c2a67a08a422b595d677fa0ce349919e45d9f36477404b04c82260b4804a7da87a609b821e14481a618882522ae827e23394c653982964fb427f2ae827e0d78d427d0a14284f435f50c93d25118297245a43909fd42e98d94c1069c04a0899f6a087851209b813218c82d221188ce14086aa5509fa6069a4329008d7287293f9069c6327da85120b49542140810a59e81a5087c22601282d21e981167da8a4625b81326078aba186a19e0a7821e8f49e1e2cc91ae46391a67788d8a245a5ca203421f089804a7da85c2186801209b813218c88462339fa608791de31aa4327dca625087e23604ec5120a1404b087822601286ee04c8a322ae813a98a825209f945a2af949a23394c650d93ee1478b0e1a886e241f8fb23f0901a1798642129a07d09fc6ee28c88de09f88ca918427f5148ba250b4253031872a3678e1d04ec04a04c813a50d94e60d79f52974945904ec6ee04c85122ae813a08bd49252b94c24f9891e90e413b28c8aba2518b0e4209d967c7942a50c93d204e9445042c6321318802042421f089804a1bb813218c82d225a851214086aa550821e90ca40235c9cb270482521108fe9087c63208982d255086aa1408846233804a04c8322042821e57c8162069421f4f489d251141a72b78c6a1dda23e64c410b9008d723b69cd5012c132089801220f804a0f28b3200883be46391b64678796362821e04281a6469826e2ac8d26149410b90c8109087d1b637491dd042c96a463863298991e629e8a9e1ba941a22c8c6a477404b004813228c82260b4981e0c886322ae850a012a62a5b29a7a042826e0a782967e6804e1b781be0b5821e08b8abe23394c64fb85065388b0e373907e7c089ce3f0950656f422f7e986f1087c0123b5a355042c2260129a7a142883e004813228c8aba1f7894687f907e4218fc2426810a09f945a526a0724ec410b69e96ca0b4981e034810a7af822e7e6832a7c886de0db851a066821e95983923b5878e72d427f089804a69ea62a142883e004813207ca08e1aa8aba1f7894612d8ed66a3a4a2771984672d9ca2366827e3359aaa2da875e09247df52494524ea879a52b404b142883e08982d260786329898a7a2a8832a0129ebe1f7829e1b19f991f7c22618c883e9898a9e04ca4060048a322ae97fa1f787e2251a1fe41f97ba21d945a3f194e521dc6aa2518a3287f90824038c129018aba8538d260c884b67dc8c4a882817621d47e3524945252b94c2247a6611f7c1ca583450b20f801204c822618c884623386aa1429a7a90c86aa04c84b72ae84b651994a64ef94d21e6cd8a95d44b73738dd23bb8d8a12d450b14482d2550896a004a6261cd96a22a79f9a)) (q (ReplayFast.packedGroup 6 0x39f80466538df23b38ec22ae88ce2cb8bfe52ea582988a0c27c4a63e066889e0a38d26717891e1e8828281388e504ec04639f83fa00340470e8804608981d604f82d22ae832a1d39e821de813a07788460c891464938a3208b92427828956887862108bc9c29188916320a66a48c41df077832248f41df37c83320be914659a91d21a6822d04ecada5c0874e291813a0b581de087829a488924e77e9d863618d264908916853432b01181d639f822600391de4519f6a0a991861bd91d10c8cada5c0897a0459fde0eb42d704e83320b495e64389221077c74e04e827e488923e3dd91b904ee62245f40470e881d604f833239f822604e83ca2d0802201183c62d3914646da6228309f6a45f91ae33082ba1708c8200496aa3b691d299791dd075c3a204f8e7e08982d2075a0c21b4914605e813a6b28226830833245186462b68a420b4a41207741d704f82260b48aba00981d637c82d6008804646b919e83d891e89ba58245f907e06688e10b5c13e0758df2009833239f82262bf8aba04e968609f924e207923a4908d8689ba18a41f92224069f5646e41d704f8e7e089800e46b919e477891e1e89f0e960a62237286de066a00245f413f0e8804a4658e7e05e82262ae923604e821e7a086ee144832104ec13a781804a520947a98d942504ec17a38382260b4801204f9f2a747813a83086d24939d7a48c82d648e832a0a781d66b2432b1ea8a46747833200482d2255849204481d68f4a1ea80542d7089a0c281d92221bf83322ae849248f892a1d7911a2939082403a41a21c413b089813e05e8df27ca833200480260b5813a4939232490832a48891ba1c584d21a3432b3618a321bf8c822708e9248f91367b2909a7b042d700982267479f2a0cc8aba0d4832a0b58d860a795e6490923a86292210d4e62208942d70899f2a2ae832a36182d60d4835e862a26e4f9907e96088224069f550d7d4ae25193ae2fd8bd90d4d3e25259492270944d0b5caba7ca832a3618df20898ade0d482d6862a26e4f69086426a0724e342d72b780267478df20cc801249082d62d49dba27a8c6a7b28c4235585d264c43533618026747833248e93e2525944e9608b521bf8c8206689ea3a493a620791360fd88ea3ee89d90cad46253394a289e93f504fc01205e804a08982d22ae919a48d947a607813a51b8352072836e29e8a962a78aa20ca813e7af94722ac9ffe349826e1d597fa337435351d948251b832289ba5d2421944a82493a105ec3a2003c04a089817a003948a47a832f09f9255003c22605e800e988804a089919a521923652096be29ea0ce1bd9425003c17a3b68e1608986d2003832e09f924e4948a320d49f8a48943534888226290897a2bf80120a99216186923292183f66ef8346697432f01282260b2c21e48d400f1b4822605e8e162ae800e0cc827e4939252488923a28c8d86372a18a490864648f892a8a9912909fc3320b4981e3d4a25a0b5804e7478621003c6d205e8e1601282260b48aba48d832260781ca47e836e1cd832a186800d05ec17a089a622012851248d417b385804a0898aba1b4817a52294fa49594e60a58f52535946a9018ba25118286094d4aa247827d05ec2260cb817a0e7817a08982520b294f649482863d494422e894650b2c2260d491327658fa20b242533d482510b2cdca0898a2284282c905ec04a0899236520947a0a18a3205e432f089832e0d7839f8309252089a0c249392460898c267c383461b790410d7c04a08982d2910923651e946e0728ab20db947229e8a9621e432f2ae832e53d93fa529a5c6534432f2ae804a0c88226372835244f832e423949a2afa2690d4df0e3d486de3c3432f44c913e7658fa2423911a7a38cb90c8d3de520946e97194750b2de8e50f82864934297522a0c2495427324aa269094d3ee51688ce27094c505ed4868429425012c04a04cc63214086aa002410b2cb968a5af8285012c04a34383a20128132042825218c914e489817a12d923105ec04a2bf822605e8132042825209c923e453897a28c8a460b48aba7f68296494877a8818d964959242245a4620e79086840909a83689b10a5c04a0949226042897a04c8a3205e82262ae9ed6448908e91892427e287aa8ad925509cca460be89622b5876e76f832e22d8d1683942530e8810a05e82260a987fe7a08012262813228c804a0c88aba494923e1ac8dce20f835248c8d263629ef629c825243392427c089165bd8d065b4425348c92523738ae63b692561fa96f61ba913286e8fa22139061042c04a3438132012827204283a22429245042c27204c804a0a5810a88183a20c88aba2b99246489925648f89761a882827c795f23769f4240f885241a410b09481090a5c13205e804a211896223382968818c6a0e889760c88aba2b9922649586a27c795f2376903e0588a6641a429721188ce28c83a24948f9a48942730e8883e0a5813205e804a0c882262ae92460d7923e04c804a48c80124858272) (ReplayFast.packedGroup 6 0x38d8e4a1048a062b6897a14483a1104c2da2878a8242243fb7a08a420ca83ae0cb8ada7bc89ae0478da20b6a0aa39ca65612581f90ebc2367cc43531ad869e4c2432b2b683520a6811e7a0a1f22d08b3e77b85120ca83ae0fe96fe596848211a95a65a096ad0fec11e0a683520eb8ada0cba0aa97b8e3e2cf8b4277b82da31a8cfa7a0832a144a1f2290897a2d587ee5939c6e0fe8f52890a2b225186b64c543fb0b6897a2908da228787be1b3829a597873e59483f90ebc5122cf8b4277b832e0b68a427a08ada25e8e726f58a8637c95e61b3873e59743530a6811e7a08ada87c8b362c8832e25e8cf614483521e4a5ee38d83ae55fa0fe5999612592847a58843af8fc83a31169931047cada2c8832e0478e4e39489b297b829a5e383533688b422cf8ce233f9dae013841292f42fb4de826b8b59325094c2526ae84b2671425312f84a6672411f7a08ada87c82da2d08b3e290897a2d58b362c8832e047825233c8bc62f28bc22f3a4362a085123408502866826a7bca5de8a682fa551a0fe7989c5e5c38ca60f495b22519b5109addae422804e7af9e62033411f7a08ada87c82da3688a4225e811e2f58bd228783a20d489b2396a29a09a8242549435397783510e8e1f25948353549a29909aca828a68df608d9525047cda20b68a4225e811e0d48a1e2f883ae2a285fa09a435304789b23968496342411f0478da27719e822b6a1f22d08b3e25e832e0a683ae28187be2f7804e97797de1198e4239689a675591fe0e8851212490de0d4847e3f54493717a35e5c38ca60f4817663484a663344670a682da3688b220cb8a422b6a5ee119978d0ebcda27a08ada87c82da2d08b3e0cb8a4225ea6562878be2104804e0eba5ee82a8e650ebce5a76b8d0a08f82f9047cda20b6832e2908ada25e811e7bc83ae8a68a1d0ebcda277199fa0b69e821efa5de0fe83ad047cda21248e5a0b68b422cf832e290897a8a68a1e1ef811e0a689a60139dba47f411f0b6897a2908da277199fa8a68a1e1ef832e7a08a427cc811e0eb449709097f9124cada0b68da22c8832e29089b297b829a5e3a29a119cb422cf8ada25e8a1e1ef804e20d84668019e0214044673998df214043fb2d08b3e607a0bd047cb422cf8a420c1811e84485f647e43af4ee897e4d443a3290897a0b68b567548da22d08b3e7f68a1e2a99ef21ef815a7b8439f68590ee78f97d1069c1a6382435f10c98cd0d4d77a63e843666a432f2b682da90442fb2be82fa8d78ca671799fa05d83d2559432b8d78746717432355ca3910c7d2f64cb87064b142fb596a38a56942d711e99c90b2c2ca626848e67642cb121848262a429725e8ad6060a5190a3ddca54e427f0c79f2d009e07a009895a23e42532a48a862f18ded08bd20e003925d089cac63fe41df0029cc1075c00a7199db26a3417b249933904fcb2a156410b10684162ce802e15640df00280dd012c2c64369ea9011c012150400f0e8800e011804a089810a075802605e410b003813a0129196466994e5208ed20e49485003c3a204e8ec2011804a089813e003829632a9fa9003c13e0898b16089804604f81de28c810a04e8ec2539800e51192560a39f1e0a08d429608f5240f9052765819a51a901a3eb90f28328be608b94c294195b61e785b652a422f5398d425ec869a21693c104fc10a04e804a1da9425042c046012822604f8b160a58226011813e077833204e8ec247994e600394d6042a63e52aa38653041df2c594f904fc13a004800a3b0804a0899196466994e520947a48d8ed298a828669e948661c946e51d94720d29ad104ec046089804a04f813a0e881d70b49e860a5413b0e8802604f822604e804605ec2d27a191e60cb413f011804a522813e51d8caa69b849504fc13e012804652280c65099482089813a2ae83a228c919a46581d648d946e47ea26e1ca9086512909a95f9f8e5218d263b58712427413f089813a0b49e8204f9e86012813a0899e8204f8aba52083a2075923651b861a69e944a51d879a4e8413b012822604e817a077a2062c5948251e944a2e89425077c17a011804a52294fa53994462e88f5251a417b0e8804a011813a05e82262ae81de1a58c0e004813a2ae8226012804605e81de90c9f661a5919a51e923651c9a7a0a1947651b89926b441df47a91e652292560a59f2a9888286535a406094417b53e94824748c0d04ec2260b4813a7a1813f01191e605e413b0128496012a442131948651e804652294820898aba69e947604e942635c82822e886be572944a2989cd62438916810a05a058947233281e904ee62a46691960a1861a51b944a247a54d003c046479800d011c2260128e7e0118ece04e83a204f41d746582c904fd4822cb968a474827d04ec3a20118e7e012994e04e80463b38e7e0898b2e5a291d23d4a6220a1862104ec2260128e7e011994e3b38aba04e88462cb8bfe537852a960a622830892a066889e0a3a18e854a1be407413b3e7813a089804a))) (q (q (ReplayFast.packedGroup 6 0x2f4c00e50e4bcf1299301054c1525fc45d731285d50eecec60ee484f138884d2cfc0122cf48e301888e12f1c11695046f31ad86f10cbcc6e0cb41c303f81c10eac3aa924484f0f0884d2f0cb9e2e48d092eeca765cc4b8702481852dad81689188b92cfcb3e5f84b5b33d99312d5c0ce013470b7729dda88588b9036c0da4a145af1c285ad2d4e3120ad96de11c961d1f2d2c64de93721f293592d3d3164c4920a8f192e12d0d27e49b4b3f14e8d91001d20a4c593124b880e20014b3b18b853a18a4b1b7289cb665d925a6114b0f73a9ce2616925a6604af300392e12bbc7a61a44aeb4c98ac753a8a1e4624abf545951a2a94ab39678385299c282298de665364a5f0cc8501296d0b23d49271294c35250986aa4c04a4f3858eda6934a1b2868ea528ed45e0039305289d24a0039209287d4ea0039325286cada62049df71b84ce65e49db4d786624d849d33d49f0e1894687290a5ee5e39df901ac7ce01a8b6a1a149cf14b830e18b468721886851b3c2fe0c386cd272c92a24593850dcc3563968e5213142676bc9a6a1639c55098c26234682668088371042c5fa04249c79129ffe0a092d9233c8ce53649c35b1965a15e9755262c01218844c71319b0a2629c8526bdcf66cd858e6a4493324c9b566be857e68f493324c9c7215d9a9d265db5a6a8857671d49936d69d321639aa1262c58e69f493315e858e69c432748489320c9495b1dea155255c0127f58d69254e08e189494f4d792c62e8937909ac0f609a493f6069b9a710a2be70a4923127a2a1242d7a65f148f752d800e4c548b795694b522bc8ae6b8848a64b48af11c847e63a429b0a6804d0d5c01250e88ae0d588f522bc8ae00388b523dc0128ac48b7004930122bc0124d641db07684591b6cf8e4c842df1b68909071cc3a11741bf4c8947e1ac94ed027c96a60581be027a58e8ea812d027c09e605896a06da53906fd816027896a0ef82e60b786fe20881b78928245027c09e06d88a222b8c5e2e78ade29d81ca071896a0faa2468df8012025892106dd81606d896a06f83be23d86fd04ec13a53b41b725a9dca06d409f027801e891896a60581b708888b9027c1ca07181b606f896a0ef804e20888b6025809e02088fa20c88ba31aa21600489233338cf233d89228838ead248c91a20389224bd931a4c4932e3209891248c13a1e3941e6a0949e1f39cb5246ca4a00386ca53b490b4c286ae4ca48b70ef804e20888b523eca9a29d808e22dc09e22d48f716e859a7c848eb00296f9239cb6a1f38bb63cd48e32da87d609248df65598ca15f99bd232d04a4da48bf4da904a52d474f53b800e59f42972b5a272257882e86aa2762bd87721d38296952487b088a1b121dc00a7054873962804d21bc2367c94867611981a11d9779216d77a663991639e99a904ad8168859dda04a48530608799119c00a733429711982950a1c4660a1484f1199279192c46619247e711987e5212c4668d2483f119a3f50bbc4660bb4837119a1c120ac46683e48271198c35208c46676e481f1199e110c2c4660c248031199f6d1ffc46677b47ef1198f911fac4667fd42cf11982cd113c46611347e31199edd1f7c46683847c31199f791eec46657642e311982e11e9c466780479b1199f991e0c4667af477b1199e9d1ddc46678947731199d611dac4662d6404f119804d1d3c46625a8ad625ea34d1d1dbc279e84723f546971a59c1664f84826bc43bb2b186c20ee472b1ca9b5e11a9c3d1cac48611e9ae1190c6424ba4713729848e6644643190848612398e51c1c236762412b04aa3d91bfc4663be46f7119830621946f31ae93291bbce1619143a71ae93bd0e6c3a60e646eb7159a6a2639c291b4d9aa6da846e71046c709497dd0dae1b2464836a75746a32c284ae59d469f6ba848264d46971a5846a92046976ca847663e46471919b2a63e848e6dd464793c848612099b5190db4e12099950ebcbba0eb4617699846e63145d31749a31164c5926bb45d3691847e62b45936dc847e63d454358d963a2a943934708392141c00e45743cb0f183ca141452b0b68615146c4325f0450b33e9931141c3325aa44c746c9ab669344b729da1b5129c4a650e41c31ee81c28f844a7003a2b1125e25273044930029c91119d1ca459800e8da441328ba1f90fec7ce61443af0d892650e8e52e0e89b7611e9af10e8c46a1219c4d0cfcd9e0b6833e508872a0e4d15e45b838a470433f45ea4ba0e4432f2b68d5a4e287822eb411f2ce811e25e8a420b69fda1eb8b3e2cd8b427de85b60eb411f0e8833e7a08ada87c811e2908b3a2cd832e0fea48a15789ae00ea0aa544846264c43fb2d08b3a2c8811e1458c9a10383a23688b3e0cb8ada37ca19a1c2844e1ef8be233f8cf239c43a30478b3e14583860cb82da1408df2866a0f50cfc11e0b68da20e8897a2908b560cf83af2bf83850e8c11e14587220e1432b6f4842a61f411f0479e822b6a1f2290897a3688b360cb832a26c9ef20eb83fa) (ReplayFast.packedGroup 6 0x51a3410c9c51213384d21699e21084c7be8f8406f125832601b821272d9cd27288f6e23943272939b7e6d19b5a2158c95084c46a24f40a30088cf6144818e31a8a6d008c62233e8cce33c862a18785120848c6a7a080a2151875671b83261928db22aa802227c8a121399de2241880606943272cb8ca60c98a460af8402411475731a8cfa33c83be605a37e834880e67e8b2e329a3c62ff949d151c51215140a333d861e14480a28df8696151c4ce31f8385028c21231a862233e8cce33c8cf618a861e14480a20ef98160fb85be166a0d2203801a1d5844e21f85463068b19151c4de1368b0e5058e31113e18213396a9028c62218a82127a08c6a33e8cce33c8cf618785121a583c613384d2132840a3379d1e37c8546113829e028a4a22919f91151cc5a8f887be28488021fb8545337c87e006815a77894162038e322c34c1b203886630699ba667993e663991666a87da92c4c1b11d9c3a4969c29084c6221598cfa3338cf233d861e1448a6e30681de72d9cd265d8066605a37e203a4960849845019d9761a59b2a13484ca0198b6e684922e6ef4c1b18a851230682dd2fcc3320e14b8f7108436606432b1218af2132832a2dec43610b97f52bcc48611a83ce11584366044abf13484de115834e249c4322fc476714493b6485892624d87664eb90a64e94ab35e28c210dac36a2ac848e12198dd2accd1e6c34aaf37f867e3b68e160e846ef3b686ed2a3d1ba0e14213084923929bc61e0028e1681782dd260de620518ab1248c51206348c3144839922bc51284a461f99485022978012806a62218748933618aae3b3a14d21adb5608598f5215db6a6b384325f9476721593b51d2c8de11f9d4e720857e6ac46a76fd9a6a15f9c551a2df3218b452b5c898c1146c62214a862d0a2c34e0a288ae11f851a6ae463b2b7812a3418709169e1b20e145976df9c5211b99b9157caf24ed43b73b0a05e32b99321339e760ed427b09e843610b97ed0edc2de002434f6b19b5e10c97d90a2d8ea63384322e3424f6b7847e63940b71f590ae42d8fe23c09a2a05b80b5068c14a1338eb67608c3d039c14a06440d71a986be4c2407303590e6776859a02383ee2c980e68ea8a9229ba47239d9e6201c82de5b74073035808e0fb8b264399dda16680e657382b617aa4728e6897a15b8f2a11e88925bb96b257a96da570824e5b385e201c82f283b952d01cc74a01c87663b78fdd039ca962a486921a284ce83f40d725e856e3ca8a962a389822808a6e035a21623080e60d585ca716843a7b49e6e2c981a20a2834e11f82b6169865619e8d0e0df886a22f434f0d58a962a48a8e260898627e89fe2808a6e279958a3468abe5648596194855a17e82b6560892255a428b25e856e3ca8982261971a345954a3d7973615685fa1f5966e10c93c5068ded20d58982261855e46a8d16346847e0ad40e7035897a26181a27fe80e5068c98225ea159039c0d68858cdd035c97a15b8f2a2a58a92159801216e859a16f8cde0a282b61a480d60d383b65b3889255e96b257a81a22de93b205d824e52680e693f43b725e84761aa958a557898e51e428b2e783ee0068a962a48c8e21f84ce1a240d72e783ee0148a9625e856e3ca8a920ed843e1a4863a5b3889255e96b257a81a21d293364bb813609380d6039828918ec97a11d958a557959e55d898e18e4cdf29b897a15b8f2a2a388c234b463b18e930d15bd81615b4b4b0049dc915bc56e16e856e16f8b4a33789fa279a39a34a88112d2cb4a8928cde15b801234bcd2e34e88923d78d32123959d34ec97a4c74d2f2a48a6e39d897a0d38d3234b94b134cc8923d7848e557898e5624d2f25e817653886c255e434f57f959e0d396ed346d55e567857e55d4d1757d973e15f96b9343d71e57b857e5ad456f25e89867fe856e2d2c9e627e880a340881115bc9fa279a43e201843a8928b4a0908a9229b8e762a58a8e25e83864648d0e4c08d0623a86222e085f6580856e5b04cdf2588cdd343c00e53b943a82e94d9337c9fa279880a335e3822014cc3189a3fa140489b2269ada1208cc1332cc0612099c9226c89a11d8cc3226992211a98dd32fd6565968aa532ec00a735469f902869e11d846a63c456b54286ca4d14527149856a2f34cb7289838532ccebe8288f1d0dadb2e65f848272340433108e860109d9e0da4ca31f687d26624c9b61f983a11e980d325c07223948430728b462104c7f134a1b29144c7b6d284867464b5728089fa2618b552facbea7444c6f67d9bb212182d530ee0d630e847a1219add30edc3211a9b4d30dd7c211e97d90b5c2d667d4c33665847670c4c1f3078c05309cc2664b848e70f4c2711e84766684c237119cc611a9b6d304d9ae73184826db4c0f5b795961209645301d89e626846a6284bfb3109f4e0b244571ca9abd0b2cc423c79e5a115418b0b292f9007c03a007818904fc3e60fa801e04f4bf311e9ab92facbea11e846a6cb4beb6b684867074bd732a8649)) (q (ReplayFast.packedGroup 6 0x3b486ae51f41a318780a60e8810614481a1023c61e02983a2041851202381a393285a5023c61e02983a200f861e029816600285122ef8536023832a2af82020b5408f340821a30e401f007808d029c8c20bc8106187851213584d2132814a09e82be07f8cfe34081a21698b8602940cf8f580ce2f2a01107fc27a041814a13588c2144a02e07f80060198b26573a08e85541ff041814a144818602482be09e84ca13484d6187849a07f82fe06885a507fc8c2041814a144818e0af84d234181fe2b78a8e15142bf13488c204185122a39e2109ee4f604141ff3b6a4ce36b8c3d05ec512036416f32982be2cb416783a8c36121846a604410718785120418ce23418cf62d6864213384d20e683860b4837e87981ea2668a2600382be52d410718785120418cf23338cfa05e800a05680662cb816605b81fe13484e61a787fa226416f13284da17e869e22698d61a08e8218d9489059c16605b8a4a31a931507fc61e07f999a639990a6649e3627741ff1d985120198b2e07f83d22f3820b186839907fc20a626417b0418cfa33c861e144869613484ca05e88ae09e81fe0c9d9aa63e842e64541ff12099e207f8cb509edb5a120999d05ec1de65d9b2a72d9a126ef81fe10b9215056cb1e38a803e0b7410718785120e6864664c838613384d292d8105023c5621494067230808e994803e187891a056855e0198bce0f48eda6ca4067144803e994815a157861e24682d202380062c98b22159806605e940e108827a33f83a213384d286c95cd09ed1f20e0417b001808e994803e187891a05685661bb8067187851233d8cf23338c667309cd20638065056e652023803e001861e14482de46e87160cc84d21a0868e3b6815a05e8aad023c512187800600f808e994422f0b49025023cb9e2c98eda385862a0b4a6220b7808e0e584ce2c48461023c08e6009e6269241d30748005079c70253f41e3732997211f9c11074c51205ecc66063416b125827a215846a2e3415b385869500fc006187803e18a8b222ca86222cc88023579f720568cfe2eba6522c88b2a2cc8802187851205a941613481d22e1993105ac2d2400415b18780062c88b2a2cc88021888d5e7dc862a14483e217a859a8f983860b4816a0db403f1618621001c61e0088006341815a0fa81e605683ee005a37e60580063418d023398022187849a00f8e2a21382de04ec00a0c9403f05683ee0018d06243803e008862a18785120258e1605e878604e932e4c8932a4c193263c48d8e160413b0e18a2604e8166378417b05ea41a1e3997505ed32a4c58f6a482415b0018d0600f802218786460ed8e16008803e187800634186460ed9932133836a18a84d20418e3239aa64a1688621041d4166f58919028c46205694160e1400700184d2133862a8d8a651001c03e008862a0bc861e12699320ef98160faa37e0fb88ba02585be98b800639a80a23859d0252c86ea04184e213b8cda21684760de4107008861e00f993260580060fa85be39a83be0288e16740a42a22e851204194b60e1800e05e822d028c51202841a727c8a122029fb5001c022187803e64c83ea16685be0fb8096605862a0bc81a665181e20ea80061c68bba75f8ed9001c61e18a82f2008803e64c98160fb80960fa85be069859a65181e20ea8cfe8df880e22e85120b786da3b5873a00380050eac022187803e64c83ea1668682893a6520b786da00383a9078d52a72a9c961789cb1041c022187803e64c83ea16685be0ef810613981e21a0842a89341a7008861e00f99328df981633f880e33883ea16685be22e83be100868289381a604181e210ace3210a8a9a89d877510ace1e3118779069c512069440318799328df981633f880e33883ea16f859a22e83be14484e6069810793889062a6883a28487b6348876900fc402144862a34181063b58ce28e58022187803e0639512503844e10a877a0e1872e0b48826387809212d442b544818e2d18832158a06a0529da280b878610a444f78b8959041c40233f8d06008862a18785123b6862200f818e50381062b787be75f85a21138a9e8ef87a51efc18e2b7940e544803e8e583861518c3a1d58982013475701e80922038a0a28945470639da25f8a3bd100c61e144840215185a7063800a385a35e5ec877d151c61e248a43229b44df2bc834e2498c3510ae47614944038e5802218a82f2187851212683a213584d2132814a0639da27c9884602482fe340837a1009b767529be27439d2e344988d029c37a1009b766239d4a68b9be27439d2e08187d2234842a02944031219b466d699e296697e50dedcce72d9ca2684a59a61142ff0bf8326121988e68b9be274f8f66743432773381de7289bbe8a898450bfdb6a6d19ace5f9a2a26dd406f6cd84921219cf1008c51233d802201b803e028c8360e1406f028862a008a3961888cfa3338cf233d861e144818e2118c6a22a83260e182d20bf91f201b42ff0b484de136837901bc06e0bf829e80b9e62) (ReplayFast.packedGroup 6 0x194887901ece4e394835600b97425cf80ee03f813e38e8e5604e93d601e413b3958e3a3948e4e5cf80ee0d5802e03f813e5d08aa604e888a742413f197850101ece4e3949d0a0d5802e5d08cfe74e973e03b80fe38e8e5606385028fc865201e9f0e622823e1f5880e0ca413b0bc8e4e394835638e973e39597427558cfe74e83d60f683d2211888274a87ce1d88ff23c19e1a21b988903fc0fe04e9c7e15d9aad04ec58e15e9a7503fdb72691857e6c0402f03b8cfe3938e5638e8e520b590720d58f860ff81f23a98846755850202280120e480fe0aa888204e82b20bc802e1bd83d20a4857a71e813e71a429374e8292742413b3938e5604e42ab00483320aaa5ee3ea402f6d09b5e07c8502004839221288460d58f8622c8a9e04e82b20ae82f20c386f65f6880e826834e698802d04ee5ee06840ff1408e5641c8e3a0d58e5203b8e4e33f82d63e183fe02280120e48ea67558ec24f588960cc87a60aa8faa03f896604e97da6d79b4e1f682fd04ec3563b081390cacec20bfc26a4d942d7140808a41c801209782be78c865e19489a27c393d65c18386281973a798a5fa08d95d25cb881655383621f693650afc012097a5ee78c4293826988904fe09a60940ef0049dca3948e563938cfe1719dda87d850204f80ee74e9d066689aa60d0898e4c7413f00481f2781838503bc502395801287d8e523938ec203b813e3d485fa17f8012776a33e0f985c67728d6a044838609a8ef60a4936610ca53a2fd8ac64b298610a4da5a6f79bc664383425fd87d6263933503bce523938e0e0018356004a33e17182be77282d61f59dda14a83ea2d78b220f98052005841e0929a5a6f783421f582926a69ba63fc82f68098f0603b99fd0b5dd0a6a5857e71a41735f69b4e6b1817269142bf62297b615f98250a6db66690857e6bf427b2948009057c33a7558aa60578745095c55e93a800e074422f0a88299056c592056846e1229c49086c9fe00f421324297a660a858e5ea420b08292d903bc0aa03b40eb03a8f71083c2f6178420b0d592de4dd9fbe4dc42030d5838607fc26a25341e34ed92e2157a2e5076c0122f9826a1f241d34c183f64bd41a3004862d05ecaa632f858e580416f1d286a5049cd4e049848a093415b64e847266c413b0f48ef5049d8e6665847264a40db148850237c8012503818e26a8ade0018ce20e18a5e82d8dc67bba59e189402f00b8986095a4a9029c8b64da40a3001851500fc6561968666076402323484be501401f1b38211001c0a600798160018cfa33ca24a2038cf62e780220ef87268858cce144803e9708802368840e2f8861a1ed80da028816e3b8403f029803e001801e2e7802231c8c2e06840a700f80060078b9e008a3aa8858cfa605861e31a81a20b784ce2cf853a31340a3144861e00798160018cf633c8cfa8eaa24a028880e2e78022885861a05e40a33b8886661998865de84d2906a5725e8403f007800633e8cf2892a3aa33d861e14480a200f8d2600780062e783ee008a24a8858cfa33c8cf660583be187849a21188fa00281de14f9ca26118e7a207840e6ef40a3605880e0028b1900fc01e001a21633d861e16f8cb9001c0a600f801e04991821868126029803e13484ce14480062c980a1049c03e13480a646ea651029c62a144803e134a37a0e340672f3a6061bc403f144803e32b84ee13a80660299bda0e340a700f8ce23368cae0198ce6138801e605861e144849a049861a029412704e861a8cf403f0078512049803e600814608b838500fc15a00f861e0784127056803e007861e144812607481e30028395074e39606389622f0412704980da0029845056c03e007861e056806615c81a31bc82de16b8bcd00fc01e144803e60081460e1822e0e6403f00f81a21878d06007981614483860e6822e7748a7a078a5ee07481fe186806507fc01e0ef881a81083e200141d38cf820e48a41a3187801e14483860e6822e7749f7100fccfe341801e14480a606882de082803d068c01e18785ae019871a94840a76058bce1c2a33e1ad880e2d3408f3088ab211e84866ba401f02386220e480a60078cf61878cfe3418c3a230810614482da0639512503838698e87221d58825023c8c218680a60078ce204185120018b2202380920749e62068850d074c06614484a1023c0062c88106144808e068d40e108408f02380a600780663388512128850d023c01e33d8cfe34181d212d8066029861e30e8ce2041851213981423878a127e583861d58185007c8c2068861a068a4ca023801e33e8cce33c80a6041861e2f381d22118c6a22a8e16203849607f8f6e6119b2a7349ca272d805e23941ff1ae83a653d8bf652941d32488105068c08e0748105007c106979808e33380a6230861e1448306007a4ca1868bce06885a692741a317d85fa143401f0238cce041861e14480060198b2a3198b9638a801d023c0a6041861e14483a2002808e97981a200f806632b8e2a92d8536756a302)))) (q (q (q (ReplayFast.packedGroup 6 0x2c813600b98ca00481b2772998e76a99be263835623783f22caa0220c49fe226d810506cc0b204d802e632803e0d598fa16399be442874504dc01297740b302880b210e816200f802e33c874502cc21a04d81f210e816200f802e11b87461b4822a090800633399e26d6859612c9d6623490d23c581b202c9ace4fa80fa5d3421b086843a00f802e713910a00f802e0d580129778265086c43a058803e00b8c4a1d1415f2b6910d036c012351407f00b83565d58cbe163960500fc03e140910a01f403f140807e187850219a86660048c4200fa5ba2e9801a1178b4635b8d7639789ea0a3403f310850219a8666195865a00483921488e5e27a80da00f814a83f886e2c98b362d1a1a695b882a8778afe28381927689f82269a4dd036c66a195802e2be821a3ac403f14085223978c4219a8666196835600480da5a1803e869845e540815e0ac8307299a35d036c5021958c422bfa3760c785020d582d62bf956605d80da42288bd0b5c3d28a642b355795f612295dd057c02e0d5a4a60ae815d01fc07e0049ed2004807e8cf865a19588c618ba08e14641db00b8012198895280e41c732981768d7413b4c5932626f931d01fc35601f802e262866238581a267e83d28d7869a3d4813a26c8106063e22a8b6413b195802e01f898a1988e1619a9f128d78ca605d835606899fa0f48666004961a0c3956655898de0018c425c3852e5a198ce54084ba07198f101fc02e0d5865a27084c619a8666004852204e82b225e8ada00f807e35a413b148898a153802e1968356131866a19580120e482da0c1830e7c3813a8a5826a076845210984ca1da818e4988be61f241db00b86560d5865a1319f0e8a583d2595813a0c18522270866a199801231089ce5a181da06342bb00b83565b0965615d9601035c0d61c393290adc9f2827429b27b89fa14b42933bc8c32123847a64a428b834825f3b58e69084c0061b786e637f8e1d07bdb3a5f440c30308245063c02e0d588566f9857a5fa417329ea659056c00e4ca414f053984e73687d6739414f053984a1f69cdd053c7d20fe411b601847e5da40ff0f4828903bc8e25d640c31e289fa0308aa605580ed03ad9c2673857e677402f00b8521026c91e4c6407f004a01a189407b3b580061cf404305680ea6fb857e174402f14080fe028807a00b8e4e33f835600480422798a0227f89fa29f8a9601c878a558963e0db95aa11f8d6a0ad865a1959616589a42201f8362026951e204962e1f59365041cd664dc40430288e5604186560469fc6010411b0018d6a0468ec2028826a4dd810619980fe01e8e3a3958cfe00f8c422818af642285b634185c622f89ca150411b041865a01e8e3a3958e4e0d5800600f95e210ea3b5041c0063b080a2041826a03f807a3948e563938cfe0d580123b58ce27818d6a4dd89b243a93724d989c622fa53618e815a174811a350828224b41070048cc203f807a3948cfe00485c60c8830618881063d4828a8a540ff0049dda03f410b3d480120e48652154855a86c8852053884103fc502028807a38e8e563938cfe0048ec2088823608f80fe194a1b235a810a8eda3ee8a5826a18885fa05c410b04f801241c82be09793d626895ae58a836204240ff14080a20888956960a29603f830e41c823e08d807a33f8ec209a810a041817338e8e5633f8006338803e1b18275042ca06590952220593661f69639041c01200189cd03fc0a208f8236088850201e8e4e33f83560048ec20848932255a58209aa3de4d987da0a640ef07b88ee98540db195813901ece4e394807a03683ce03f40eb0f380e901ec07a14083560f48222255a5828a5407b14083560f4818e14083560f4817239483ce39383560f480ea1408e5619580428a5402f3948e3a3958e4e0d580ee01e83d2042850200b865a3e1818e041803d063dfc68a5402f140835601e83d200b80ee3948e4e056857a6fb817319481a27c3a295042c07a00b80ee3948e4e03f41075cf857a5ae40ff0d5850204e865219580eb6fb857a056407b028801233085020049e0639480ee01e8e4e0d5850219480fe0c1817101ece5203b80ea6b9802e1408cfe39383560048fa67c3818e03f829201e810604242936b9822a676836212a810609d418f0c185027c380ee394817333f801205c818e8a542778c992c1063d646592834e0c3852d05cc0ee00b810503ac50203b8e5233f9b5e00b98ee591964a38e8e563938356196803e19580fe126813a07c9fc635a82f20c197da1329ac60d380ae03a90a104ec3867c3839901ec1f26b1849e6d7834e05c83ae08c99d900bc0ee3948e3a3958e4e00b807a0d59b72691964659280fe04f85024f5865226e9b42263835609d94da4c79f0e7ce407b3938e5203b835600b80fe04f8e3a3958cfe01e858e57d9aa657e9d5614093d61949a9621b80da5ed823e08887d620383760ca407b0d58e4e39480ee00b80fe01e813a0e485020e68d6a194885104ec35603f85020638d6a) (ReplayFast.packedGroup 6 0x60f846633f9cba10d855d048c236004812625aa0320279b1e11981ea0018ce233f822a7319cba682a59e0db82e60ba81225d287c69659bb5049c0120279b1e11996de5b880063388cfe08a915a72e8d6a8a5811610b9bb60c480c1027c012027896a72a81f2049983e1c29816727a53a01887d28e6a39635a9cba2c88b5e0929bb6186800610641276058705047c012119410b32ba225041ccce33d8ead03fc0126d69cb611a9c3903bc0122c28c3903ac0120e8982219140d703598b5030da6292140b308da39a605880d026cdfe0b7407f0048c0e121848e558404309484be12c84866e5403f00484de115402f6df8486752401f0079c4e123993d007c47611e99b5004c01e04a8e16004802e028812a0fa8b2200183e6005841e2d2a216439a53a17185ca07c9e6e10e801e26e803e07198ba62c80ee62f402f04a801e026801200b80427cc8a4229899fa01fa35e0d5869a0f4818d026cd6a01fc01218b812a0078a1e8d7800e00b80420b4831602699f900fc01e0c1835500bc10a00b804204a801e0e4835600f8a7a0c6825a8d785021488c6231a833a3968ca635a83860c3a2da34f81061a182a225b8cf280a403f00b85223988e5a010801200f85ee3188c6a33c9e1662085de0c38686281881500fc61e148802e33e8cce00f802e31a812a0078356071807e0f499f900fc02e33c8cce1878cfa1488e623918e5a042804204a83921cf87428b08606153860a2008be25b5838628180c100bdec6042838602c812a007861e042830e385850237ca35e010803e004839200b83561a6898a67e83d28b6a22a041897a0a88ada047852e39987e226980ea329a3f205d80fe63898ee340885e09340eb20c9f8102cc01e04a861e5c3810a00f83562bd83220228386798823e67e83d258e95ae2c2937606a94c9010c01297780a2004862e0c48302010801e04a8e163968e5e67e898a036803e0e48356090822a04581260f480b214085d20cd813620f815d010c04204a801e0d58012385862e0c089b202c8a6235082f9010c04226282ea02cca5e8c880a1010c0da05b804226280a217d822a04a801e0d580b20f49b566cca19667740b367e801d010c12a007803e0e48356055816e24c813e2c2924a01080b208a9aee6de80ea23484b2532861e03e90c22528a120c2416f0908385055c35600f8cce01040b300f835602c8576185413f24c886a085995215d98c504dc01e0d581062c282824c8412b00b8502198898902cdbf211b9951026d4f2361801e0d58a42291949e2988bf6886407f007803e63498de63986a263c401f01f809a00f802e02c898a026802e01f810a004a48e0288d6a09a801e22f8522396826e14083920d58662153a2960f498fa05d820a0478801042c17214040b3171874501fc502004812a19489d2148807e042801200b809a00f874677289ba028826a007835635a88be4dd9372271a3de4d9407f02680a202c807e33e824501fc522140812a1978e5a3988df20048136885807d04dc0a2148801e3968012152815630a81ca073a216140812a194809a028803e00b835626b8266165826a12b827504ac5221408df200b801204a8e628f6837104ac09a00f802e0d5816e042c02e026803e1728745026d0e604a801e5a4852214080a200f802e0d5809a0f481360999a6a39785768a5810a6fd409b00b809a028822208f812a00785221408df202c8012595965a6dd97e66789a4e6d682f69669b46024a3f22b6a08a8f781a104dc02e026812a0d583d211c9ab216385767539c82098a29504ac09a00796f2148850237c803e004839200b90720228a1a6209e161e98a6a2a096ae5d1a1f211c8cbd026c01e00b8356004a1ce02685de0b59659026c09a1408522004a1ce0dc8e5a398a36e00796920288356042826a0418d422b192d9026c52214080128738e6239683728db939e0d5802e04d801e5a480a202c9d1608f8cf2264810a20387d20bf407f00b835601f817a2a9401f148850237c802e0d580122b7812a007a1ce2238e5a026837204f807e792817b05e9751026c12a00788aa1488e5a004a1ce028817e0608ade1408df200b835641c82be0aa89c2792401f028812a05f81821488ade1408df202c839200b835626a8d26088820235a82ce007809a09a83168fb8ea24dd8a42291884a076810606c93664e082824c692da2478891080c7ea6b2409b00b812a0288012148850237c89aa4f2822208f8d260608ade02c83920d582ce960826a4dd801e0ae89960c5884a2908a4604181b24d98282026401f14080a204a80121488df200b89aa4f282229608d2605f8ade02c839209b90720c381b20cb8d5208b89a67e08a822a7801e0bb41b3028826a4dd850200b810608086624e0a1422ba412b04a852200b803e31a874504ac5222b7802e004812905ccf52262413702c802e0d597e65ef858e62540b302c80db08d80a102cc13602c802e00481b20209daa8579dca66f862e0c4821a26d8172036421b)) (q (ReplayFast.packedGroup 6 0x3898d2602a9ef62b58aca52d40ab7f28a3a016815a078819a18c812602a80d60158a1e2fda13a34d85564c8413b25188f5016ca1e016805f0e482f1016c2c2003819a049805e016931d017c0f223d405b0039f66881863201780f228e805a02a851e04e903e3ec8256179405b003915e3b5805a31d8c9e3248caa1fb811e1758259016c00e457a20628e875e192805a349986a76590f223c855d0b0c19a03c8ed647082f20ae932293586aa09ac05609a419b06682c27068159047c11e4c6415b05694ed0b0d30a003947d066de0e51f800e4c2819a0cc871e7f88399066cab60038e0e04984562c58b82118a26e296907e40687a2247800e2b9932699b8c762368d7e295819a0b09eee28e44631c79d460039319115c00e4c24127527812635e445398a8285113c7c6211875e0ae8269112ccea33b843b09a81561f4816d10ac9160e744273418291108cec21ad8fed103cd9e32c44030ab837e234808d065c2220cb83120f1814a1e68202065432f015832e99c82dd0ffc3460d298b10fed90a1239bcd0fcc2d255043eb1209b690f9d8a61239a21004c01219b428b00482890f8c012142406700480650f6c0121a743d70048cb9077c0120774383004838105ac01205a43cf004a2410a4c0120a443cb004856901bc01201b43b700486ed0ebc01214943ab0048c110e9c0122d443a30048c99059c012059418b00481890e5c0121a5408f004808d0e3c012115437f0048c390dec0122bb43770048be90dcc0122d6436b0049f050d5c01223a433b00488750cdc0124a5432f00489190cac012191432300487110c6c012190431700484910c4c0120e8430f0049ef9075c01207540df00480dd0c2c0121b2430700498310c0c0127dc42ff0049c610bec01237a42f70049bd50bcc0121ff42ef00497b10b5c01285242bf0048d610aec01292842b300487b90abc01231b42ab004957d0a8c01271b429b004953d0a3c0125b44283004962109ec0126594277004995d09ac01272842670049bfd098c012726425f0049c95096c01239a42530049a01093c01272b424b004996d08bc012734421b0049b21085c01264c420b00496fd081c0126a341db0049ca5073c01260e41cb0049b25071c0126eb41b30049961068c0121a4418f0049bf9060c012700417f0049c0505ec0125ff4173004997505bc01272d415f0049bbd055c012611413f0049a1104dc0120e8a39e191401f004801e0e5412b73c848e6604127527800e4c4411f00394c903ec2ea18a407b0048c0630784760048cc9002c01231a80fa2118e0e00283a23418ce233f8c3a0238456047807a0008b623058c5642f90360288123004993207c8236088816631b87da793411f0048c6a03e800a0e88ce20238d0630e80062d4993290c819e2b78df216c9d56820886e059889e047863e32d820631b411f004818208880f61d483ca080407b00486da31a80fa00283a2338808e001993290c811e1aaa46a4cb92f62fa8c8201e931a849915a6f286d5047d30a003a33a0e1400b004a4323b0800a8d7a63e1df40fb00480fa3b097b209e40fb00480fa02881f22118c6a2d68d0630e82360888ce233f8006059915a31b808e11587da234893a52590323bf862e0bc8bc67868a060a6803f004803e0e040fb0048c6a0e840f3004a431032c0ba0e140bf4fc800e4bd40bb14191c102acbd24c0409f00486965fca4660ab8b3a149406b7478781018dc4211d99a9017d2d60038a3a4fc86e251f405b004825d000c00202840570048009000c012000805a02e983e0159c9e017812672a87d2001a2ee2038062088996a2189491018c012016805e001a2ca731841e2cd805602e81268bb880e72e983e7279caa1f481f268280fa234806a500996a12ca0fe702405f004806200480ba60f80567279caa1f4805a02f9a0a032811e33f8ce22039cc643088d2525405700480ba60f805a00081f2015812272e8006605822208f9b1e6829caa01784362db80aa1f680f23c1907a3008bb25bc841d015c012049805602741270048061015c0120168056682981613c9931015c01202e983e72a87da65a805601681f202a98166c7993210d8b6e13d80f2731a5a23c140bb004805a00081f202e800608d822a47ba2ee090841e5d2844a65a9a0a7319cba72a8b22234a37e64c90923f68f5201a9c9e1e480770458d69016c0120009bb6016983e01d9c9e7e89cba001823608a82426059a0a72a9b1e64c842e310811e3389cc624088d212f939101dc0126ed805a60f812272e823608a824265a9a0a72a88621f3a57201d83426c785ea6a1405b004805a10c809f0279cb9016c01201681260489cba1f69caa018cd06119405b0048062017805a7279b1e6a18baa926412700480ae07c80f23c1907a0489cba2388b7e0929c9e6c78b6677285be7324123004809f33f8465000c012049812260f809e6c7896a72a846607c8ce233f9cc672e8bb61f684362db8d6a30082f20004127004809e6c78122) (ReplayFast.packedGroup 6 0x3b0809a033804200180322a88a8a2a58a7a1d682363b6830e0028aea34982ca03d83324e093763618a3236d90f2765986a4dc85b226789a61a2406f0338896024804200180320268a8a2a58a7a0bd80d2065812283f83b22fe8d0a2f98e162baa3ea01b80f61db831e4e0937e0ee9371048ce160c440d30518185033c042001803202681ea25a8d060bd8a8a2a58a7a385801e2fc82c9010c00600c809a22a8c5e31a8cf66058a8a2a58aa229e845a385839500cc09a00180ce0ef83c60348216225803233880ea03b91c100cc3be0f182160f0803200180f22a88a9e0108cfe0288236041c03e078404302382163ad8eae0c48eaa0159a8a37180420ab40d303383c60ef80f222a8cf62dd8395033c09a2a880ce2e68c5e1de8105033c0060268aa22a28a9629e80ce07a8d063398eb62fe82162ea87e5033c00603c889603480ce3388caa60580a203a822203b832e0ab93f20f281aa4dd40cf034889600180f239f884660580a20df808e08884020788aea03382de015800204d8c1633f838e2fb8122321909640a40cf02680a22ba81e208880da60580d202480062a88a7a0cc8dae1e98d6a0b380ce8e3841a2f7838e2f18bf604940cf60580ce00f40d302480060268aa22a28a9629e83b276882ca2fe840e64682361e98e1e3228f41027c32e0ca409b026896a028409b60580d202681a60a681b2333809e2be8e16569965a1208209027c88602790c677941b30ca8b820c2874d069c0a20018cfe33d83720bf8c4242281e22ba83b62fd812606982b60308e1e1808c89069c1e22ba8bf604983b6028811635aa05a18a417742480c30bf838203084862de40c30e082fe0d3848e0d7975d02ac6c21d3409f0ca88a27798cbe0d58482568409b60580d207e8c6a33d809e0e580560268e15027c0d207e8cf60288cce0018cf22e698160f1a2865fca466102801a1dc867e02a80c202789a226783ad027c9ee31a8b9a60587963df8bc602740c307e8b9a1dc8a7617c8cf6028800633c8c6a60580c21e58f7e791811602740c31db81262a18a9260581e22ba80c20c98bf60fa81dd034c8a6024889622288aa03480a276b98162a18a920018222767800a0df817633f8cda0c484022408b0a0f241770df823605981e200f838e1f681260ad817627d8a460d641770f0a4860b8a0ad035ca1682b40d302880d205d8a0222288a627aa58e035417725e856e3ca40d722988aa76b8a7e25e898627e89fe28080920e980061e282360f1845e2d588222c98c8a35a83de1e540d322288a62a98afe0678bce77281e20f4828210883520bb86f1031c0560cd404f0f882a1009c04e00981e1013d2c64dd8aba0e18d6a03780d2186935e078821e07f896e2f98aea01380d6031972a3b4874d035c96e0458a462c289164db87aa3a7880a0a780921e3817605c404f35a83860458a46186935e86792c64dd8aba45b9e820a9874e85f97fa3b480d65ca804e2459d9a4db40d307892c64dd8d6a2ba80d27a0874e3b481bd034c1262ba8bf6037937624a92c60e193723cf82264db80d27ff83420d1895e06c81da97d825d034cf3e4dc8aea0379376049892a4b183863b080563b48ece25783461d393823e082ba1619dde03481a673e40c74dd8d6a7a093724b18aba45b8386037861a4d781e20878aea36280c63b380564e081fe0d18be68618d260968cc619240c7186935e288911a421909a7d28be607f40274b193760e18d6a037a2b203181d64b180c63b08aba3b58aea4e08d868a3937225e8a422b6a1f20098bda2f98bf6049811625b85b60e78a06001852d009d16e245892a4db812647d81165c08cd27f78025087cd6a0e193760378cfe07fc96e291811618690ea16da13616e853210a936d075d3760e18d6a0378ec21d38aea28c81e206f8a4604581d64db891631441d733f9fd106fcaea4dd8d6a037812609c9086426a0724d7861a8ac8d3694a419b3d1947d056d32e00394f1037d4b623d88c9031cbce1ad815a037800e0e280c64e0819a0498aea0158412421909a3619f7e078419b01588460e48a46045896e05b89164db9df247d87aa30287c28f7880a0bea169031c0560d58bce031819a291805e25b937205b81fe24582da3679fb24db419b211812628b8412421909a066833e427935e3499f8e2ba419b1139371037c05605680de8848bce881805a2c59f6a517947e09b851e075415b2f383921d386be015815a0378aea34d897e0f5937635c821e016415b2f3874e1af80562b38392003838a05693822ba8a3234d83d691fa0b2066a462104936e04987de2e291f5066cd3642090863e8909a8719f8e276415b1af8056056812625b816e2c19f8a2ba415b24a8a2e314410f2038125035ca3e04389e102acec20bb8e15016c1e27f2805a049815a28e80aa0038ab62878b822fd972a24d891e24a8a260479e5223d40ab2879fca18a819a18c805a06f805605693222b48dce0498a367f28a3a0788bf67d290f23e88eee5368d8a))) (q (q (ReplayFast.packedGroup 6 0x33f82fe3389a6e34181e2030822a025811d019c03e00580060d9806602b8f5208c822208a84f20ca831a0048b0a027a4ea4c8825a0ff86b617084a502bc00600f836601980430109eee18a40675508e860ba8735010e5820fc403f0058042004803e0c4821608f80ee088832e1b68df20bda5822ce81a100fc01608582220ab823e0df804205981e20018ce233f9a6e02384020e3803e4fa84361f684b213081266b6880e180800a5bc8415005c1e2005816208f805b8e680b2026802b0388125005d8160018016885a33e13f9e6e004803a3418065005d8160ef81e2001801608c822a004802a16f8aea01691a219e8f5218a8286049a3ea2fd80ce026848e74687d261f405b08a823200e8cfe096832e007402b005822a004823217a981633c8cf68a1880e049805a0788aea2fd802a01840170058cfa06d40170ef85be02d82428df80828e08b2600580d203e80ae99140b70048246341825a23f82dd00ae6428d7401760583be001801600a82e611782020db83020b78012000817a040817e05182921f3812500ec80e00e812502bca1627d981633540970c6818a23483aa025842e12398f1025d9ee234848e644407b08a82363339a6e33e800603c981e5fc83da0a8807a014c8d2047401b2c29321004c01a0148cda3398011014c05200680ae0288052006823e088809633f8002015826a055816e04f9b0608b40af004823e0284053014809602d8d0602b40b70148096006801233f80af0158329025c01a02540530068052025ccfa33c8011014c01a01480123398d06000814204c805604680c609a81de05c815e08b80b61734053000814204c801a2e480a20fb81f201480963408cfe015826a05c843a05782062dc80ae3fc8f0637e414709d847e0994143231814205e814505fc17e11f827905ecd06015801d051c01a00480065b94143001801a5b98cfa004413304c801a33f8d0600441330158155006c01a0029816015813202480ca039831104cc056605800a001801a085832a33f8132044813703081e104cc1e225e981600680560ca8cfe0aa821600280060e08c8a424812307d86121838ac21e4411342481f677840d7092848a086401b04c800633e8cf60028cf23d680d6006a06604440d733e8cf233d81220018056077820a05b81561f681260ad8a3e035881504cc13233e8cf216a413311187b21eb87f20018cf61078123078811b01581de0558432057411301583cd006e31600697f1031c7c6031800a76d410b03d9369032c0ca08d8d0633f8012002810903ec2d203440cb03e80ca0e182d247c40e32fd8ae9032c1e232d80fa032808a25c811204980e22ba8bf633f81cd032c0fa0e180ca0b4818600a814203440fb0e680fa042c1e233d82360888d060018ce233f969a5bc9692004981602483820649fe61058602052879a0dd82ae10083624db40fb0e6896a002823633f801103cc2d203e4013203801204940d385d8871033c09a058981609884761239c26741a24a8a18245026c0a2605809a08f82368ea880e049801203480f21f49d0611e80ce70940f360580a2026823608f880e04980128ea9d1a11e80ce70b40d3028809a08da3aa0e880cf001a3a1026d816028827a662809a5dca37e8928706090a33e2e999a20c899a62178e1a669998a09e80ce16e98bd033c26e0d1898e4d089ba52c409b09e809a7b4a23e62f99a6162a6424c0409b166809a6689816662994a16e85be62f820e669409b026992e0018c8d026c27a605843e309a24a5dc80ce664880e02640cf09e843e33e8c25026cca2049406f01ba4ba033406f026a20603c802601b806a51f813225f40cf53b806b01a806e003838a35a916e00980f225a874e3b480ce25981e21868dbe35c8bce1b0870a0f481c9033c00e0e2802603c874e35a80ce36b812625a8aba0038d9e2b993621ac80d204297e213ea4ae4db891e89b82520a3824e41f88d619340d325a800a03484424d5861a8eb40d309981821f487ce05e817e8e08cea01040cf176a4ca276a3261aca03e110833901bdfca35a92c625f861a3b080562f386620d4406b28c8ae601b8d6a01a80f20178026037933e25f838a4c1915e4c78d8a0b180ce049896e29181160a28d268078be67e78a4693ea1661d6826e96940cf017931e25d915e3b5875e033903e39b8d2636a825a6e08bd64c640cf017931e25d915e4159ea21e7931a08e8a720ac406b01a809b1d3932901ac06e35a8ab63b480f64d7802625a806a0269086049909a81c81e101bc06e016406b28c8ed2899890e03d8ab635a916e4b1935e026812689b936e32aa3a6456a32606e806a1b9a42e4d8873211086aa063406b243882e86a81262118296233800a1b08ba22f39d1e01a86fe1128305026c0f64d78d8a4b1916e2118a46045896636f88ce002880e202a0561fd406f18880ba1148629010c236085403b004829230987ce1f6811a618403330b845e054801a00e9fe5002d81602680ce0518092061806e) (ReplayFast.packedGroup 5 0x1309355010d6925a681927f9814a10082ae02384c24fa403303680163418cfe33d80326058376002803f02480e500cc14e043402f5da848e618401f026801e5db88e2661401f32887ce5da4017007802e0038026001800e0058032007802e078803e010804e017a2aa01780068ca83460e291c25368aea0a289d628a8d2685b4043001800e005803e078804a014804209f8f4a3eea32a2758ae9014c016013803d012c01600f804a013c38a517404b0058006003874200c803e1ad8bce1aa801e00b81e20108d6a8ca834a0d1819a0e281aa0fd8df20af94ca6fa81c26419a560228406167814a0de40431bea2f64ff403f00f8aea8d7897d007c0160038006007803202a803f4c8806a2ba40374df86c24b140330788012015974a057a32a07483f693a838a4d7401f00581e200380061d0801e00480560c5822a5d2813e0d8815e8ca83f64d7401f005800600380aa078932e4ca92c64bd93062928049006c31e1b081e5005c006005866280f8aea00682de383806d006c0120158236007a24a0e5401700681e20038aea00580120158236045897e04980262fd800a0778cf294e401700680161ad861a2f3402f31a800a25a84b60da401b0038d69005c1e2001801a33c8cfa00b80326058c8e892880e00480160494033003801a33c802e00d800633e8cce0f1803205481e20918d6a0458aea8d7812603d8bf64b093764e0936e7488b0297140378d7839500bc01a33c800e001831e07880da8ea96828d7816a8b09ced006c01a00d80da004822208f800e0018aea8d780f603a802e0c492c24e08d0a3208c4283fa3ea80592d100dc23e058805a078401b0038036090801a605a33e8df80822da85862928aea7408109006c32a006831900dc0368d7832900dc00e001981694e807260580120c7a35e007812a310a2fa13f867619c819e2a99dd20968ae298b80362d040172baa35e2fd8061003c04e0368012088804200f8cce69b8cfa33d8cf20058006014800e02f811e02e806603f832e192815a3209c3611a9b51019c91e24581264c5800a203405385d80120788afe47086da7bb9aca27d8a0228582e69218816208813a0e7404f010803e3339a6e33d8016001804e0e583da2c291c20cb93f2532864a3208159010c03e33e801600181525a0807a091403f00581e2001803e0198ce233f8d0669b809e010831a02580c2000822a03580520624043001803e08880428e7409f13c8c8a7bb82ea55040970058066)) (q (ReplayFast.packedGroup 4 0x5d401b0058d0633f8ce233d800608880ca009800a00f82220058ce20018cf633f8d0603680ca0099816002803604982b602483a60069de228f88162858a0682b8105006c01633d80063388cfe3418222032802660580da0068b220418602106403702487c61e48b2683f81660df87da1ca40270368162203812601180368e880260264047036880e0498162011a3a2026980a11e8041011c80e0498c7a010848607b404361b9cfd00dc0361f687ce5f38486618403700c84866cf9b625f59b06675403361f87d274140271f687ce618847a601401b005822203681623418cfe3388cf6003800600c80422038126006804a026802606b84c25e184aa1f69c35009c80e04997961f687ce5e4401b00c804200582220368d0633f8ce20038006310a0fe2408b3600696f2107804e07880068e880da0058d0633f804220381260888ce200997965e784ba25087d267a401b001a39e0529d9e00580ca003803233d8d06036822201084222f3804631083c604b86fe7e082d62b7853a322801a3d08211009c0160328cf60108006310800e0d880360098ade7e0404f203812606b93e64fa89125e5404300582223418ce233d8006605800a0248041012c2ae0238362) (ReplayFast.packedGroup 3 0x203402300988c60018c42006801633d800a94e8d0633f8ce200d809a1239d3674180326f4886208a89020089a2500dc0e2078402f1f18945009c01a0058cf60028d0633f800e0bf802600ac1e235a811600a40270bf831a004880e04987da1f3802d002c01a0058cfe33d9816085800a08a84f204d400b0058cf6605801a00d807e0aa82160028cfe00181e2009803e0308c8a048811100fc01a0058cf66058ce234180060858c42240831a002800e35a811625180dd00dc0163388d060018cf600698160858c42240818a0c6800e00080d6234936e55594c9009d8160858086))))) (q (q (ReplayFast.packedGroup 2 0x4822a2408026231801a33d800a94e800e04581268ca802200b88bd008c25209384be071401f00988c6001800a00680163418cfe3388cf600381f200883fa007822a0f9803612380326664037749803312fa329007c80e049801e1238042746402300280163418cfe00380220498076) (ReplayFast.packedGroup 1 0x802a3094003001801a0058cf633f8d06002803a109a53a003800205f814621787ce049811602940070038d6a0058ce23418006310801e)) (ReplayFast.packedGroup 0 0x28800e0058cf633f8d06006800a001803a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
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
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1609:=zu 30 1 [28,26,22] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2450:=zu 47 0 [45,39,15] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  intro h16 h22 h32 h78 h84 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30764 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z959,(zp true [22,35,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1879,(zp false [3,20,30] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2651 u56 56),(zp false [20,29,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z174,(zb 59 4 (by decide)),Z174,Z174⟩,⟨Z1191,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1191,Z1191⟩,⟨Z2046,(zp false [5,18,29] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [33,39,63] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [61,62] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1391 92),(zp false [9,63] [40] 1 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u92 Z599 92),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1591,(zp false [30,39] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨(R u16 Z2450 16),(zp false [17,24,53] [] 0 0 (by decide)),(R u16 Z2450 16),(R u16 Z2450 16)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1044 22),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1939,(zp false [3,29,54] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,51,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,31] [16] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1286,(zp false [3,51] [40] 1 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2074 u56 56),(zp false [5,24,29] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2962,(zp false [51,54,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1487,(zp false [17,51] [46] 0 1 (by decide)),Z1487,Z1487⟩,⟨bk107.2.1.2.1.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1623 u96 96),(zp false [53,57] [46] 0 1 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.2.1.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1112 22),(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1973,(zp false [3,51,54] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2807,(zp false [24,53,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z286,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),Z286,Z286⟩,⟨Z1324,(zp false [5,30] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,30,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z478,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z478,Z478⟩,⟨Z1513,(zp false [20,29] [46] 0 1 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.1.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,(zp false [3,6,18] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 54 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1168,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1168,Z1168⟩,⟨Z1994,(zp false [5,9,53] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2839,(zp false [29,51,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z333,(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),Z333,Z333⟩,⟨(R u92 Z1349 92),(zp false [6,29] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,9,17] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u22 Z1539 22),(zp false [24,63] [40] 1 0 (by decide)),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1833,(zp false [3,17,20] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,33,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 37 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z982,Z982⟩,⟨Z1887,(zp false [3,20,53] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2681,(zp false [20,29,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z182,(zb 61 0 (by decide)),Z182,Z182⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2050,(zp false [5,18,54] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk49.2.2.2.1.1,(zp false [33,54,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z366,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨(R u92 Z1395 92),(zp false [17,20] [46] 0 1 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1611,(zp false [33,39] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 41 5 (by decide)),Z35,Z35⟩,⟨Z1083,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1083,Z1083⟩,⟨Z1947,(zp false [3,30,51] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R u22 Z2754 22),(zp false [20,54,63] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1301,(zp false [3,63] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨Z2079,(zp false [5,24,57] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2978,(zp false [54,57,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1493,(zp false [17,57] [46] 0 1 (by decide)),Z1493,Z1493⟩,⟨bk45.2.1.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z696,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z696,Z696⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [57,63] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 10 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1981,(zp false [3,54,63] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2815 120),(zp false [29,30,63] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1333 u28 28),(zp false [5,51] [40] 1 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2176,(zp false [5,39,51] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.1.1⟩,⟨⟨Z484,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z484,Z484⟩,⟨Z1517,(zp false [20,39] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.1.1,(zp false [9,30,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1780,(zp false [3,6,33] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 54 4 (by decide)),Z141,Z141⟩,⟨(R u88 Z1177 88),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2006,(zp false [5,17,20] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2871 120),(zp false [29,54,63] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z340,(R (R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u96 96) u124 124),Z340,Z340⟩,⟨Z1353,(zp false [6,53] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [29,39] [40] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk45.2.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1850,(zp false [3,17,39] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z986 u84 84),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk45.1.1.2.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 61 4 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1266,(zp false [3,17] [46] 0 1 (by decide)),Z1266,Z1266⟩,⟨Z2056,(zp false [5,20,30] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2942,(zp false [39,51,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u88 Z382 88),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(zp false [17,29] [46] 0 1 (by decide)),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1615,(zp false [33,63] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1093 u86 86),(R (R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1956,(zp false [3,33,53] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2771 120),(zp false [24,29,57] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z247,(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),Z247,Z247⟩,⟨Z1306,(zp false [5,17] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨(R u120 Z2087 120),(zp false [5,29,39] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1499,(zp false [18,20] [46] 0 1 (by decide)),Z1499,Z1499⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1754,(zp false [3,5,20] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 48 4 (by decide)),Z87,Z87⟩,⟨Z1160,(R (R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1160,Z1160⟩,⟨Z1986,(zp false [5,6,29] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u120 Z2819 120),(zp false [29,33,63] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z316,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),Z316,Z316⟩,⟨(R u92 Z1337 92),(zp false [5,63] [40] 1 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2196,(zp false [5,51,53] [] 0 0 (by decide)),Z2196,Z2196⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z500,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z500,Z500⟩,⟨Z1525,(zp false [20,54] [40] 1 0 (by decide)),Z1525,Z1525⟩,⟨bk109.2.1.2.1.1,(zp false [9,39,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u16 Z792 16),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,6,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 57 3 (by decide)),Z160,Z160⟩,⟨(R u88 Z1181 88),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2020,(zp false [5,17,33] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 (R u88 Z2875 88) 120),(zp false [30,33,63] [] 0 0 (by decide)),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z346,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),Z346,Z346⟩,⟨Z1374,(zp false [9,17] [46] 0 1 (by decide)),Z1374,Z1374⟩,⟨(R u43 Z2225 43),(zp false [6,17,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk45.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1583,(zp false [29,53] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [17,20,51] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(m.conC 0 (by decide))⟩,⟨⟨Z929,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z929,Z929⟩,⟨Z1859,(zp false [3,17,57] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2626,(zp false [18,53,63] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 39 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z999,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z999,Z999⟩,⟨bk109.1.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1278,(zp false [3,29] [46] 0 1 (by decide)),Z1278,Z1278⟩,⟨Z2064,(zp false [5,20,53] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2958,(zp false [39,57,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u88 Z389 88),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1466,(zp false [17,39] [40] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1619 u96 96),(zp false [39,63] [40] 1 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u22 Z1102 22),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1965,(zp false [3,39,54] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2785 u86 86),(zp false [24,39,57] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u22 Z266 22),(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1314,(zp false [5,20] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨(R Z2097 u112 112),(zp false [5,29,57] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨Z466,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z466,Z466⟩,⟨Z1506,(zp false [18,63] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1769,(zp false [3,5,51] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1164,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1164,Z1164⟩,⟨Z1990,(zp false [5,9,18] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u120 Z2823 120),(zp false [29,39,57] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z323,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z323,Z323⟩,⟨(R u92 Z1345 92),(zp false [6,18] [46] 0 1 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2204,(zp false [5,53,57] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28)⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1529,(zp false [24,29] [40] 1 0 (by decide)),Z1529,Z1529⟩,⟨bk45.2.2.1.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2575,(zp false [18,29,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 59 1 (by decide)),Z164,Z164⟩,⟨Z1186,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1186,Z1186⟩,⟨Z2038,(zp false [5,17,54] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 (R u88 Z2879 88) 120),(zp false [30,53,63] [] 0 0 (by decide)),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z353,(zp true [35,61] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R Z1385 u28 28),(zp false [9,39] [40] 1 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨Z565,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1587,(zp false [29,57] [46] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1866,(zp false [3,18,39] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2643,(zp false [20,24,57] [] 0 0 (by decide)),Z2643,Z2643⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 35 5 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z960,(zp true [22,37,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1884,(zp false [3,20,33] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2660 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z176,(zb 59 5 (by decide)),Z176,Z176⟩,⟨Z1192,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨Z2047,(zp false [5,18,30] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 (R u88 Z2886 88) 120),(zp false [33,51,53] [] 0 0 (by decide)),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z360,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨(R u92 Z1392 92),(zp false [9,63] [46] 0 1 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1592,(zp false [30,53] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨(R u16 Z2453 16),(zp false [17,24,57] [] 0 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1050 22),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1943,(zp false [3,29,63] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2731,(zp false [20,53,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1287,(zp false [3,51] [46] 0 1 (by decide)),Z1287,Z1287⟩,⟨(R Z2075 u56 56),(zp false [5,24,39] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2965,(zp false [51,57,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1488,(zp false [17,53] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1624,(zp false [53,63] [46] 0 1 (by decide)),Z1624,Z1624⟩,⟨bk113.1.2.1.1.1,(zp false [17,33,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1113 22),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1975,(zp false [3,51,63] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R Z2808 u56 56),(zp false [24,57,63] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1325,(zp false [5,30] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,33,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z480,(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z480,Z480⟩,⟨Z1514,(zp false [20,30] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [14,35,38] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1775,(zp false [3,6,20] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1172 u24 24),(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1995,(zp false [5,9,57] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R u120 Z2867 120),(zp false [29,53,54] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z334,(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96) u112 112),Z334,Z334⟩,⟨Z1350,(zp false [6,29] [46] 0 1 (by decide)),Z1350,Z1350⟩,⟨bk43.2.1.1.1.1,(zp false [6,17,18] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1552,(zp false [24,63] [46] 0 1 (by decide)),Z1552,Z1552⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1837,(zp false [3,17,24] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.2.1,(zp false [18,33,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z983 u84 84),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1888,(zp false [3,20,54] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,29,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z185,(zb 61 1 (by decide)),Z185,Z185⟩,⟨(R (R u88 (R (R Z1248 u84 84) u86 86) 88) u96 96),(zp false [3,5] [40] 1 0 (by decide)),(R (R u88 (R (R Z1248 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1248 u84 84) u86 86) 88) u96 96)⟩,⟨Z2051,(zp false [5,18,63] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.2.1.1,(zp false [33,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1412,(zp false [17,24] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1612,(zp false [33,51] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1089 u86 86),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1949,(zp false [3,30,54] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2755 u56 56),(zp false [20,57,63] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1302,(zp false [3,63] [46] 0 1 (by decide)),Z1302,Z1302⟩,⟨(R u120 Z2081 120),(zp false [5,24,63] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1494,(zp false [17,63] [40] 1 0 (by decide)),Z1494,Z1494⟩,⟨bk45.1.2.2.1.1,(zp false [9,18,30] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨Z724,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [57,63] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 15 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1982,(zp false [3,57,63] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R u120 Z2816 120),(zp false [29,33,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 Z1334 92),(zp false [5,53] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2177,(zp false [5,39,53] [] 0 0 (by decide)),Z2177,Z2177⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z488,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z488,Z488⟩,⟨Z1518,(zp false [20,51] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,33,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1781,(zp false [3,6,39] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 54 5 (by decide)),Z151,Z151⟩,⟨(R u88 Z1178 88),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2012,(zp false [5,17,24] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R u120 Z2872 120),(zp false [29,57,63] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z341,(R (R (R (zp true [31,59] [32] 0 0 (by decide)) u32 32) u96 96) u124 124),Z341,Z341⟩,⟨Z1358,(zp false [6,54] [46] 0 1 (by decide)),Z1358,Z1358⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,17,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk45.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(zp false [29,39] [40] 1 0 (by decide)),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨bk109.2.1.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩,⟨⟨(R u22 Z900 22),(zp true [22,25,41] [] 0 0 (by decide)),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1853,(zp false [3,17,51] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z988,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z988,Z988⟩,⟨bk45.1.1.2.2.2.2,(zp false [3,24,53] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 61 5 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1267,(zp false [3,18] [46] 0 1 (by decide)),Z1267,Z1267⟩,⟨Z2058,(zp false [5,20,33] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2946,(zp false [39,53,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z383,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z383,Z383⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(zp false [17,30] [40] 1 0 (by decide)),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1616,(zp false [39,51] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1094,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1094,Z1094⟩,⟨Z1959,(zp false [3,33,63] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2772 120),(zp false [24,29,63] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1307,(zp false [5,17] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨Z2088,(zp false [5,29,51] [] 0 0 (by decide)),Z2088,Z2088⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1500,(zp false [18,29] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(zp false [9,20,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z750,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z750,Z750⟩,⟨Z1755,(zp false [3,5,29] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 48 5 (by decide)),Z88,Z88⟩,⟨Z1161,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1161,Z1161⟩,⟨Z1987,(zp false [5,6,39] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u120 Z2820 120),(zp false [29,39,51] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z319,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),Z319,Z319⟩,⟨Z1338,(zp false [5,63] [46] 0 1 (by decide)),Z1338,Z1338⟩,⟨Z2201,(zp false [5,51,57] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z501,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z501,Z501⟩,⟨Z1526,(zp false [20,57] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨(R u109 Z2328 109),(zp false [9,51,53] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨bk43.1.1.2.2.2.1,(zp false [3,9,17] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,24,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 57 4 (by decide)),Z161,Z161⟩,⟨(R u88 Z1182 88),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2021,(zp false [5,17,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [30,39,51] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z347,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),Z347,Z347⟩,⟨(R Z1381 u28 28),(zp false [9,20] [40] 1 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1584,(zp false [29,54] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 0 1 (by decide))⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1861,(zp false [3,17,63] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨Z2628,(zp false [18,57,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 39 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1005,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1005,Z1005⟩,⟨bk109.1.1.2.1.2,(zp false [3,29,39] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,39,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1279,(zp false [3,33] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨Z2067,(zp false [5,20,54] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2959,(zp false [51,53,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u88 Z391 88),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1467,(zp false [17,39] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1620 u96 96),(zp false [51,53] [40] 1 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 44 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1103 22),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1966,(zp false [3,39,57] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2787,(zp false [24,39,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1315,(zp false [5,24] [40] 1 0 (by decide)),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,29,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z471,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z471,Z471⟩,⟨Z1507,(zp false [20,24] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.1.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1770,(zp false [3,5,53] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1165,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1165,Z1165⟩,⟨Z1991,(zp false [5,9,29] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2828,(zp false [29,39,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z328,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),Z328,Z328⟩,⟨(R u92 Z1346 92),(zp false [6,20] [40] 1 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2205,(zp false [5,53,63] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28)⟩,⟨⟨Z509,(zp true [11,35,37] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R u22 Z1536 22),(zp false [24,33] [40] 1 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 59 2 (by decide)),Z166,Z166⟩,⟨Z1187,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1187,Z1187⟩,⟨Z2041,(zp false [5,17,57] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u120 (R u88 Z2881 88) 120),(zp false [30,57,63] [] 0 0 (by decide)),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z354,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),Z354,Z354⟩,⟨(R u92 Z1387 92),(zp false [9,53] [40] 1 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1588,(zp false [29,63] [40] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,24,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 3 0 (by decide))⟩,⟨⟨Z941,(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z941,Z941⟩,⟨Z1873,(zp false [3,18,53] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2648,(zp false [20,24,63] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z962,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z962,Z962⟩,⟨Z1885,(zp false [3,20,39] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2666 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z178,(m.conC 0 (by decide)),Z178,Z178⟩,⟨Z1193,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z2048,(zp false [5,18,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2887 120),(zp false [33,53,57] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1393 92),(zp false [17,18] [46] 0 1 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨Z606,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z606,Z606⟩,⟨Z1609,(zp false [30,54] [46] 0 1 (by decide)),Z1609,Z1609⟩,⟨(R u16 Z2455 16),(zp false [17,24,63] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1068,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1068,Z1068⟩,⟨Z1944,(zp false [3,30,33] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2734,(zp false [20,53,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,31] [32] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1292,(zp false [3,53] [40] 1 0 (by decide)),Z1292,Z1292⟩,⟨Z2076,(zp false [5,24,51] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2968,(zp false [53,54,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1489,(zp false [17,53] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [54,57] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1114 22),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1976,(zp false [3,53,57] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R Z2809 u56 56),(zp false [29,30,51] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1326,(zp false [5,33] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨Z2155,(zp false [5,33,51] [] 0 0 (by decide)),Z2155,Z2155⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z481,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z481,Z481⟩,⟨Z1515,(zp false [20,30] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.1.2,(zp false [9,29,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u16 Z781 16),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1778,(zp false [3,6,29] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 54 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 Z1175 88),(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1997,(zp false [5,9,63] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R u120 Z2868 120),(zp false [29,53,57] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z335,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),Z335,Z335⟩,⟨Z1351,(zp false [6,30] [46] 0 1 (by decide)),Z1351,Z1351⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(zp false [29,30] [46] 0 1 (by decide)),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1838,(zp false [3,17,29] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z984 u84 84),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1889,(zp false [3,20,63] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,30,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(m.conC 7 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1254,(zp false [3,5] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨Z2053,(zp false [5,20,24] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk113.2.2.2.1.2.1,(zp false [39,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1442 92),(zp false [17,24] [46] 0 1 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,33,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z618,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z618,Z618⟩,⟨Z1613,(zp false [33,53] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z1090 u86 86),(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1953,(zp false [3,30,63] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u120 Z2762 120),(zp false [24,29,39] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1304,(zp false [5,6] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨Z2082,(zp false [5,29,30] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,35,37] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1497,(zp false [17,63] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1731,(zp false [3,5,9] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(zp false [17,39,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1148,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1148,Z1148⟩,⟨Z1984,(zp false [5,6,17] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨(R u120 Z2817 120),(zp false [29,33,51] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z300,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨(R u92 Z1335 92),(zp false [5,53] [46] 0 1 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2178,(zp false [5,39,54] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z489,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z489,Z489⟩,⟨Z1519,(zp false [20,53] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(zp false [9,33,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1782,(zp false [3,6,51] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z158,(m.conC 9 (by decide)),Z158,Z158⟩,⟨(R u88 Z1179 88),(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2017,(zp false [5,17,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [30,33,39] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z343,(R (R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u96 96) u124 124),Z343,Z343⟩,⟨Z1360,(zp false [6,63] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(zp false [29,51] [40] 1 0 (by decide)),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124)⟩,⟨⟨(R u22 Z901 22),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1856,(zp false [3,17,53] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,53,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 39 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z992,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z992,Z992⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 62 0 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1275,(zp false [3,20] [40] 1 0 (by decide)),Z1275,Z1275⟩,⟨Z2060,(zp false [5,20,39] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2947,(zp false [39,53,57] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u88 Z385 88),(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(zp false [17,30] [46] 0 1 (by decide)),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1617,(zp false [39,53] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u22 Z1100 22),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1962,(zp false [3,39,51] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2774 120),(zp false [24,33,53] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z262,(R (zp true [13,37] [16] 0 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1312,(zp false [5,18] [40] 1 0 (by decide)),Z1312,Z1312⟩,⟨(R u120 Z2091 120),(zp false [5,29,53] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨Z455,(zp true [7,61,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1501,(zp false [18,51] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,20,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z761,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z761,Z761⟩,⟨Z1756,(zp false [3,5,33] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1162,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1162,Z1162⟩,⟨Z1988,(zp false [5,6,53] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u120 Z2821 120),(zp false [29,39,53] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z320,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),Z320,Z320⟩,⟨Z1340,(zp false [6,17] [40] 1 0 (by decide)),Z1340,Z1340⟩,⟨Z2202,(zp false [5,51,63] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u22 Z1527 22),(zp false [20,63] [40] 1 0 (by decide)),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨Z2329,(zp false [9,51,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,9,24] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 2 (by decide)),Z162,Z162⟩,⟨(R u88 Z1183 88),(R (R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u96 96) u112 112) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2022,(zp false [5,17,51] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2877 120),(zp false [30,39,63] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z349,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z349,Z349⟩,⟨(R Z1382 u28 28),(zp false [9,29] [40] 1 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,18,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1585,(zp false [29,57] [40] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1862,(zp false [3,18,24] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2636,(zp false [20,24,29] [] 0 0 (by decide)),Z2636,Z2636⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 39 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z1014 u24 24) u28 28),(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,39,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1281,(zp false [3,39] [40] 1 0 (by decide)),Z1281,Z1281⟩,⟨(R Z2072 u56 56),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2960,(zp false [51,53,57] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z392,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z392,Z392⟩,⟨Z1471,(zp false [17,39] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk43.2.2.1.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1621 u96 96),(zp false [51,53] [46] 0 1 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u22 Z1104 22),(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1967,(zp false [3,39,63] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2803,(zp false [24,51,53] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨Z269,(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),Z269,Z269⟩,⟨Z1316,(zp false [5,29] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,30,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z475,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1509,(zp false [20,29] [40] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1771,(zp false [3,5,63] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,54,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 19 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 51 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1166,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1166,Z1166⟩,⟨Z1992,(zp false [5,9,33] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2831,(zp false [29,51,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z330,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),Z330,Z330⟩,⟨(R u92 Z1347 92),(zp false [6,20] [46] 0 1 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2206,(zp false [5,54,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z510 u78 78),(zp true [11,35,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u22 Z1537 22),(zp false [24,53] [40] 1 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,9,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z167,(m.conC 8 (by decide)),Z167,Z167⟩,⟨Z1188,(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1188,Z1188⟩,⟨Z2043,(zp false [5,17,63] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [33,39,51] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1388 92),(zp false [9,53] [46] 0 1 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z593,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨Z1589,(zp false [29,63] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,24,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 3 1 (by decide))⟩,⟨⟨Z944,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z944,Z944⟩,⟨Z1876,(zp false [3,18,54] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2649 u56 56),(zp false [20,29,30] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 37 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z980,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨Z1886,(zp false [3,20,51] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [20,29,54] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z180,(m.conC 1 (by decide)),Z180,Z180⟩,⟨Z1200,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1200,Z1200⟩,⟨Z2049,(zp false [5,18,53] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2893,(zp false [33,53,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1394 92),(zp false [17,20] [40] 1 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u92 Z607 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1610,(zp false [30,63] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨Z2456,(zp false [17,29,30] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1082,Z1082⟩,⟨Z1946,(zp false [3,30,39] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨(R u22 Z2743 22),(zp false [20,53,63] [] 0 0 (by decide)),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1293,(zp false [3,53] [46] 0 1 (by decide)),Z1293,Z1293⟩,⟨(R u120 Z2078 120),(zp false [5,24,53] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2971,(zp false [53,57,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1490,(zp false [17,57] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk45.1.2.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z688,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z688,Z688⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [54,63] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1115 22),(zp true [28,41,61] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1979,(zp false [3,53,63] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R Z2810 u56 56),(zp false [29,30,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1327,(zp false [5,39] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨Z2175,(zp false [5,33,63] [] 0 0 (by decide)),Z2175,Z2175⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z483,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z483,Z483⟩,⟨Z1516,(zp false [20,33] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,29,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1779,(zp false [3,6,30] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,20,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 3 (by decide)),Z139,Z139⟩,⟨(R u88 Z1176 88),(R (R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1999,(zp false [5,17,18] [] 0 0 (by decide)),Z1999,Z1999⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [29,53,63] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z336,(R (R (R (zp true [31,59] [16] 0 0 (by decide)) u32 32) u96 96) u124 124),Z336,Z336⟩,⟨Z1352,(zp false [6,39] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1567 u86 86) u96 96),(zp false [29,33] [40] 1 0 (by decide)),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨bk45.2.1.2.1.1,(zp false [17,18,63] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z883,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),Z883,Z883⟩,⟨Z1849,(zp false [3,17,33] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.1.1,(zp false [18,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z985 u84 84),(zp true [22,61,62] [] 0 0 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1890,(zp false [3,24,39] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk49.2.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 61 2 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1255,(zp false [3,17] [40] 1 0 (by decide)),Z1255,Z1255⟩,⟨Z2054,(zp false [5,20,29] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.2.2.2,(zp false [39,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z380,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z380,Z380⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [17,29] [40] 1 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2241 107),(zp false [6,39,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1614,(zp false [33,57] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨(R u49 Z2505 49),(zp false [17,29,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1091 u86 86),(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1955,(zp false [3,33,39] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2763 120),(zp false [24,29,54] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1305,(zp false [5,9] [40] 1 0 (by decide)),Z1305,Z1305⟩,⟨(R u120 Z2085 120),(zp false [5,29,33] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1498,(zp false [18,20] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,18,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1742,(zp false [3,5,17] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2522,(zp false [17,51,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1159,(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1159,Z1159⟩,⟨Z1985,(zp false [5,6,20] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R u120 Z2818 120),(zp false [29,33,53] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z309,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),Z309,Z309⟩,⟨(R u92 Z1336 92),(zp false [5,57] [40] 1 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2195,(zp false [5,39,63] [] 0 0 (by decide)),Z2195,Z2195⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z499,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z499,Z499⟩,⟨(R u22 Z1524 22),(zp false [20,53] [46] 0 1 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk109.1.2.1.1.2,(zp false [9,39,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u16 Z790 16),(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1784,(zp false [3,6,54] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 57 0 (by decide)),Z159,Z159⟩,⟨(R u88 Z1180 88),(R (R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2018,(zp false [5,17,30] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2874 120),(zp false [30,33,51] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z344,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),Z344,Z344⟩,⟨Z1371,(zp false [9,17] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,17,57] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk45.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1572,(zp false [29,53] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.1.2,(zp false [17,20,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 0 0 (by decide))⟩,⟨⟨Z907,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z907,Z907⟩,⟨Z1858,(zp false [3,17,54] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 39 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z993,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z993,Z993⟩,⟨bk109.1.1.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.1,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z194,(m.conC 6 (by decide)),Z194,Z194⟩,⟨Z1276,(zp false [3,29] [40] 1 0 (by decide)),Z1276,Z1276⟩,⟨Z2062,(zp false [5,20,51] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2949,(zp false [39,53,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z386,(zp true [7,25,61] [] 0 0 (by decide)),Z386,Z386⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(zp false [17,33] [40] 1 0 (by decide)),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1618,(zp false [39,53] [46] 0 1 (by decide)),Z1618,Z1618⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u22 Z1101 22),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1964,(zp false [3,39,53] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2777,(zp false [24,39,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u22 Z263 22),(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1313,(zp false [5,20] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨(R u120 Z2094 120),(zp false [5,29,54] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨Z459,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1503,(zp false [18,53] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,(zp false [3,5,39] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1163,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z1163,Z1163⟩,⟨Z1989,(zp false [5,9,17] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R u120 Z2822 120),(zp false [29,39,54] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z321,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),Z321,Z321⟩,⟨(R u92 Z1344 92),(zp false [6,17] [46] 0 1 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2203,(zp false [5,53,54] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u22 Z1528 22),(zp false [20,63] [46] 0 1 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2574,(zp false [18,29,39] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 59 0 (by decide)),Z163,Z163⟩,⟨(R u88 Z1184 88),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2035,(zp false [5,17,53] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R u120 Z2878 120),(zp false [30,51,63] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z352,(zp true [35,41] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R Z1383 u28 28),(zp false [9,33] [40] 1 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,18,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1586,(zp false [29,57] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 0 4 (by decide))⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1863,(zp false [3,18,29] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2637,(zp false [20,24,53] [] 0 0 (by decide)),Z2637,Z2637⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1042,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1042,Z1042⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 62 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1284,(zp false [3,39] [46] 0 1 (by decide)),Z1284,Z1284⟩,⟨(R Z2073 u56 56),(zp false [5,20,63] [] 0 0 (by decide)),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨Z2961,(zp false [51,53,63] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z395 88),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1477,(zp false [17,51] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1622 u96 96),(zp false [53,57] [40] 1 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u22 Z1105 22),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1969,(zp false [3,51,53] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2806,(zp false [24,53,57] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨Z277,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),Z277,Z277⟩,⟨Z1317,(zp false [5,29] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,30,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z477,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z477,Z477⟩,⟨Z1510,(zp false [20,29] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z776,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1772,(zp false [3,6,17] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1167,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1167,Z1167⟩,⟨Z1993,(zp false [5,9,51] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2833,(zp false [29,51,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z331,(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),Z331,Z331⟩,⟨(R u92 Z1348 92),(zp false [6,29] [40] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1538,(zp false [24,53] [46] 0 1 (by decide)),Z1538,Z1538⟩,⟨bk45.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.2.1.1.1,(zp false [3,9,63] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 59 3 (by decide)),Z172,Z172⟩,⟨Z1190,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),Z1190,Z1190⟩,⟨Z2044,(zp false [5,18,20] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 (R u88 Z2884 88) 120),(zp false [33,39,53] [] 0 0 (by decide)),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z357,(R (R (zp true [47,59] [32] 0 0 (by decide)) u112 112) u124 124),Z357,Z357⟩,⟨(R u92 Z1389 92),(zp false [9,57] [40] 1 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,24,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1590,(zp false [29,63] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,24,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 3 2 (by decide))⟩,⟨⟨Z958,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z958,Z958⟩,⟨Z1877,(zp false [3,20,29] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2650 u56 56),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 35 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
