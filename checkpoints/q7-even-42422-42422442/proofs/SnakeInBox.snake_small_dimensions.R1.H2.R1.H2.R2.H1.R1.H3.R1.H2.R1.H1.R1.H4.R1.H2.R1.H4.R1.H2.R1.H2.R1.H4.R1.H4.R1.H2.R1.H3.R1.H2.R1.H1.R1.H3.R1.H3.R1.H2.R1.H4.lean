import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s37572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 936830093601931284) (lf 57349)) (node (lf 123708011454617) (lf 6715299469142098378768) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559213) (lf 9371765731446508404766) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 1004407181514620964) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 92918464454791) (lf 774708755769425936) (lf 1098982773421408318) (lf 92918464454791)) (node (lf 92919941079177) (lf 1008885487811117072) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 864785690750468140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 6936714436824497684488) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854093) (lf 107212987285534) (lf 8560081975002093977638) (lf 26939175854093)) (node (lf 26941189349391) (lf 9150404799263056248856) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1008916274136809518) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 738667311950757900) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 100066497347638) (lf 8781496953679609561138) (lf 10268893331)) (node (lf 958501) (lf 136347495284764) (lf 958501) (lf 958501)) (node (lf 1728663) (lf 8265096213702441074752) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 7010564466812788293646) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1071946882005975076) (lf 1335443)) (node (lf 1351717) (lf 954842291477118992) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 9371900839435329765406) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 950362887279837232) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 6494019616045590200356) (lf 1006739467)) (node (lf 90068884532267570048622626) (lf 9372062961325334003728) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877828) (lf 900814488306401324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 792708308456046600) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 774711505823563816) (lf 6936768498711723900970) (lf 97316511015053)) (node (lf 61026049777679) (lf 9371846792941266337816) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 1008906378532044854) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 792710507479302156) (lf 991349) (lf 991349))) (node (node (lf 88520954912905) (lf 109962102112314) (lf 9002866895261339729980) (lf 88520954912905)) (node (lf 100617327796375) (lf 927847081589604380) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 9372062998708729348180) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 846764700808478740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 882798996190953514) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 7379454313390888255504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 864783491727212584) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 122608298065982) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997286160605194) (lf 927848735823216664) (lf 792723701618835492) (lf 9887652997286160605194)) (node (lf 59926403964965) (lf 711652307900809240) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 7822347323339725979692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718415) (lf 9002947931467330224136) (lf 17114718415) (lf 17114718415))) (node (node (lf 6493974569610265067656) (lf 94568939208748) (lf 7674692304856976687146) (lf 6493974569610265067656)) (node (lf 106114751766697) (lf 927828389891653660) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 9150593966940080570422) (lf 696403) (lf 696403)) (node (lf 2056427) (lf 1044912086612508684) (lf 2056427) (lf 2056427))) (node (node (lf 86871821664394) (lf 954870336271843392) (lf 86871821664394) (lf 86871821664394)) (node (lf 3691323417) (lf 1144050653250650140) (lf 3691323417) (lf 3691323417)) (node (lf 680011) (lf 1004392886386851854) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 6272640663966070390804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 855781796473192498) (lf 11208351879)) (node (lf 26940786663433) (lf 79168729890832) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 1116985074618155048) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7674512142180183867400) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 10939219996) (lf 9002857874867945439268) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 7379472332187444281368) (lf 103915728511147) (lf 103915728511147)) (node (lf 13960298636) (lf 1116992771199516718) (lf 13960298636) (lf 13960298636)) (node (lf 16846332147) (lf 765699906978791436) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 107214597963822) (lf 7010609521500759752752) (lf 46731190542357)) (node (lf 133052920774802) (lf 819749693805658140) (lf 133052920774802) (lf 133052920774802)) (node (lf 9002984002601856041108) (lf 1144027563506122810) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555359906676926) (lf 1071944681774759950) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014166282391) (lf 1144027568137027662) (lf 105014166282391) (lf 105014166282391)) (node (lf 67624193450027) (lf 8264916051025648255006) (lf 67624193450027) (lf 67624193450027)) (node (lf 794719) (lf 122607493185586) (lf 794719) (lf 794719)) (node (lf 3424565) (lf 7010555462912068419604) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 1071938082557493268) (lf 1106053)) (node (lf 1008911880453079192) (lf 8264825971336519286800) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356244527) (lf 1116979577060016158) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 1071972720797663268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 819744752043212816) (lf 1098986071956291652) (lf 84122371432581)) (node (lf 128104447402121) (lf 7600923328666862616592) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 1008900880973807660) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 738665112927502344) (lf 15638012073) (lf 15638012073))) (node (node (lf 44533509398543) (lf 107212987383838) (lf 8560090982201348735014) (lf 44533509398543)) (node (lf 61026184060967) (lf 954846689523875864) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 1117005965339246638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114800375) (lf 6494019602851450667020) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546515) (lf 900827140072210486) (lf 855781792983531570) (lf 10671546515)) (node (lf 7852236821) (lf 927841584031383580) (lf 7852236821) (lf 7852236821)) (node (lf 2023623) (lf 9371954901322555981888) (lf 2023623) (lf 2023623)) (node (lf 3195149) (lf 7010609502809062080526) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3318163) (lf 801732003874881574) (lf 872488965)) (node (lf 125905692598437) (lf 6198817656675055681552) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 774711497971826728) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1044957720908464176) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 734173610880778264) (lf 7231889378995314442276) (lf 10403029131)) (node (lf 94569476931722) (lf 83565970948120) (lf 94569476931722) (lf 94569476931722)) (node (lf 128106595147973) (lf 1116987273641410604) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860933164) (lf 9002812823478508863496) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697059465) (lf 92369915953192) (lf 8560081977201117233194) (lf 114908697059465)) (node (lf 1450033) (lf 9150539907251877609496) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 7822284278442500816950) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775554793) (lf 8560090967907697573900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720660063086346376) (lf 116561319460922) (lf 1044938474891575356) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 1144019866924613660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 950373879711924232) (lf 14564368585) (lf 14564368585)) (node (lf 3522845) (lf 87970863218708) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 1071950180540858410) (lf 11074183301)) (node (lf 127005875298439) (lf 9371702673355143708688) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592305) (lf 1008898681950552104) (lf 4362592305) (lf 4362592305)) (node (lf 1099005867796758692) (lf 6272523563778688778248) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9731940491) (lf 1116982327987077144) (lf 7010564478907416199204) (lf 9731940491)) (node (lf 33538393350181) (lf 9150296712871999160344) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695947) (lf 8265096202707324796972) (lf 1695947) (lf 1695947)) (node (lf 16040927441) (lf 720657313635139596) (lf 16040927441) (lf 16040927441))) (node (node (lf 7674638256168252850312) (lf 900827139401121836) (lf 855777394937020458) (lf 7674638256168252850312)) (node (lf 12953460909) (lf 1144001175226662940) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 927847081589604410) (lf 1728659) (lf 1728659)) (node (lf 2048244) (lf 6272559595874242691086) (lf 2048244) (lf 2048244))) (node (node (lf 10478164998020038606868) (lf 1116999922857476160) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532505) (lf 7084306415907579953182) (lf 532505) (lf 532505)) (node (lf 1827019) (lf 1071979316391034894) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 6494019607249497178132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 1071954578587369522) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1116971880478523408) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910847266882) (lf 8265006128515753967656) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282196222757368004680) (lf 765699906710355976) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 87420906365063) (lf 109964249595932) (lf 8781587017975575740452) (lf 87420906365063)) (node (lf 103915460059277) (lf 9371720692151699734552) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 113254932627502) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846315699) (lf 855771899526365196) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235077) (lf 109962102112302) (lf 846773494217146416) (lf 117108257235077)) (node (lf 417813) (lf 927836086473162780) (lf 417813) (lf 417813)) (node (lf 729111) (lf 1117015860944044090) (lf 729111) (lf 729111)) (node (lf 8523817025) (lf 6567779558648170446862) (lf 8523817025) (lf 8523817025))) (node (node (lf 8191210140627843104918) (lf 1144030864524427348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550600218) (lf 86865311285278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 14966587500) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 7010564470111323176980) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 792723705108496420) (lf 1597573)) (node (lf 303139) (lf 756683904920027152) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 7822284265248361283614) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 1004399485067329574) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 864780748316999696) (lf 134151156957292) (lf 110511187435657)) (node (lf 128104984289417) (lf 9371810759746200797200) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503777927) (lf 7084369473998944649260) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 927848736225869854) (lf 7231970444888118886438) (lf 44533509398537)) (node (lf 34637770743847) (lf 7379562404179991855128) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523123217) (lf 1144030862041055278) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 1044932977333436466) (lf 12282159239)) (node (lf 4228309043) (lf 1144014369366392860) (lf 4228309043) (lf 4228309043)) (node (lf 1777753) (lf 9371954905720602493000) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 8781496933888400261134) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1044926383753330726) (lf 1409392645)) (node (lf 1026915284316102818) (lf 7822131135164449013776) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200686117047) (lf 7379472340983537303592) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 1004407182454145074) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 89620398587928) (lf 8781415881189735350308) (lf 11476787339)) (node (lf 128654337392778) (lf 900803493189877784) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912455598217) (lf 7822284272944942678060) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 8560136001704948105224) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 1008898686447255592) (lf 7010564482205951082538) (lf 97316510998665)) (node (lf 26941189333009) (lf 9372062965723380514840) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027399313) (lf 8265042165009354391606) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437720) (lf 7674692288364302270476) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972865490711134344) (lf 136352529055802) (lf 9003056047545201262654) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 1144024264971190300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 950349690724188172) (lf 16711950553) (lf 16711950553)) (node (lf 3473695) (lf 6493992585651732906004) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3342701) (lf 855780696961564720) (lf 1105927)) (node (lf 8486322021408760414342) (lf 7084324422609508073488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691421857) (lf 7822239234749645635624) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927719) (lf 720654014831771656) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611021453) (lf 89620801110044) (lf 8781451909986754379812) (lf 11611021453)) (node (lf 59927477755949) (lf 7084306412609045069848) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 9371954890327439704108) (lf 13893197963) (lf 13893197963)) (node (lf 15973810384) (lf 6567707499954620760076) (lf 15973810384) (lf 15973810384))) (node (node (lf 10134659219) (lf 954870334929666092) (lf 8781587021274110623786) (lf 10134659219)) (node (lf 11879653521) (lf 92362869375004) (lf 11879653521) (lf 11879653521)) (node (lf 102762089264516544363790356) (lf 1144019866924613690) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1999036) (lf 747685508603494414) (lf 1999036) (lf 1999036))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 991257) (lf 9150341752166807830558) (lf 991257) (lf 991257)) (node (lf 2056403) (lf 1004399483859370004) (lf 2056403) (lf 2056403)) (node (lf 3326251) (lf 7231889370199221420052) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3211649) (lf 1044938478381236284) (lf 40134926016521)) (node (lf 2751766537) (lf 7822239221555506102288) (lf 2751766537) (lf 2751766537)) (node (lf 14295834821) (lf 7822320299542938452008) (lf 14295834821) (lf 14295834821)) (node (lf 13282196222757367775272) (lf 936836692550746120) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 711647915559436422) (lf 123156241842204) (lf 1071946878650515492) (lf 711647915559436422)) (node (lf 103915460010125) (lf 1008889885857529880) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 139646432919598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131093) (lf 1071944681640542220) (lf 8121131093) (lf 8121131093))) (node (node (lf 954846693886673028) (lf 116559171977262) (lf 8781505959779352690736) (lf 954846693886673028)) (node (lf 7852236851) (lf 1144008871808172060) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038938879508502) (lf 7822320312737077985344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 211114286383168) (lf 7010510423617259749390) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 88521357598865) (lf 1144037461594194016) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026781) (lf 1008893184392413214) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 1004396186398179364) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 882795697656070180) (lf 1597575)) (node (lf 1351843) (lf 79168729743376) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 7822320294045380313118) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 116009886122026) (lf 1892547) (lf 1892547))) (node (node (lf 7379454313395251101828) (lf 954852740864573456) (lf 6936723459416915230756) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 9150539902853831098384) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 7674611221371986198536) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750792) (lf 1116982328389730334) (lf 8781496947082539794470) (lf 10035389090457605750792)) (node (lf 61027123585067) (lf 9371810764144247308312) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448521) (lf 864791188308705334) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957968363702) (lf 6936768482219049484300) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573011789929414664) (lf 1144014371850010678) (lf 9003083062545895768114) (lf 10330573011789929414664)) (node (lf 7986405415) (lf 123151745237020) (lf 7986405415) (lf 7986405415)) (node (lf 5973385241) (lf 9150593980134220103758) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 747685509006147604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 792727003643379754) (lf 4630814725)) (node (lf 30239724216359) (lf 6346436645261274316816) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650863194294) (lf 9150359772062875484200) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852564549) (lf 1098994319501459506) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 89620398686232) (lf 7010555471708161441828) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 1143997876691763224) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 7600959372857044434988) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 7674728314962298044424) (lf 17114718443) (lf 17114718443))) (node (node (lf 114910844559501) (lf 1144021519011135528) (lf 8781451913285289263146) (lf 114910844559501)) (node (lf 11215908654132681343016) (lf 819741997224149020) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206729) (lf 9150512902146787754038) (lf 15101206729) (lf 15101206729)) (node (lf 2056315) (lf 8560145011103226118156) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 3959660571) (lf 3959660571)) (node (lf 991287) (lf 1117009263874179100) (lf 991287) (lf 991287)) (node (lf 16711884953) (lf 1004407179904008204) (lf 16711884953) (lf 16711884953)) (node (lf 3195173) (lf 7674584206371291693076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 96767761547312) (lf 9597689991)) (node (lf 2751782949) (lf 8264916043329066860560) (lf 2751782949) (lf 2751782949)) (node (lf 106115624304800) (lf 864783491727310888) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 6051198663690790535176) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 107213926793244) (lf 7674692301558441803812) (lf 25840603766799)) (node (lf 59926403915789) (lf 774702701878804504) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027366541) (lf 900819985864507438) (lf 14027366541) (lf 14027366541)) (node (lf 130857454665904) (lf 8781316788803793485836) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12013756563) (lf 1116999921515298860) (lf 8560090987698906873904) (lf 12013756563)) (node (lf 3959873587) (lf 1008898681950502940) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 1117002666804314170) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204578824383) (lf 855771899660582926) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613777367054) (lf 954876383787122766) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638710399027) (lf 774706001218994206) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126021966727823514) (lf 122606687879206) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3178801) (lf 8781415872393642328084) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605869319544422404) (lf 878285499884830736) (lf 936853186835775550) (lf 79791760605869319544422404)) (node (lf 7046832169) (lf 864770297587777552) (lf 7046832169) (lf 7046832169)) (node (lf 117111478853765) (lf 9371954888128416448552) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257833) (lf 6125057697579801018376) (lf 15638257833) (lf 15638257833))) (node (node (lf 927828394321764486) (lf 139648916504604) (lf 6936741474914936373286) (lf 927828394321764486)) (node (lf 846771849111306380) (lf 7084369463003828371480) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405666967751) (lf 1008911876090232878) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114389) (lf 6936714439023520940044) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 136350381572142) (lf 1098975073887158320) (lf 2080579607)) (node (lf 499749) (lf 109955994992668) (lf 499749) (lf 499749)) (node (lf 2023641) (lf 7822347334334842257472) (lf 2023641) (lf 2023641)) (node (lf 3252619) (lf 6936768483318561112078) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362575917) (lf 7084369466302363254814) (lf 4362575917) (lf 4362575917)) (node (lf 123709958062288) (lf 1004400584444756004) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227973) (lf 855765300309114900) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 8781587009179482718228) (lf 90117)) (node (lf 123708011454609) (lf 684626312090026000) (lf 123708011454609) (lf 123708011454609)) (node (lf 12886450348) (lf 864777994169171998) (lf 12886450348) (lf 12886450348)) (node (lf 843877) (lf 1044957720103157796) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 878296495001272336) (lf 936856485370658884) (lf 92919001325703)) (node (lf 128104447402149) (lf 1116971880478621712) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 900814488306303020) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 7010501413119470108680) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 8781442903887011250214) (lf 44531361898509)) (node (lf 61026184060971) (lf 9371765728147973521432) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 1144024264971190318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 8781388846397831544844) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 107214597996598) (lf 9002857882564526833714) (lf 10671562903)) (node (lf 958485) (lf 139646432821276) (lf 958485) (lf 958485)) (node (lf 1827015) (lf 9150539929242110165056) (lf 1827015) (lf 1827015)) (node (lf 3293449) (lf 8560090969007209201678) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1098968479770247204) (lf 1597587)) (node (lf 3020234789) (lf 1008885487810871312) (lf 3020234789) (lf 3020234789)) (node (lf 69823216705583) (lf 9150593953745941037086) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 1004406082808283184) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 1144021517400522768) (lf 6567806592340562624548) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 711652306021744664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 927836086473277484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1126030764498567338) (lf 6936777487219280986120) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114908697059469) (lf 878296496611885096) (lf 7010555475006696325162) (lf 114908697059469)) (node (lf 61027123585039) (lf 7822347312344609701912) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448521) (lf 1116992771199549494) (lf 14027448521) (lf 14027448521)) (node (lf 8121131113) (lf 9002803818478277361676) (lf 8121131113) (lf 8121131113))) (node (node (lf 119307817394325) (lf 109964249595962) (lf 882808888305942588) (lf 119307817394325)) (node (lf 105015642742935) (lf 954868679756480540) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 9372063005305799114848) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 855771900063236116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 936842191719497770) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7822176171160722800656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592317) (lf 900812289283047464) (lf 4362592317) (lf 4362592317)) (node (lf 16443547845) (lf 1071979319612260414) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 954852741401444376) (lf 8781442902787499622436) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 7084261376612771282968) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769480) (lf 8265069181109560524844) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485263) (lf 720654015100207116) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674566190327676371080) (lf 864785697394393132) (lf 8560136020396645777450) (lf 7674566190327676371080)) (node (lf 97318390276241) (lf 954849988058529820) (lf 97318390276241) (lf 97318390276241)) (node (lf 1745107) (lf 9371954895824997842998) (lf 1745107) (lf 1745107)) (node (lf 17114816755) (lf 1098955282677858316) (lf 17114816755) (lf 17114816755))) (node (node (lf 33537050976269) (lf 1008911880586788928) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120623145) (lf 6346436652957855711262) (lf 8120623145) (lf 8120623145)) (node (lf 614427) (lf 1004399483456716814) (lf 614427) (lf 614427)) (node (lf 3211559) (lf 6567788569145960087572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 936846589766008882) (lf 13355835527)) (node (lf 57727649128487) (lf 864770297587679248) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 1144006672785031208) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 8781316786604770230280) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723237347941498886) (lf 13086703644) (lf 855774096402137124) (lf 81605370723237347941498886)) (node (lf 97318390292621) (lf 7822194189957278826520) (lf 97318390292621) (lf 97318390292621)) (node (lf 13557596300) (lf 1144014369366392878) (lf 13557596300) (lf 13557596300)) (node (lf 16443662515) (lf 792721504743063564) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 10939220014) (lf 7231970450385677025328) (lf 5704458261)) (node (lf 1089971177395601554) (lf 94561892663324) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098995421161226388) (lf 1008922871206674490) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148553160883421374) (lf 6125057700878335901710) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014166282383) (lf 1008922875703066708) (lf 105014166282383) (lf 105014166282383)) (node (lf 94902964506261946789871642) (lf 9150359766565317345310) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 116011094507580) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 792714905525813268) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1098959680724369428) (lf 1138821)) (node (lf 1008911880453079184) (lf 9150269686876188377104) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356244511) (lf 1144001175226892318) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1071979317867429924) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 878301992559493136) (lf 1044949473497514064) (lf 92918464454789)) (node (lf 97318121808009) (lf 7822284257551779889168) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 1116987273641312300) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 8781388844198808289288) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 8781451911086266007590) (lf 26939175837705)) (node (lf 34637904994319) (lf 1008889885857628184) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 1144027563506122798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 6567806579146423091212) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 9002866889763781591090) (lf 12282159251)) (node (lf 7852040213) (lf 954863182198259740) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 9372062987713613070400) (lf 1630359) (lf 1630359)) (node (lf 3244301) (lf 7674692289463813898254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 846768000148668454) (lf 1409359877)) (node (lf 125905424130181) (lf 711647909048991760) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823216672799) (lf 6715389554328785485864) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 116010288775216) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 878288798956634136) (lf 7674611236765148987428) (lf 11476770955)) (node (lf 128654404575394) (lf 819738698689249304) (lf 128654404575394) (lf 128654404575394)) (node (lf 110514274869385) (lf 1144008871808286764) (lf 110514274869385) (lf 110514274869385)) (node (lf 200118431989804) (lf 7010609499510527197192) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 97317584773263) (lf 107213658472488) (lf 792727000153718826) (lf 97317584773263)) (node (lf 26941189365801) (lf 9371900836136794882072) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448465) (lf 8265006136212335362102) (lf 14027448465) (lf 14027448465)) (node (lf 136905641238745) (lf 801717706734059532) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7969714099905612644488) (lf 123156241842234) (lf 8781695117560772362300) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 954873077803057180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885013) (lf 1004417075240370184) (lf 16711885013) (lf 16711885013)) (node (lf 3359007) (lf 1071944682177413140) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 1098971778305130538) (lf 13221666949)) (node (lf 819747502366670982) (lf 774698303832293392) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 532541) (lf 1144006672784932904) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 6936606350433440595976) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 1116999920173121560) (lf 7674647265562168016932) (lf 11610988683)) (node (lf 26941055082509) (lf 6346436649659320827928) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925323) (lf 9150539918246993887276) (lf 1925323) (lf 1925323)) (node (lf 16040927409) (lf 6051198665889813790732) (lf 16040927409) (lf 16040927409))) (node (node (lf 7674638256168252833928) (lf 927836092177694764) (lf 8781505956480817807402) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 774711497837576220) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 954868679756480570) (lf 1744981) (lf 1744981)) (node (lf 16779215036) (lf 6567707501054132387854) (lf 16779215036) (lf 16779215036))) (node (node (lf 10478164998020038606860) (lf 1144019869408149568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 991297) (lf 7379454321087469649950) (lf 991297) (lf 991297)) (node (lf 2056415) (lf 116009215361044) (lf 2056415) (lf 2056415)) (node (lf 3162411) (lf 6567806583544469602324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1098976176351641650) (lf 1122313)) (node (lf 3288670245) (lf 1143993478645399568) (lf 3288670245) (lf 3288670245)) (node (lf 11953940559313576148996) (lf 9150449844055423057960) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004648) (lf 792721504474628104) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431687) (lf 113262784528412) (lf 9002947946860493013028) (lf 113809185431687)) (node (lf 103915728511141) (lf 819738698689396760) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028197556239) (lf 116553870164014) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 882793497290637324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83572884127876) (lf 109964249595950) (lf 8781496952580097933360) (lf 83572884127876)) (node (lf 958515) (lf 954857684640038940) (lf 958515) (lf 958515)) (node (lf 679959) (lf 1144037459110920250) (lf 679959) (lf 679959)) (node (lf 8523620417) (lf 6936714440123032567822) (lf 8523620417) (lf 8523620417))) (node (node (lf 8191210140627843104910) (lf 1144030866671910996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178115550791936065562) (lf 864777994169073694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1827023) (lf 134155385176180) (lf 1827023) (lf 1827023)) (node (lf 3440955) (lf 7674647256766074994708) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 801730904363253796) (lf 1138823)) (node (lf 319523) (lf 774698303697944592) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 8265006123018195828766) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 1004407181648838694) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 878307490117713936) (lf 6272640672762163413028) (lf 110512261243017)) (node (lf 792726454291169416) (lf 7822320286348798918672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486430125394151096454) (lf 7379517379178834346028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244958226898321416) (lf 954852741804097566) (lf 7674692302657953431590) (lf 10035244958226898321416)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 1117015860944044078) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783975) (lf 765688909715030028) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 1008913531129298998) (lf 9003056040948131495986) (lf 6715326495144419672198)) (node (lf 3691405351) (lf 105557411708956) (lf 3691405351) (lf 3691405351)) (node (lf 6510288981) (lf 9372062992111659581512) (lf 6510288981) (lf 6510288981)) (node (lf 3408145) (lf 8781505941087655018510) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 91270203408422) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 8264852992934283558928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117023) (lf 7600833269868454576168) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852630117) (lf 936846585403932722) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 107212584632344) (lf 9002776810074652622884) (lf 13624270987)) (node (lf 1417261) (lf 954846689523630104) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 8265006130714777223212) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 846751503984590856) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697043081) (lf 1008913530189774888) (lf 7231925411090868355114) (lf 114908697043081)) (node (lf 35737416622097) (lf 756691601501437980) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843409) (lf 9150485880549023481910) (lf 1843409) (lf 1843409)) (node (lf 1121531563521933528) (lf 8560136003903971360780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711117960) (lf 139648916504634) (lf 1098982770468552766) (lf 972865490711117960)) (node (lf 532535) (lf 1117005965339246620) (lf 532535) (lf 532535)) (node (lf 15101272217) (lf 1004392886252634124) (lf 15101272217) (lf 15101272217)) (node (lf 3490079) (lf 6567779561946705330196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 882802294725836848) (lf 1006706695)) (node (lf 1035927981061849222) (lf 7379472327789397770256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691323553) (lf 8264961092519480180776) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040927463) (lf 6936615357632695353352) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988677) (lf 107212987154460) (lf 9002812838871671652388) (lf 11610988677)) (node (lf 59926672416781) (lf 8264898033328603856920) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 9372062976718496792620) (lf 15772246155) (lf 15772246155)) (node (lf 15973810352) (lf 6936642381429482881036) (lf 15973810352) (lf 15973810352))) (node (node (lf 10403094675) (lf 1008900885470511148) (lf 9003056036550084984874) (lf 10403094675)) (node (lf 12953460881) (lf 864783491727163420) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632852) (lf 927851479636181050) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 765699907113009166) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 1008916280780783688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8120705049) (lf 9371702681051725103134) (lf 8120705049) (lf 8120705049)) (node (lf 2056395) (lf 950357387842568212) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 7674611227969055965204) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3244417) (lf 103364831313980) (lf 40134926082057)) (node (lf 7046766629) (lf 8264961079325340647440) (lf 7046766629) (lf 7046766629)) (node (lf 15369576645) (lf 9371846801737359360040) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757233557544) (lf 1044923083607834632) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7600770206283894702214) (lf 123158389325852) (lf 1098968476817391652) (lf 7600770206283894702214)) (node (lf 846773498580123812) (lf 1116976278525034520) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100949364644900102929432590) (lf 900825483422728238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114419) (lf 6272631652368769122316) (lf 16712114419) (lf 16712114419))) (node (node (lf 116558232961156) (lf 116561319460910) (lf 9002866888664269963312) (lf 116558232961156)) (node (lf 3422855189) (lf 100059182383132) (lf 3422855189) (lf 3422855189)) (node (lf 1777875) (lf 8265042170506912530496) (lf 1777875) (lf 1777875)) (node (lf 3162371) (lf 8781397854696597929998) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910169) (lf 1144037463741677664) (lf 106113677910169) (lf 106113677910169)) (node (lf 4094124077) (lf 1116979577059917854) (lf 4094124077) (lf 4094124077)) (node (lf 6510288977) (lf 950356289404665892) (lf 6510288977) (lf 6510288977)) (node (lf 3547567) (lf 7010609506107596963860) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 936838893184614436) (lf 1204363)) (node (lf 1368227) (lf 864770297587531792) (lf 1368227) (lf 1368227)) (node (lf 34638576148527) (lf 9371846796239801221150) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 122606955888682) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 954870333050617872) (lf 7674593222366639472676) (lf 7379454317793297612932)) (node (lf 1400875) (lf 9371900831738748370960) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9150404810258172526636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 6936768480020026228744) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 1116999920575774750) (lf 7674701309857208188966) (lf 10035389090457605734408)) (node (lf 61026049810447) (lf 7822320290746845429784) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206735) (lf 900819985864540214) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 1144021519950659638) (lf 8560145037491505184828) (lf 88520954929301)) (node (lf 34638307680295) (lf 136347495383068) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 9372062995410194464846) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 765699907515662356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 801734202898137130) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 756683905322778640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287656606) (lf 9371720700947792756776) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6778560549) (lf 1099000916571226162) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 107212584730648) (lf 7231916400593078714404) (lf 1155085)) (node (lf 59926672416811) (lf 6198817661073102192664) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 7822320301741961707564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943823) (lf 8560226073697495678984) (lf 16040943823) (lf 16040943823))) (node (node (lf 97317584773257) (lf 94568939110444) (lf 9002812842170206535722) (lf 97317584773257)) (node (lf 11215841098488869093392) (lf 86865311154204) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085524113) (lf 8265096208204882935862) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523833403) (lf 855760902262603788) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 927847087293972544) (lf 3959676955) (lf 3959676955)) (node (lf 4362526761) (lf 1144030862041055260) (lf 4362526761) (lf 4362526761)) (node (lf 761931) (lf 116007872856076) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 738671709997269012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 1071953479075741744) (lf 10134560903)) (node (lf 22542605918217) (lf 9150359758868735950864) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624206496) (lf 900812289283145768) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577847527) (lf 6124985639985762959368) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 10939121692) (lf 8560136017098110894116) (lf 43432789811215)) (node (lf 59927477723149) (lf 6715389545532692463640) (lf 59927477723149) (lf 59927477723149)) (node (lf 13960298692) (lf 927841584031383598) (lf 13960298692) (lf 13960298692)) (node (lf 15570960560) (lf 9002677717688710758412) (lf 15570960560) (lf 15570960560))) (node (node (lf 7748434236364146507923) (lf 1144008874291871788) (lf 801737497943359536) (lf 7748434236364146507923)) (node (lf 100067571941522) (lf 1116985074618007580) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098997070630109380) (lf 1144024264971190330) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310388927) (lf 882793497424855054) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86441664369572064459407374) (lf 1008919579315667022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399019) (lf 7084324430306089467934) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 116009886548010) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 9002776801278559600660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014209030) (lf 107212047613968) (lf 1044939577892864062) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 900799095143612432) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369674949) (lf 9372062974519473537064) (lf 15369674949) (lf 15369674949)) (node (lf 136904835915945) (lf 6272631650169745866760) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927828394254614662) (lf 139651063988252) (lf 8781415882289246978086) (lf 927828394254614662)) (node (lf 846773498580074636) (lf 7379517368183718068248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 1116998268757737518) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905641205973) (lf 7010501415318493364236) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691192343) (lf 136352529055790) (lf 7010609522600271380530) (lf 3691192343)) (node (lf 499733) (lf 113254932529180) (lf 499733) (lf 499733)) (node (lf 1777815) (lf 8265069192104676802624) (lf 1777815) (lf 1777815)) (node (lf 3318163) (lf 7010555459613533536270) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 5829855753602429288464) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575901) (lf 7822239229252087496734) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976446263456) (lf 950362886474530852) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260741) (lf 8781505944386189901844) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 8781695095570539806740) (lf 90119)) (node (lf 864779649745617040) (lf 7084234350616960499728) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1564735) (lf 954849988058759198) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 116009483468836) (lf 876645) (lf 876645))) (node (node (lf 110511187370119) (lf 89619861717008) (lf 1044942876427747396) (lf 110511187370119)) (node (lf 97318121824393) (lf 1143993478645497872) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302198343) (lf 927836086473179180) (lf 5302198343) (lf 5302198343)) (node (lf 16712016073) (lf 7674584199774221926408) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854089) (lf 878301993499017246) (lf 6936777503711955402790) (lf 26939175854089)) (node (lf 34637904994343) (lf 864774695634288664) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 954876376337989678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800631) (lf 9002749775282748817420) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893319) (lf 864791194952532022) (lf 7231979458684443410482) (lf 10268893319)) (node (lf 4093943829) (lf 100059450884124) (lf 4093943829) (lf 4093943829)) (node (lf 2023647) (lf 9371900858127027437632) (lf 2023647) (lf 2023647)) (node (lf 3326217) (lf 8781451897892126474254) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 765703206855852070) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1116971880478375952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 9371954882630858309662) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 950363986791481392) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 89620398440472) (lf 6936741473815424745508) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 756688302966538264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 954857684640153644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 200118431989860) (lf 7010564463514253410312) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 88520417992841) (lf 92369915854888) (lf 7231916403891613597738) (lf 88520417992841)) (node (lf 91277957943850287122137102) (lf 9150512885654113337368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858284177) (lf 1144014369366425654) (lf 114912858284177) (lf 114912858284177)) (node (lf 991337) (lf 6936777489418304241676) (lf 991337) (lf 991337))) (node (node (lf 119307280490633) (lf 113262784528442) (lf 8781532987974186729532) (lf 119307280490633)) (node (lf 135802505322663) (lf 1008911876090232860) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 1004392885984198664) (lf 8120901657) (lf 8120901657)) (node (lf 3473693) (lf 882793497827508244) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 1044928582776586282) (lf 11074117765)) (node (lf 100616656707719) (lf 8264898028930557345808) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592305) (lf 927833887449923624) (lf 4362592305) (lf 4362592305)) (node (lf 16443547813) (lf 720652915320127496) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997286160605188) (lf 954870333587488792) (lf 9002803831672416895012) (lf 9887652997286160605188)) (node (lf 59927477723179) (lf 7379409281792660979736) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 9150512896649229615148) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773452495) (lf 6936615359831718608908) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638247921714299016) (lf 878307491996762156) (lf 846770195682263082) (lf 7674638247921714299016)) (node (lf 11879686313) (lf 1008893184392282140) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 9372062982216054931510) (lf 1728707) (lf 1728707)) (node (lf 17114816747) (lf 720657313769357326) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478020865789331144716) (lf 1008913531800387648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8120623129) (lf 756691601904173086) (lf 8120623129) (lf 8120623129)) (node (lf 1007643) (lf 1004407180038225934) (lf 1007643) (lf 1007643)) (node (lf 3227943) (lf 7674593213570546450452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 1044932980823097394) (lf 11208417415)) (node (lf 2751782921) (lf 954842291477266448) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 7379562412976084877352) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 738678308946083848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 105564055535644) (lf 9002866882067200196644) (lf 87420906365067)) (node (lf 103915460059301) (lf 8264916047727113371672) (lf 103915460059301) (lf 103915460059301)) (node (lf 13960249484) (lf 105557411708974) (lf 13960249484) (lf 13960249484)) (node (lf 16846348531) (lf 801728703997820940) (lf 16846348531) (lf 16846348531))) (node (node (lf 5704491029) (lf 13086703662) (lf 7674692308155511570480) (lf 5704491029)) (node (lf 499763) (lf 864785690750451740) (lf 499763) (lf 499763)) (node (lf 729159) (lf 1117009263874179130) (lf 729159) (lf 729159)) (node (lf 9408965512754617893054) (lf 6272631653468280750094) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 9371720695450234617886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040479) (lf 122608164274236) (lf 1040479) (lf 1040479)) (node (lf 3277113) (lf 9002803822876323872788) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 747687708834709540) (lf 1204357)) (node (lf 1008911880453030032) (lf 9371630615761105649680) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823350956091) (lf 7379562407478526738462) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 1098994318561935396) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 89619861815312) (lf 127554087125096) (lf 92919001325701)) (node (lf 128104984289445) (lf 8265006115321614434320) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 1144008871808188460) (lf 15503843527) (lf 15503843527)) (node (lf 9150634525732254580904) (lf 6494001586253917896712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 9002812839971183280166) (lf 44531361882121)) (node (lf 61027123601455) (lf 1116976278525132824) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 1008922871206674478) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 6936741460621285212172) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546503) (lf 954863187500105782) (lf 9002893911361545863218) (lf 10671546503)) (node (lf 11363716799950563344404) (lf 1008906378532012060) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 2023575) (lf 9371900862525073948744) (lf 2023575) (lf 2023575)) (node (lf 3293453) (lf 8560136005003482988558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 882796797167697958) (lf 2483101701)) (node (lf 125905692565637) (lf 711647909854298128) (lf 125905692565637) (lf 125905692565637)) (node (lf 69823216607263) (lf 774711498777133096) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852597349) (lf 122607358541872) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 8560054952304818077732) (lf 13624254603)) (node (lf 1053936882281627786) (lf 83566776254488) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 7379562415175108132908) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639370194860933164) (lf 7231970428395444469768) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114909770817679) (lf 864783498371137576) (lf 9002803834970951778346) (lf 114909770817679)) (node (lf 26941189365777) (lf 9150593950447406153752) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 9150449851752004452406) (lf 15101206729) (lf 15101206729)) (node (lf 1121531563521933528) (lf 9002812825677532119052) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134356) (lf 123158389325882) (lf 1071960072790048828) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 1008916274136809500) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 950340894631034892) (lf 14564368537) (lf 14564368537)) (node (lf 3408159) (lf 1098966279941685268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3260781) (lf 801737501433020464) (lf 13221798021)) (node (lf 1035927981128999074) (lf 6715389541134645952528) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 532529) (lf 819747495050919976) (lf 532529) (lf 532529)) (node (lf 7449944167) (lf 7674476113383164837896) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 1144003925751349272) (lf 8560090981101837107236) (lf 95117487743109)) (node (lf 59926672416805) (lf 6715371531134182948888) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663115) (lf 9371900847131911159852) (lf 1663115) (lf 1663115)) (node (lf 16040730801) (lf 6272559594774731063308) (lf 16040730801) (lf 16040730801))) (node (node (lf 1204243) (lf 927848737165393964) (lf 9002866885365735079978) (lf 1204243)) (node (lf 106114751733905) (lf 92362064068636) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 1008911876090232890) (lf 64327135043605) (lf 64327135043605)) (node (lf 2048188) (lf 7674512145478718750734) (lf 2048188) (lf 2048188))) (node (node (lf 85837127663780156267462668) (lf 1144021520621748288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 335897) (lf 7822176178857304195102) (lf 335897) (lf 335897)) (node (lf 1826971) (lf 1004392886789505044) (lf 1826971) (lf 1826971)) (node (lf 3195179) (lf 6936741465019331723284) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 855787294031331388) (lf 22541666230281)) (node (lf 26940786647049) (lf 819734300911386640) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 9371810772940340330536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 846764700003172360) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124972175) (lf 116559171977244) (lf 1044925280752042020) (lf 113810124972175)) (node (lf 97318390243469) (lf 83566776401944) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 123151745237038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 1044923083876270092) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 113260637044782) (lf 8560145030894435418160) (lf 954846693886673028)) (node (lf 4094058533) (lf 1008900880973791260) (lf 4094058533) (lf 4094058533)) (node (lf 581655) (lf 1144050653250650170) (lf 581655) (lf 581655)) (node (lf 8120967233) (lf 8781388847497343172622) (lf 8120967233) (lf 8120967233))) (node (node (lf 8191210140627843072142) (lf 1117015863829921888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 900806791724908574) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 1004393987374891044) (lf 2089183) (lf 2089183)) (node (lf 3506491) (lf 801722104780570644) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 846766900637040676) (lf 1204359)) (node (lf 352291) (lf 79167924437008) (lf 352291) (lf 352291)) (node (lf 35738356146207) (lf 9150449838557864919070) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 950357389318963242) (lf 1925351) (lf 1925351))) (node (node (lf 6198790635083801870468) (lf 900827137522073616) (lf 6494001601647080685604) (lf 6198790635083801870468)) (node (lf 1044931881915957412) (lf 8265069165716397735952) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 7600878308063751618604) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 6567806576947399835656) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389073414974177288) (lf 954870333990141982) (lf 8560136018197622521894) (lf 10035389073414974177288)) (node (lf 61026049810471) (lf 8265006119719660945432) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 1144037459110920238) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783927) (lf 9002776796880513089548) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 1116992774085738550) (lf 1071954575231909938) (lf 1253401)) (node (lf 4228309031) (lf 113254932627484) (lf 4228309031) (lf 4228309031)) (node (lf 5973385289) (lf 9150539936938691559502) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 9003056021156922195982) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1071947981517602854) (lf 4630618117)) (node (lf 1026913085091496068) (lf 9150296708473952649232) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551833759) (lf 7822194198753371848744) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 116010422992946) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 819744752580083736) (lf 6567833613938326896676) (lf 11476885643)) (node (lf 26941055131685) (lf 1008889885857382424) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 9150449846254446313516) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538450182190) (lf 8781496930589865377800) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 97317584773261) (lf 1116985077504344104) (lf 8560090984400371990570) (lf 97317584773261)) (node (lf 26941055115281) (lf 774706000279355420) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206673) (lf 9371846809433940754486) (lf 15101206673) (lf 15101206673)) (node (lf 136905708339416) (lf 846753703007846412) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1269787) (lf 139651063988282) (lf 1099005860212736104) (lf 1269787)) (node (lf 450601) (lf 1144027563506122780) (lf 450601) (lf 450601)) (node (lf 16711885001) (lf 1004406080392364044) (lf 16711885001) (lf 16711885001)) (node (lf 3522847) (lf 6936714443421567451156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 936845490254381104) (lf 2617319431)) (node (lf 1384489) (lf 7600833256674315042832) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 9150404808059149271080) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577798375) (lf 7674485120582419595272) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 107213658325020) (lf 7010609514903689986084) (lf 774698310208405636)) (node (lf 33538124849165) (lf 9150341748868272947224) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027415693) (lf 100059450884142) (lf 14027415693) (lf 14027415693)) (node (lf 130857454665904) (lf 7010429357724455305228) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 1098971775352274986) (lf 12013707411)) (node (lf 864788446778294416) (lf 900812289282998300) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134704738771141) (lf 954873077803057210) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735103) (lf 792721504877281294) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777399830) (lf 1117002671837872200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8120508441) (lf 774706000413687838) (lf 8120508441) (lf 8120508441)) (node (lf 1663131) (lf 116009483894820) (lf 1663131) (lf 1663131)) (node (lf 3359023) (lf 8560054943508725055508) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760533807327459983364) (lf 3277185) (lf 1071960076145508412) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495621) (lf 9371900844932887904296) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 87970057912328) (lf 16712016103) (lf 16712016103))) (node (node (lf 927820697673220230) (lf 136350381572124) (lf 9003083054849314373668) (lf 927820697673220230)) (node (lf 792728653582860428) (lf 1143997876691910680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644899552838074382) (lf 927847081589604398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662549) (lf 6493992581253686394892) (lf 16443662549) (lf 16443662549))) (node (node (lf 116558434312324) (lf 123156241842222) (lf 882802291236175920) (lf 116558434312324)) (node (lf 7852154917) (lf 3892690972) (lf 7852154917) (lf 7852154917)) (node (lf 1827033) (lf 9150485886046581620800) (lf 1827033) (lf 1827033)) (node (lf 3187075) (lf 6936741461720796839950) (lf 3187075) (lf 3187075))) (node (node (lf 123705863954585) (lf 1144050655733727352) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094124061) (lf 1144001175226794014) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517712) (lf 1004399484933111844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 846758101054357524) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1044925284241702948) (lf 1335435)) (node (lf 1400995) (lf 900799095143366672) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 8265096195010743402526) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 950357389721616432) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399558) (lf 1008913528579162128) (lf 8560036937906308562980) (lf 7379454317793767399558)) (node (lf 32438747504683) (lf 9150593946049359642640) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 9371765739143089799212) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 7674638242969750470664) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 1144003926154002462) (lf 8781505954281794551846) (lf 79724190736521)) (node (lf 34637770711055) (lf 8265042148516679974936) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712335) (lf 927841584031416374) (lf 1712335) (lf 1712335)) (node (lf 8121147509) (lf 7231916387398939181068) (lf 8121147509) (lf 8121147509))) (node (node (lf 84122774184073) (lf 105564055535674) (lf 855787290541670460) (lf 84122774184073)) (node (lf 93696104730988573316399126) (lf 139646432919580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967257) (lf 9150593983432754987092) (lf 8120967257) (lf 8120967257)) (node (lf 3424537) (lf 792721505279934484) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 846770199171924010) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 756683906128085008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139650863194270) (lf 819747494782418984) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443580645) (lf 116011094081596) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 864780748853870616) (lf 7674638258362913259556) (lf 24740957921293)) (node (lf 33538124898341) (lf 6346391613663047041048) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 9150485875051465343020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 936823496532164616) (lf 17114718439) (lf 17114718439))) (node (node (lf 114909770817673) (lf 819749701120606252) (lf 7010609518202224869418) (lf 114909770817673)) (node (lf 11215908654132681342992) (lf 864777994168942620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027399313) (lf 9150539923744552026166) (lf 14027399313) (lf 14027399313)) (node (lf 2089211) (lf 9002866868873060663308) (lf 2089211) (lf 2089211))) (node (node (lf 10671579283) (lf 927848738507571264) (lf 10671579283) (lf 10671579283)) (node (lf 4362526745) (lf 1117015860944044060) (lf 4362526745) (lf 4362526745)) (node (lf 1007709) (lf 122604942622732) (lf 1007709) (lf 1007709)) (node (lf 3309861) (lf 8781388850795878055956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 1098975076840013872) (lf 11208302727)) (node (lf 57727112241189) (lf 9371720687753653223440) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115489988768) (lf 954855485616898088) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040911047) (lf 6272559592575707807752) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 100066497314844) (lf 846766897147379748) (lf 43433863553039)) (node (lf 90671650296583557193433100) (lf 774702702684110872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114362766885004) (lf 954863182198259758) (lf 114362766885004) (lf 114362766885004)) (node (lf 1990771) (lf 738678309214519308) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 1144021519279570988) (lf 8781451916583824146480) (lf 1220629)) (node (lf 133053122240674) (lf 1144006672784883740) (lf 133053122240674) (lf 133053122240674)) (node (lf 972894631594852500) (lf 1008919572671742010) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1148555360443678942) (lf 1044923084010487822) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88521357615247) (lf 1117005968225271886) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064487979) (lf 7379472335485979164702) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 122606956314666) (lf 6510321693) (lf 6510321693)) (node (lf 3244337) (lf 6567833605142233874452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209028) (lf 878288798419763216) (lf 104464342941758) (lf 79791760605869320014209028)) (node (lf 7046766601) (lf 927820693310488592) (lf 7046766601) (lf 7046766601)) (node (lf 14295801989) (lf 819749693805674540) (lf 14295801989) (lf 14295801989)) (node (lf 16712016101) (lf 6493992579054663139336) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 774708756708950046) (lf 6936768496512700645414) (lf 1187857)) (node (lf 26941189349415) (lf 7822239225953552613400) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1144019866924613678) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547861) (lf 7674584201973245181964) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080563207) (lf 139648916504622) (lf 7231970451485188653106) (lf 2080563207)) (node (lf 958525) (lf 116553870065692) (lf 958525) (lf 958525)) (node (lf 1728711) (lf 9150512907644345892928) (lf 1728711) (lf 1728711)) (node (lf 3326211) (lf 8781442890692871716878) (lf 3326211) (lf 3326211))) (node (node (lf 106113677861009) (lf 6198790635077291409424) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221912093) (lf 8264961087021922041886) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709958062240) (lf 1004406082002976804) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293509) (lf 9002866873271107174420) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 9003056024455457079316) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 7822104113566684741648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 35738356244535) (lf 1008893184392511518) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 122606553235492) (lf 876647) (lf 876647))) (node (node (lf 110512261111943) (lf 107212047761424) (lf 107762877825092) (lf 110512261111943)) (node (lf 128104984289447) (lf 7379562399781945344016) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 954857684640055340) (lf 13893181639) (lf 13893181639)) (node (lf 16712016041) (lf 8560027915313891016712) (lf 16712016041) (lf 16712016041))) (node (node (lf 44531361898505) (lf 89620801339422) (lf 7674647266661679644710) (lf 44531361898505)) (node (lf 26941189316623) (lf 927825091356999704) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 1008919572671741998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130803) (lf 6936723446222775697420) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282175639) (lf 878307492667850806) (lf 8560145031993947045938) (lf 12282175639)) (node (lf 7852236837) (lf 864791188308672540) (lf 7852236837) (lf 7852236837)) (node (lf 1826967) (lf 9150593972437638709312) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 9002812826777043746830) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3539291) (lf 792724804620124198) (lf 1089541)) (node (lf 95119098552453) (lf 1143993478645252112) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638307647519) (lf 9372062969021915398174) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 1004407182319927344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 107212584484888) (lf 7010528450110397169700) (lf 9597722763)) (node (lf 90068884532267569981440010) (lf 774702701744455704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485861384) (lf 1008900880973905964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639370194860933164) (lf 7674647250169005228040) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97316511015049) (lf 878301994170105896) (lf 7674638261661448142890) (lf 97316511015049)) (node (lf 91277957943849737030778894) (lf 8265096191712208519192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206735) (lf 7379562420672666271798) (lf 15101206735) (lf 15101206735)) (node (lf 991321) (lf 7010564465713276665868) (lf 991321) (lf 991321))) (node (node (lf 119307817394313) (lf 116559171977274) (lf 936852083834486844) (lf 119307817394313)) (node (lf 855784546461073558) (lf 1116998268757737500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 1004399483054063624) (lf 15101272277) (lf 15101272277)) (node (lf 3490077) (lf 1044923084413141012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 93469226663978) (lf 13221601413)) (node (lf 127005875314855) (lf 9150341744470226436112) (lf 127005875314855) (lf 127005875314855)) (node (lf 532543) (lf 954855485616799784) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 6936777502612443775012) (lf 95117487743115)) (node (lf 59926403964941) (lf 7822131139562495524888) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 9371873825534146887724) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 639588120148426764) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7674638256168252850316) (lf 900814494413422636) (lf 8781496949281563050026) (lf 7674638256168252850316)) (node (lf 106114751766673) (lf 1116979577059786780) (lf 106114751766673) (lf 106114751766673)) (node (lf 1990867) (lf 900825483422728250) (lf 1990867) (lf 1990867)) (node (lf 16846332093) (lf 6124985643284297842702) (lf 16846332093) (lf 16846332093))) (node (node (lf 10478164980977407000588) (lf 1116998271643877440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 532521) (lf 756691602709479454) (lf 532521) (lf 532521)) (node (lf 104576584825608356753915930) (lf 122605076840462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3309863) (lf 8781397857995132813332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 97867273175090) (lf 13356032135)) (node (lf 7046766631) (lf 1008885487811018768) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 7822284270745919422504) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 747685508200841224) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 107215269134364) (lf 8781532974780047196196) (lf 113809185431691)) (node (lf 95119232770189) (lf 9150359763266782461976) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 109955995090990) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 846764700271607820) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 105564055535662) (lf 8560136023695180660784) (lf 117108257235091)) (node (lf 417829) (lf 900814488306286620) (lf 417829) (lf 417829)) (node (lf 974937) (lf 1144030862041055290) (lf 974937) (lf 974937)) (node (lf 8523817057) (lf 6493992582353198022670) (lf 8523817057) (lf 8523817057))) (node (node (lf 8191075032088930599054) (lf 1117009268907638868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550665754) (lf 819741997224280094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778271) (lf 14161281132) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 6936777493816350752788) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 765702107344224292) (lf 1335429)) (node (lf 1335331) (lf 711647907975233552) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 7600923336363444011038) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 1099000915631702052) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 107212047859728) (lf 1099005863165591656) (lf 92919001391241)) (node (lf 128104447385737) (lf 9150449830861283524624) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 819749694074175532) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 6936723444023752441864) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 900827138461597726) (lf 7010609516003201613862) (lf 44533509398541)) (node (lf 61026184060943) (lf 1143997876692008984) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 1117009263874179118) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783987) (lf 7010528436916257636364) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282224791) (lf 954870335600754742) (lf 9002947954557074407474) (lf 12282224791)) (node (lf 1499191) (lf 1116992771199516700) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 9150593976835685220424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293455) (lf 846754802519474190) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 936839992696242214) (lf 4630585349)) (node (lf 774711505958748292) (lf 7084261372214724771856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691372703) (lf 7084324435803647606824) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 1071979318672736304) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 878296495538143256) (lf 765702103854563364) (lf 10403045515)) (node (lf 1053936882281627786) (lf 864774695634042904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 7600923344060025405484) (lf 128106595147913) (lf 128106595147913)) (node (lf 200118431940652) (lf 7674692286165279014920) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 88520417976457) (lf 878307491728326696) (lf 6936777505910978658346) (lf 88520417976457)) (node (lf 35737416622121) (lf 9371954879332323426328) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712329) (lf 9371810780636921724982) (lf 1712329) (lf 1712329)) (node (lf 136905708437736) (lf 7010609501709550452748) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972861642219094152) (lf 136350381572154) (lf 1098981670956924988) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 1117002666804314140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272265) (lf 1004384090159480844) (lf 15101272265) (lf 15101272265)) (node (lf 3440927) (lf 6272631656766815633428) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 846773497706807344) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 774698304637599760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691421873) (lf 7084369471799921393704) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 630578721870413832) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940485) (lf 1144021517937393688) (lf 801730900873592868) (lf 9731940485)) (node (lf 33538393350157) (lf 756688304174596120) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 9150593961442522431532) (lf 15772278987) (lf 15772278987)) (node (lf 15638077617) (lf 6493920523659648335884) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422724115) (lf 954857689941966892) (lf 882798992701292586) (lf 3422724115)) (node (lf 12953460905) (lf 819747494782369820) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726248130400632900) (lf 1116998268757737530) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16779215036) (lf 738678309348737038) (lf 16779215036) (lf 16779215036))) (node (node (lf 10478164998020038557708) (lf 954873083104755784) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 991273) (lf 8264898036627138740254) (lf 991273) (lf 991273)) (node (lf 1728715) (lf 950352989795991572) (lf 1728715) (lf 1728715)) (node (lf 3309867) (lf 7010528441314304147476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 882808891795603516) (lf 40133852274697)) (node (lf 57727649128485) (lf 7084369458605781860368) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565910645915652) (lf 7600959370658021179432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751456828358694338600) (lf 882793497022201864) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955787) (lf 116561319460892) (lf 8781695104366632828964) (lf 113810124955787)) (node (lf 103915728511117) (lf 954846689523777560) (lf 103915728511117) (lf 103915728511117)) (node (lf 100948774286038799349235726) (lf 136347495383086) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679253) (lf 87970326347788) (lf 7852679253) (lf 7852679253))) (node (node (lf 116558434312338) (lf 113262784528430) (lf 855780693471903792) (lf 116558434312338)) (node (lf 4094058517) (lf 1116987273641295900) (lf 4094058517) (lf 4094058517)) (node (lf 974871) (lf 7600959383852160712768) (lf 974871) (lf 974871)) (node (lf 211114689232960) (lf 6936723447322287325198) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 8191210140077751713934) (lf 1117015865977405536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575931) (lf 954849988058660894) (lf 4362575931) (lf 4362575931)) (node (lf 1826975) (lf 950352990869733412) (lf 1826975) (lf 1826975)) (node (lf 3522875) (lf 8781451901190661357588) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 855774099891798052) (lf 1335431)) (node (lf 417827) (lf 819734300642738192) (lf 417827) (lf 417827)) (node (lf 69823350956079) (lf 9371810767442782191646) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 1004406082405629994) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 927848735286345744) (lf 6567788577942053109796) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 8265096187314162008080) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 40136939708425) (lf 7822239236948668891180) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 6936741458422261956616) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 1008913529518686238) (lf 846767996659007526) (lf 10035389090457605750796)) (node (lf 34637770743823) (lf 9150449835259330035736) (lf 34637770743823) (lf 34637770743823)) (node (lf 1513254010252492816) (lf 1144050653250650158) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 6567833600744187363340) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 1116999922186387510) (lf 1098976173398786098) (lf 1677893641)) (node (lf 3691307031) (lf 116553870163996) (lf 3691307031) (lf 3691307031)) (node (lf 8120901717) (lf 9371900865823608832078) (lf 8120901717) (lf 8120901717)) (node (lf 3522833) (lf 738678309751390228) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 1098969579281874982) (lf 4630683653)) (node (lf 1026915284114751620) (lf 9371657637358869921808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105565935550622) (lf 8264916056523206393896) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693605) (lf 122607492759602) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 6936768495413189017636) (lf 13624500363)) (node (lf 33538393350187) (lf 1116976278524887064) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013001) (lf 9371810775139363586092) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503516619794991923246) (lf 7674701293364533772296) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114909770817677) (lf 1144006675268616232) (lf 801734199408476202) (lf 114909770817677)) (node (lf 35737416572945) (lf 86864505847836) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712273) (lf 7822347328837284118582) (lf 1712273) (lf 1712273)) (node (lf 136905574121688) (lf 8781496932788888633356) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2080612379) (lf 900825489529700416) (lf 2080612379) (lf 2080612379)) (node (lf 450585) (lf 1008922871206674460) (lf 450585) (lf 450585)) (node (lf 14564270233) (lf 950363984375562252) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 7010501419716539875348) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 1044931881311469616) (lf 2617368583)) (node (lf 26940786663461) (lf 7822194185559232315408) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624304816) (lf 9371765736944066543656) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257863) (lf 720657313366704136) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 94568939094044) (lf 7231970443788607258660) (lf 1171471)) (node (lf 59927477723173) (lf 9371702677753190219800) (lf 59927477723173) (lf 59927477723173)) (node (lf 13624713357) (lf 864791188308672558) (lf 13624713357) (lf 13624713357)) (node (lf 15973613744) (lf 666609717912698892) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013723795) (lf 1116987276527599660) (lf 7010564485504485965872) (lf 12013723795)) (node (lf 1466419) (lf 954855485616750620) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 1008916274136809530) (lf 134704738771093) (lf 134704738771093)) (node (lf 115457101795695841518534718) (lf 846764700405825550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11511308769138040963096) (lf 6715389548831227346974) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 2056347) (lf 122606553661476) (lf 2056347) (lf 2056347)) (node (lf 3457327) (lf 765693307761541140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605864921497911300) (lf 105564055560256) (lf 1098981673909780540) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 9371765723749927010320) (lf 3288670217) (lf 3288670217)) (node (lf 125908377215173) (lf 9150593959243499175976) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 1098966279136378888) (lf 15638257865) (lf 15638257865))) (node (node (lf 927828394321764490) (lf 136352529055772) (lf 6567806593440074252326) (lf 927828394321764490)) (node (lf 846773498580123788) (lf 819738698957897752) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912858300559) (lf 954868679756480558) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114405) (lf 6567779557548658819084) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 123158389325870) (lf 9003056039848619868208) (lf 1237015)) (node (lf 7852154901) (lf 105557411610652) (lf 7852154901) (lf 7852154901)) (node (lf 1777863) (lf 9371846814931498893376) (lf 1777863) (lf 1777863)) (node (lf 3219847) (lf 8781415869095107444750) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910161) (lf 1144050657881211000) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064438813) (lf 819741997492781086) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622460577) (lf 950357388916310052) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 9002857866071852417044) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 90170691780644) (lf 1597579)) (node (lf 1466531) (lf 927820693310242832) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 9150539910550412492830) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 1004400585250062384) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399556) (lf 1116982327450206224) (lf 8781397866791225835556) (lf 7379454317793767399556)) (node (lf 32438747488267) (lf 9371954874934276915216) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729796874249) (lf 864785690750566444) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 8560081958509419560968) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417992845) (lf 1144021518340046878) (lf 6567833617236861780010) (lf 88520417992845)) (node (lf 61027123585063) (lf 9150485864056349065240) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027448465) (lf 954863182198292534) (lf 14027448465) (lf 14027448465)) (node (lf 8121131113) (lf 7674638245168773726220) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929289) (lf 107215269134394) (lf 8781505966376422457404) (lf 88520954929289)) (node (lf 105015642841255) (lf 900825483422728220) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 9371954912317672259668) (lf 6510288921) (lf 6510288921)) (node (lf 3375389) (lf 801728704534691860) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 855777398426681386) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796011678) (lf 92362869424168) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638241477) (lf 122608163848252) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 878307490654584856) (lf 8560081973902582349860) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 6715326495137909162008) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 9371846803936382615596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 8781587002582412951560) (lf 16040911055) (lf 16040911055))) (node (node (lf 114910844559497) (lf 878301994438541356) (lf 7231970447087142141994) (lf 114910844559497)) (node (lf 11215908654132547092496) (lf 900806791724777500) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206673) (lf 9371900852629469298742) (lf 15101206673) (lf 15101206673)) (node (lf 2056435) (lf 936825695555420172) (lf 2056435) (lf 2056435))) (node (node (lf 10671579275) (lf 954868685058244672) (lf 10671579275) (lf 10671579275)) (node (lf 8120705079) (lf 1144037459110920220) (lf 8120705079) (lf 8120705079)) (node (lf 761883) (lf 122606285078542) (lf 761883) (lf 761883)) (node (lf 3326245) (lf 9002749779680795328532) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 846774597218435122) (lf 13355786375)) (node (lf 3288670247) (lf 819734300642885648) (lf 3288670247) (lf 3288670247)) (node (lf 565315) (lf 1008898681950650408) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 6936642379230459625480) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 107214597963804) (lf 8781496945983028166692) (lf 43433863667727)) (node (lf 97318390292645) (lf 7084324427007554584600) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766885004) (lf 1008906378532012078) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577896691) (lf 747685508469276684) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946361877) (lf 100066497314862) (lf 9002812845468741419056) (lf 1946361877)) (node (lf 1089971177395601554) (lf 94561087356956) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098997070630109332) (lf 1117005965339246650) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1148555360443547838) (lf 87970460565518) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 105014166282395) (lf 1117005970372755534) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576115755) (lf 7822194193255813709854) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 116010423418930) (lf 6241820701) (lf 6241820701)) (node (lf 3326257) (lf 6936768486617095995412) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 878294295977984016) (lf 1071961175657136190) (lf 84122371432583)) (node (lf 97318121824421) (lf 954842291477364752) (lf 97318121824421) (lf 97318121824421)) (node (lf 15369543813) (lf 94561892679724) (lf 15369543813) (lf 15369543813)) (node (lf 15638241481) (lf 6567779555349635563528) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 7674638259462424887334) (lf 9346855575561)) (node (lf 34637904994347) (lf 8264961083723387158552) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532717199) (lf 954873077803057198) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004498644) (lf 8560027917512914272268) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691241495) (lf 139651063988270) (lf 846774593728774194) (lf 3691241495)) (node (lf 303125) (lf 123151745138716) (lf 303125) (lf 303125)) (node (lf 2023635) (lf 9371873836529263165504) (lf 2023635) (lf 2023635)) (node (lf 3350935) (lf 6936777490517815869454) (lf 3350935) (lf 3350935))) (node (node (lf 123705863905425) (lf 6346364587667236257808) (lf 123705863905425) (lf 123705863905425)) (node (lf 4094009373) (lf 9150404802561591132190) (lf 4094009373) (lf 4094009373)) (node (lf 123709957996704) (lf 950363985986175012) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342661) (lf 8781532965983954173972) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p37572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b041b48e61042e0acc42882371d320f7475782f11c9a028c75e869307be3adc113822904aa00c474e82191b5236ac91082831d7618ac354884710921dd43bb87cb107a0a8c18083031caa3afc030865f04a60e8c1d29253244e1bfc39a85b902e9489e75d86230e4a19c427284950901488674c869324020a8c3e587750fb2488a428c2e51d5e487c92b8ea68eff1dfc428521fa43e055491e521f843248c23e0c85f0f81085e10c8215042e3a64753921f05ca3abc1bd837d1cc2489c760521f842e3a9c10c92211cc201240aa92508ef7030c748877b1d8108de0188e9d043208dc90f82b3045e011475e923f85a6393291ec37b1cc1487e11b91cd1d72117c10c8ebd01863b04319878d1d221dec74c921f046a009c02280491c9a3984051921724320a9290fc23701863b04748877b1d321e3475e863300620864307921f1c9a0bc4757837107123a9c73091cf2372211c92687750f9648fa90fc0a324b1473610c804d0c8e08d2748c0c31d8208641178049070639823c6c0c31d823af410c868f0d263a643bd91cd045d1dee172924e81873af410c8645046208d40138045009a01247268eb91cc2030c3498e9081873af431a845f0d52212c42787790ef61fe43c6846f02ca030c0518e91a47a3a6211bc0311d3a095490f8ea7046e495c92a8e99056648fc75e87cb0f9a1a4c3ba87770fb2211c3e183390d520ecc301862b047a3aec1418e908f8b1de43e24237a43e3a9c11b82b324ab08641b4836b1cc249547604237a43e3a9c018821924ae3a6490082831d760d941b4836b1d5e398476080490c8a08dc1788e4d1d7a028c315869324b3484c152525784320d941b4836b1d5e398476082e524ab01243228236a4a7155c2ac858f097e492623180630a021974249521f8432487c730804902aa4924928c2370c1e0d82927c37d1d5d48fe159923ea49b3a649268e9ca493492474c82b3243e39840aa80311d3a0864912835b1d820df475782f11c9a3af40518693054a1f2c3e687750eee1f643e19203249b480417f839f1d6d480e0aa821906c21ba4311835b009209540188e9d2406492e1cf8eb7088a0ce2901c38f1b5236ac748823b00a2015c01292031ca9492690f8e6102aa08641728eaf2463489491852478f82217c3ec524588ca1762921c627004a092431380250e2e49060c883aea43f487c74c9221247b0b941bd8eaea4430864910435f843219143718237001a0d7a90fd23d243d48fe15086931d7948f6159829b00620dec75782f11c9a3af40518693054a1f2c3ba87d9108e488c1418ebb0c561a9a911c2551d3a48042268338a43f0e0c76087878432487a018c21900621e1c911523b90c21f3226fc27f043248ec119860b0c1a137a91dc0090016093c30a82aca47308640058236a46f1914919c219246548d610c8236a467011411b520f8432483a90dc461009a191c240521990be1f2a3c3c0490062086490d44df849e004c156403184320bac17682df1d7a3abc7268e990f0e137c75c8647046a0a340188e61243205cc2ac923186fa3b0290cc15506ca3a9a0e1c4cd09c100c675d862b1c9a3abc01881c301461a4c15986ad0186213c36ec8290f1913fe42d87f889bf0bb472680351d7a18d422f82eb1d5e0b7c74c878701461a4c10a82b30432137c11a860f0c8a3b04356884710961dd43bc87cb0ff20a9423783dd0a9a3a9c90c8e6089bf0bb475e863505d60b7c74c86930566086412a827f051a0d0c7488ebb0c9e137c3ba88470d59137e75e8e4d0c6a119c22f80a30d26085475787c10f9620e490682a3054a182472a831507ba1b7475f8ea706c2005400d80f509fe137a3c3c0a30d2608541598219001a009c02680491d72398422f86350386030c3c3878b0eea1de43e587f9054a11bc1ee854d1d4e4894760522f843201343238232a45b212c915c85b0f7548a635080b7055d489e0aa92258dc60d8290ed21d24473984910c36907063a9c760921f8c8a1b8c1b0800d046d4876024921b846e183c3228ec106d63a9c90cc15506c1485e3c387f50186059423752158d3a0ab2909c6a924231f2c42f8846a41f0d6c1ae800d0c1e08da906c21500ae0c4c11f40f990ce1eaa07bc0f7002603e2905c6e30dfd482602a864f047d481e05b85d8a40b15d42b99203815e02cc2ec45f78bd217dc3ae85d30a0548067488e9d05fa3a628ffc5e90b5e14ec2fd51fd803200243218480a3f717a42a185a70b1d095e13182571d0d47e62f491f78b6217f26dcc5e90a36132428244b381560b8c06a44a9896612a42c74db79b6e36e42c751f58d3e0ab28f9d1c903de13160df8024897f13142bb84bea3e31a6c34c85d8a3df133c2ec86990a1547b62db81aea3d716dc0d851e9905a19ce43188128ce319cc3018670a3cf177c2a881c723cb205442e87a2a3c717740e385f523c31e84431882ca3bf1d0431345218b5e17a429085f8a3bb17ac24384c90a3214128edc5e90a5a17e28ecc4c909b5475e34e82b0a3ab16e40d851d38e2e189a0d9c1b907ea0f9a0d4c1b30af606a28e8c0b5055d473e34986a6a39b002c15651cb8c9a1a5c35b51c9831206f40f751c78bce06dc8e2c4112381470e8e183c9076e34b28e1cb1707662c028e0c17f03a946fe05480ad0bb146f6310860d2377012411b51b982aa0d7a8dbc2110449) (ReplayFast.packedGroup 6 0x2b2c293806f01ee39421d3c3a70b1a0ea297fd2f725d630da97ec71525294bee0c392f98b5a06b297bcc2f102630e497b83d315954bde97a85e925c54bd6617881318721db461b52f3812247aa978c5e925a14bbe044807f00494bb61a9845ca5d730ac4098c390ece30ec974c5ed0e7a1c54218875ea5cf16dc0d652e590c61fa2971c5b30bf94b8638787130c4d4b7e2d6855ea5bb17a429c85af0bf14b6e43592d990b2202a96ac53709c14ade2f492b698574b5461552d78bd217f296ac813077230e2969c8130ed230e2968c53f0bfd4b3e4098c390ed230ba966c35903654b2e1c18198a59346fc01245098a561422491c70d0e61248603781989027204c4908923258f1cbc33e8675258b4afc31392c38e7e1d22118c64104614b062cd85150be9477e33e91dea57f1d043a447b58fe61ed295ed0770702405295dc5350bf5477e8ef87488fc721743f1479d90ba1e7295cc70b0e0e189a95bc5330bf14ad63608502a56717b421981e90bae1d7a938c5e1037617d4415886702f21084938527da4fa1eaa958c7450e86189a375c5470e861baa957c3ed0ea14ab60768504a557150c2af52a988e2156a953c0bb03954a962a1855a906720d441952a383720fc40e452a1a4b21e6a04fc1b702f2495c0ea409d813a002404f52658cfa499294fc73d0e994a4638485ed2521204e4098c3b0e1217b4490892325231bcc37b873d25214a760b2926ca5370584936c54124d94a661ac87b38f6606cc41a87eca52f1c2494ac5ed25271cf43af52918eba4a1635c86bd0c4d4a0e2dc81aca4fb219c41552718f560752935c5ef085e063c0f452638e021cd28edc5b924c5204e5a591db10262b2c61681b90dda1be461a854102ca16642a983f524d5476e2ef928290272d2c61685b907ea204c61786f9186a49c43b58bc3186e17bc0fa85fc9027204c94148178bd24a1240ac1bf01ca079a409cc2d16960fd42dc873b102a1bb42ef8165102e20d43f68813178607cc22c8405085e06cc1ac8c2a90272d2c2ef85410dda204c61b859324fa154a409c5e91025205e2a088170aa6164c2ca8c3723b630c2947c70d251b16d4342873490cb219c432528b8d0a1b6a944c0ff038d4a1e1bd8198902b205494152858b5617f2941c6f9186949de24384c2a3ef179c20581bb03a920561f686ed080649dc40a8c3710262f0c0fd91f690272d2c40985df0a8206dc93585530b322b2c10091f6902716c40b08acb040217f2400c81310c6200240acb4b0bbe15043768593102a49fe0b28552902b100c5a585df07da205442e87a324fa2f0c93f83ed039206e4616528186b20f9a93fc15d02c22b2c934c5b924d149f640a885d0f46177c0db927b82ca072293bcb4b0bbe15041f686ed0bde17a45e18c37036e164c93b926ca4f3217440a527782ca2d2a938c41924e149d64318868a4e7204c431879aa4e317942ef85410dda06dc0b281c90f421e8c431885d0f5a20540ea85690aa549be40988630f5949b62a9926b902a21743d181c8a4d307cc0c181aca4cf194c3ae52658e1217b433a86270e8a1ae43ae5263830e06b2930c5ed0e7a1c243ae86bd0d721cc492fc6f30dee189a92ec8350f65496e8f081c8a4b3218c3d051c7836e471c92bc1c924ab1eac433879ea4a716ac3984225837e07a201cc03904494946238855ca42b02ac90a524f8cc619842c7524d8e2a1d7a925c62d247f1c7c33543618c3a18840ac8360a47b188430a805d049d216e05580d48f771eec42d884b0d4d0abe10e80ab05d20aba918c7550d691ee609080d48c5318a43dc5227816a176274ec21f1d39488e2dc81aea4431ba43a4521f8d2e0c6c05282a286c7087c1b1521d8cb20a1c31c52178dc63a622fbc5770af217da901c15506b7087c1ad52018e7a1d2a8ddc0a506260a8a760c61d1d213afe05882ac88df117c2374ebb89ae17623dbd2190f6d1ff641487fc9d73010c0b54eb785c60aba245c48b004911b622f854d08d93a9e10f86150c3a094c00a83629d3b004c00d82530c2e0d8a74cc1551d23087c1b04e558d221a9a726c5a90b1d1cde025855902e51cbe39785790e6d20fe42d883e8f1321843c44dab8c8248d23b9c773000d36a6186833890a31a7c2ec483990b6212a3e5c21923751e362e984e08c131a9c304884710be20e23bdc0670b1d1de635383390eef18a4424477584320114178822e81871a4c10a80a3018518e6030824e8c5321843ed4237849609340098615056108b63228217843208c2061d213054500c611b8777056600c40618ec0806308dc10c822d046a012473080451c9a009c00687770566473475c845f042e00c431c837707123a9c757835b05ca493474c878d01460a8c90c9216845b1ddc3228ec1045a3934178924e845b1ddc15982370ef63a640188ebd0c8a3b043c6822d0c52182c8e68eb908be085c10c803501461aa4423884b0eea1de43e587f9054611bc900854b0a9a093c73087cd802a05ca3bbc23700623a7410c822f008a3af491f8e90846f086490e8ebd046e3a9c4288e990566085c01882190d26487c75782f11c9a028c6d48ec1070639840aa835b249a0a8c3e587cd0eea1ddc3ec87c3240536a64288e99056608dc753921f1d5e0bc472680a30d26095410b80311d3a0864371835d249a0a8c3e587750fb2492c911423786d6)) (q (ReplayFast.packedGroup 6 0x178c27745538a82154a2a7c5410a9d076e2f381da83a7179c0e941d98bce07623abc5e50ead13d62f184f489e7178c27944ed8bc613b2278c5e309e11fbe3f987ee903f20d440f47a7906a1e9a3fbc8610fed20a643088488fa721643e9479590b21e523bec85d0ef91f8642e87e09037218c40d481d90ce20723f3c8670fcd1f5643387d48fe31fc442b48278fe221123ffc7f10ffd203e414880e8f1f20a43c7478390521e0a412c85510e91f9642a87e48ee7217c3b9482390be214a2e3c8270b8d208641185c6903f20942e3481d903e171a40dc8210b8d15c640e85708efb206c2b840078efa001a120c21304814d4e0bf81d58bce07529a8c59f0beb17842fa534fa68e1874154934d80363a42614c5a918514d2e0c181e8a38b179c8e252678bda499a95dc5e925754c962dc9324844b17bc112534984064bc22fec5ed0bf9487e10a921e9d7f087475f4639843618e290ac21d2429482e322920aa44b087c91251f5843a47d28ebc21d23ad08d610c82348903118424051d1843a47420adc54902b508ce10c8232845f0864117425184360942129c21b04a50aa610e82a88bff17a42ff45f98bd217e2127c21b049d093610d824c8497086c12545638a86158a2aec5430ab915862a185608a0b17ac28246018bd21802249c46309250ac610e82b0a68f087415542ad843a0ab2283c5eb0a0d140e2f585028a1717ac28547658bda1d923aec5ed0eb91d862f687609d0b00c4742435d843e0d728dcc21f23714d160c391d483db17bc0f641e78bde079a0f4c5ef03d107ae2f781ea8ebf17b43af47638bda1d8a2fdc5af0bf51bae38786eaa43b086c90e5229843a48a226fc2df09bd47262f791c8a687199c39741ef8bde07ba9a0c40526094cfe244858ea67b074c2e184eea67716d499cc6850e594cde01d809488ef150c37e8476a4cf1c4c93353358dfa1bd494253338e7a4932998c6550d194cbe2f584870b1d4cb697287aca65706b40d8816725dd20562f78814a65312bc2c745fb8bd214b42fd53278e121cd241cc6a90ff320e43fc53238dda1cba074c187035d039607280e900494c162f3817903a949d62ef8161254508c610c8230a4db05740d652618e821cfc313480390ba200a2a8c54102c24a8c8f285508f531fcc3d44a5380e6294a5a5c55f078e0ea2565cb4b1596333a5a5c76d1695157e1d4855f24c11e863d0882ca4c30f3456f511b87da4c123f4c5df0b2a49b23ebd2750fd1157e99185b9128625143eb855f256e32ca3ebc5b924c1157e2ee93230b72327c0dc8cb70fae294488d8bdb264e32b4342853d0122130c2c483f50abe1cb437686f91962164c93653278bba16e40dc859b2532324438687310dda1be465883f50abe49b294cc4250e7606e494c91c08faf17742dc8c9f03721f5c656868507ea157c0e4879f10ce1f9c98c8c91264b1c3439a53198e76107c966455f82ba05942af8cb08faf145420187d70ea14c4e40987310e5e1c1c8ef511b830607c488d809123a9446e4a28943264a07c40c185ef0b7232b498c911b0e1a475439a91db0e6201fc04486750df2124c0b985490b1d446e29b8c91193e32dc98981f1030617bc4a183a9190210e411c81ed223603a4125532583e2060c2f780ed03ce06f40df92ef23a94c8e1d48cb526464c92968c5e903f24b42992c3d515bd1e8643187a126154c8e65a9321261e32ca990c76726414ab62f686c10eba1d8438a84368a4b17bc243852525594c8665b931f8e7a4c72926c5ef086a493298ec4030e994c6e2f786c101da1d742c48508a63314342f78943128a143c65780ed0992079c28284e1037a06fc2479317819e009298ac5410aa14c4e2118c80a62317a42fe85f90a7f14fc102530f8b664ada986c48509494bd62d5855ea5d7177c93652e38b721cc296fc7350cae163a969c7090e614ad64a8894f25214aa62168c80a5270fb43a6527f8a864b7a8e0c5e708564702932c18723d549462f38427238130ee24392b49873162c0d54793a4b21e4a3cbc7f30f2d30de2d892b6900b219c4024c358dda1d22619c5e903ea4b8a618c70925221cb437592648b7b17142de81c88abf150c2af4c2f8a1a1b6a616ccc9185715042cb81650de2177c2a94c298a864aa25e1c54324a12d2e3b48cd095971dac6694a398af6163439848138e1619d439647d78bba178437c8cb10a82164c3eb91e90be9202e33e86d28faf1bb437c927f1961156e3b38cb688ef11dc2ad455f8df2157a3d5c8590fad0ea661b83a90f560804565881307a230e23d5cb4b185e30dc2f48c2b25262f0c61692d3081630ec38a873d0eba30a435881b70bce28e41f68c3725ba1b046188c33090a037c0eb87ab0f62219c42c879f10164adc27a85a70b6616ec61a8acb259f05840e45293985e30dc2f48c2b25a630ec38a8435252528e651c929f187528e661b83a9102630e42f292cf0402080c0fd8b4b159628e45e185a502f206dc616842503aa1eac433879925ba30c4037815f033130de61b92eb25e94c2e0dc83f52613057c0e453078b1616241d553058dda1d42981c4c90bb14c0637a8626a5ff132427043a987520fb45a58c2d03724bfc2f48813187217f42c885a7186a4bde0b285df0de249b21d4d2f708b230ac97b8c29085e2f0c97f85e925a228e406c85fd25ba16cc2ff8c31013a) (q (ReplayFast.packedGroup 6 0x1d9c64653f981560ab29fbcb6f0ece2dc29fac51d0a0d4cde02e9336a7e70d3c22b53f18bb617d29f7c6c10a054fb607c882b10a94fae39e929727d311443a653e78ca64ac29f2c6530c7a189a9f1c1bb27c310840eb53df879a0ea22adc0db0ab613c29eec68b0e694f6e06d81d2a7b310c4958875ea71f06ec9c753d7942607dc59a532182f605e452681f717ad250e4a18ae30b3e33224a1c5990b262b92362c6c50d86189a24bc497261e250a406c75d0ebe1ac4202880d09e547060db91c0996b06dc0ea4cb38926163a406c80d0f6a075a528c73d0e91251639e85ad25564cd45b2875c928729446598497128625149e6932119694f5626586a2a7a7133427153d1830a02629e7c053000d4f3637c93bca797029c06a53c98b12130a9e3c18703614f162438502a78720548dd53bf836e072265bc083030a488a658c6c10eb932be29b86da995b16e49dc8b658b1a06b2528ca51196632b465885db0b262d9465b93bf105a17d4286850f195e13248ec84e12783011c3218480a77f1bb42ed85930ce605942a94cb7892e250c4a287490e7a32dc3b38cb5277b16e498953bb81b6075a9dcc5b9276f1a1c39a53b581d600929d9c06104a54ec67a6874ea3b314748ec53afa4fa17d29d6c08f03514eae39e93a98e121d729bcc08f0361422e341862694a332cc6588b651696422c5288497012606a2845cb6516961a2424b8093196632c484593a914a305743448497012616dc2ed85930a5e130c25f848708ce32bc98a8673105a17d4289937914a14ea624b809323d9422e2db858b0306130c29e820aa05f422c817825d20354e9e2c681b090634b6441853a5830606c29d0d3a10aa54e8e98a93a18ce64e7e41685f4a73b0fb40e7538d883a06ec9a9531b8e0e0d722adc5c303a5125e2ad8497193f14cc2ff455f80ba0a5224bc49714a232cc98d8cb1193e14542af85a919592f0e2d4852f178611c49c6531b9966125c528931b0a1a14542898cad195e4e6e8ee84c909c2136c053939988ea03529cbc43503d1157e24b8a510abe143428a8513195a32bc344847124114e3e2129304a3c71a1c3974809890a036c8f18808a4e749cc2a951e390061292251c8030945156e24b855b0a6608327a6c5d309c53af600a816a9d0b4b643d84adfa4c217622adc49723c64e3c2fc857726ba32c456f8a5125ba32b4037855f04aa2d940b08e850ab6010401d84e48ab732c456f8b6502c2125c5288097002a01640b68db91e9a156c6574e859d0a398475e86370d5e212c91591b7004e05d29cac5d309c24e4e26d9391808e12029c7c5f90aee4b746568a510a2232bc2648db909c2136c053804701a94e3626d84e5099a4e2e02180d4a713189c9c3c4cf0d76140a9c1c6bb0c4d4e06348862b0cda4dfe354937d905220f29afc01b02d5200625388010a9d4a7640284f290131ebc40485e2a3c7125c1064c81a5c21d725edd2610e991c7640992610e95137626684dc8ab7037464041918322478a24bc55b0e3a14342ff871d0a1a156c94d8cb526be2b7c2d2855b03f22f6c0bc8b650e3a143424b8161253a06622adc55f06a24df465a8cb30e3a143456f937f195a143c65784c927022d949c184e1023a156a9c2c179036e074a9c1c5dd0296052405d80d701da2f6c0bc81b703a61eb492c815f038d4e0638e8cb326fe32b42878caf09924df465a850d041203b42adc5070d82156a9bfc55f06a21c7428686890db54df638e850d0abe4dee343937986a21b6a9bbd25503a54dd62d392d6a6e7054c0f35371831200929b7c67310061e74960c55303321bb42b692c0a637176c98d536d8992140a314d1b70c520cfa9b5c5c309dd4da60c4815aa6cf200425152a98cbe094a938d22b236d324639e87608e3b2b7c93883d11969125e56f8179036e179c2d285410bbe05841e28c9126c632b495493050f5a1ed433993150aa6125c38e8570a553101495492fd196d4d9638a875ea6c716bc2fc529d836e1e6407c929c993f2b7c5b28c9f196549ce9398198a6c304940458866a6bf4d746585241848a49029aec5a70bf14d6e2d48bc2a6b31a741565357809a191c91a53558d824d0e39e875ca67b0a0c1d64eb78e7a3ada995c5dd26a149c6938932b0a6a32ca995cb6515be327e2ee8c9ea4e32d94938933d0b561774995533da4e216ac98d932b8bf232ca98dcb6515be327e9a8882d24b24c2c64f52c1a6861292956c5b50d1613042c48732a53b07546408421193d49c629b927119664a6e2d885f8a4e32d9456f8cb102c2166493880bb10c206e464f527196ca2b7c0b085990bbe4d444168673262a119c2725231a4c21d72904c4870975157e2af8b64a3e700f4020855ca3df017c2c751e788f64a928f1c18b0049477e33a91de8bc7178c99e51bb8b5a4caa75bd31b255930ee2ef929c813f179c04f48758bbe4a6a433c5ef23e5218e2a091e690c317848f1485f8b3e49c242ec64d2461030e16380c290b317ac8f748578a4630ea284c5eb0a1121562f092c0807318ec01c4237843a08da429c62b1ca9212610e8eb6908b084c8dd48358c6a11ba12bc26104ad1fce13492088557086c15541d78bce075a11dc213047508fe109823e8487084c121423d842608f2151c21505450a9610a82a48543085415042a7842a0a9a235c45f08d511a622f846889df) (ReplayFast.packedGroup 6 0x2fa2a08c427083610a4605540f883a4182a06c6f11a7516962ce85a4a80f1d9c6b345a58b2e169459346578cae19542c754058bb6154a58ec5930b32165458e53ff9652167c6ce53d78c8a1bfa9cac63d0ea14e4607681e6a68317bc2f6843ea55f149c2ff517d9fce15348be5289867248ee91d87daa4cb3b0c728810b1ea929362ee81b7277e0b3c0e344838126499201ac497090600d45718a4d040607ec52b8bdf036e05e496e8cbb0b4601bc1db8c9725d233340af81990f3203e4982842d190d29365718cc9149a2f7c0fb8a5725124ba466693ff0bba1c349468cbb10aa20b492c9416a5130edc64b4a4d99922b8c1db8c9725d233342ee815f194a10941fa809e806b120c24b803503f6293455e81b725ba2b842ca8c3715ce1bc49eb5241a5ba14cc9ca874ca3d3119c8ec4a53a4b2072a526c497006a07ec1018483149a30dc52983d117c5294e96e85992482507c3788a5323d149060bc92e90b32058452e8cbf00de06643cc80f9280929360fd8203248230dc9c88a4d0dda1c840b085df193610ac957809ea48307ec1019241272205842ef941125121bb43788c9b19a632a439e841d0e960fb404f524183f61c6c2d8942d28364a2437688130e5e4b4c33e895b12ba4b128f4d36d2681294e2cc81610bbe05e49448a5324e529360b085df0b32154c40880f92512470452640358906125c4a18035115a22bc8f483ed15ba06e461d86ed0de24b1c57351e992862b948f48adb25d22ba42ef87510dda49040fb89ff02ca154c339882d10aa1d9c570928f15cd49063a886ed128650328f4c5df23d22ba492083ed15ba06e498c8165273b07249ccc7a70fd949068f48ae90ea21bb4920536d869e0ea2920c5df02ca154c40887e726322b728f4c8af115a501c573929f07da2b740dc92f697bb4fc48f48c2a8edf49f49f840359286120c24b80350ede2f74920932187a2333a920c1611286177c92086ed26d949064a98955258d2f764a18bdd0ece17940b085df0a8232a40dc873b26161e7c3d19259103a49e441684c702eb4c542fa84670a1a136a0b7c175001a05ba5eec70d251a2f740bb932103ee10bc1d583cd07520d3c34392410e5e48943c3800d012e0a62990c20706a60f34990536f80da294a5eec70d02c2177c5ee842f031e0eac1e683a9069e1a1c39786ed0f0e49cc035829897bb1c3494681610bbe081c1a98c2f0dda4d049398bdd00e64c861d48687195d30be397868727bd1dbe3b783b719311dbe24b876f185d4a763b38a5a985f1d9ca09476f82c2177c3b781f7185e05ec990936f27321bb42a988190f524c2c6474c2f82c2177c94e936f27321bb42a992730ce601b441683a90bea0d3c3438c2ea7331cbc34286750cfa25244a392c4a53b0edc526476f840e0d4c3b786ed268232561db8bd68edf1cbc34386750cfa0ea41e0893d127e4b1201ac48302c2250c2ef8497006a1dbc9748cd119a632540fb8a5d0de2154c339882d0bea21542868513197e331c26491dd23b213840779398992b081c5f283530de24d023b7c76f19320f14667476f82c2177c3b7942b273a15b40bd8c9d0e7a10cc3b08c7d14a21ac436086ed192a154c28980dd253a20429cec5df02c250aca11855324e62064339806d0f5220b41d4940f0bea0d3c219810d273a115aa11c6ed14a2508aa15c1f728211dbe10383530ede4e465f18789878a2f5a3b7d3410dda2944a074035892e120c4a181610bbe1c6ca17939125d21c349468cbf26de29740fb8353285a05e49a0876f0dda21c439787890d0e00d4a15542f92aa254ca038cd0a723125ca17881b272150be24b848312861c6c0b0820701fa0d4c990942d26821dbc37688710e5e1e243438685075200d40cc80730782324a01ac1b70bbe1e643cd80f924b219cc0e981c7262a028401a80bea85b2f9447e88ff280d50aea1583a8a6df01bc42a851526dd50ae0398198a85316d434284baa84f19641295341836e05842ef855310ea20441f680f92682115aa12c5370289507e2cc816102f2509494486ed284232a496e938f197a507c3d75425836e16640b085df14b650843768553102203e4982842d1495508e3788cd2a84316c4491528982f206dc2cc81610bbe49cc2a98811103203e43d4928903a5507e3ce8920a83b20743cf526f83aa49bc2a9541b8406296c9f58a5ca83349640e45417a6163292003c7ff000d505602280d4a8270edc64d5411949a0f1452d540f99a60f1464e536d8aa620643d4936ca81b2af40db93d798760fd456e5391876e32729b6d30b194d206e21992968907125c40d81fb166a2a9c5b592dd16ce30dc5b783c516c24ba45b8870316c616642a081790bce1cec9c784250f5e49743be886d090612143ab8b690d624b06293936c9d0b3a14279481b892e2db4a0492e916e2206c3b38b6e903750245b68b6b0bb62a9c4a1870d251a2d9c40d93d70a2a01bc42a882d105e19cc401879d02c64b0240dd40925d22dc45538b6b16da2d8c39d870d251a17842ed8541128607440dd938f040e1eb407c8353103620ac26393f10a1a32bc26d84e10cfa4e42a05c3b916dd502655383b716c1501e948929708a21d42a00d40115d150169748cab03764c142108c8ca50f0664943940386d20f9a9b7c82d26de20baa00c76715cd4ffe3b38ccaa7fb1d9c65553fb9916)))) (q (q (ReplayFast.packedGroup 6 0x52fc00f94829113257c4c8832d04062222a5ac1fd040229cc1968cde94a751e41f6929725d2294c6a08d211a761694a0681b91875294e39e87610802503c36092950e1e0894a3c949f08aa0fb494b92e903f6080c3a486ed296a177ca5e8d231a7233845298bfea97b0594a2281b90b2e4baaa5accdd065a29c2a4fc73d25d2110449f8c99127a4a141009481006951e620083ed252a1c3c39e876125d251e42ce949f16c2323c49f893d037240baa4fd4790b3a0fb439e876125d222d41968b73017a17743608cdb19aa144c0dc85f523c347840e548b5844a4ba445a8a1703fa0f4455548b58b3a0fb494a870f0e7a1d8497488b5111629b444492850372520497b8a70916b089420083ed252a4ba40fe81f7288a22d4a4f544587a22bda45ac73d0ec2503c2ce946d03720a7445a94b5288a1084898836706d60f448538c3b29822bf2a5ac3d1116d22d61e888b4a88b2afc35c9445297e2feaa3cc22508aa10041f6873d0ec24a5c9748b8f1936348c2ee86c11a723384a07832d14a629d40fb8bfea21349649cf4a53853a06e421080df03ae448c8a487ad05a6294a112c22525d21cf43b08401221251e4a5e94a7079e503c62694b51879531e4c08983250952e614e94b8a98b42cc87982bb2189530e78290f305a643128e8d2290d3a47442ec54c18af20864a3992350c1a1844a5fc73d29024b82a5ec3b9044952ee1608fa8a8f3100497494792976529c1d454bb876a323aa55c269212951e6112840125d24a542bc92d70e7a1d848848359193216745b081b9127a24fc1f6870f205f4a14a4092f7192d08968848401252e4ba41128ca906b2326a112d29725d24a542bc858d0802442496b94972956089422d9297136226bc39e876125d24a542c681ed27661b04a3c834f06a61b2c3668d5f0e92318454185130c8a40ba112c359044952e619590a0844b348c11282a919c252d614e836706d60da4807904b283e3e6aa55d2e9252e442494a857925ae525c200944b296a52aaa5bcb9b06b22e3aa55c3ed289652dca558b01171e0da42ee809ea9570da4a5554b7a8960e44a598d22a96b0fb42c6857908b606c40d6815d007a52ac69194af296252ce2108ce0a9630d9c80b54af851608baa55c359173617740db93bf0f3e03e49288ceea897512c5ff54979ad20d646a0510988021cf43b09109281f1a749a35109a5d2100494b9109281e525c1d483b51935525e974946d281e419c81d82c1058e404c3ba8ee4a81f116c88492950af24ba4a3684010b1a1cf43b09297069a52ac0d881ad011a020c1459497295e503c0b994b1135e2654a188978a81f006ca2680d52966503c89b90a305b23c2aa59cd2319de30242139060a96315fc2bc873d0bda52a43a486fd0ab24b8434d84e2a95f26c44cb943112f5525e4ac8957292e51341128024a95752aca09d41315cd52aea5594ad95e62c04a188b0ca9570edc6918ce1053a40eaa50d4a12956456c15a90cea9570aec16090b4a947006c0b954a1a26e447c16690a2a2134a5438992e9294e0934a5094a7252a15e4974946d0802163439e876108b606c40d694ab007a08bc36594a322121c948c8510985820ea413982592211528e39290cca9434ba422d946d08021cf43b094a1294652ae39286cb2269528697494a0a90715e4a47949325c20064a4154a9a37e131406a54a7869e116aa52d4a129470f441dc8adb053a2bdaa50c3b9293f0f44575540f853a2fcca078ce0a93b4a940b9549ba936434c1c18fb2a9370e041bf8ff0a3271c9439091929e531c947945495a92a3bdc15a8f16a933165c97b54979952326ca078be2a92b0afc15c90b4a927008401192e0a923010c0b9548f801e00449705489a9123c2ca46cf1729170aec7955489a90e0ae4163915aa90f447ca42c2d3226d4ece32f93b2839f329c05e8a80838b07142df81cea90705ac01284610ab9520637e8748a8ff13c4a3ec5bb0be951ee045814aa8f351e43b087630e264ac2a3cc6b90d7a4b849589434a8ef1b6c27d86d2a8eb01242b15473809201342ae5471a66a1b5aa37c52f0db517063d892d90f5e179c06d84850efa17042775469a54a51a4955546d86ba1ba4373875ea8d74aac952815528d3012c0b554678d12130a0c6c58b031a14142688024a8cb0c041879048a06b0c1c81a44c58086011c2ae40e5a89a0394a2681ed03d606342625463a5c21d8aa30c08b01020092a2fc0a701e91b6629186c10db1517641387bea8b7174c26d545989b6174c3a45457891e03ac2825455859a429aa29c7671571514630e86fea89f4cb41f3544d837a06240f4544b86b23022a24c53d02954da60de9368a88f057c1fa8fa0a88b177c61588190f524c2c1e28bf6a8870b2c16c8fe2a88319b403b943f8f06210a938c33f0c6e49c43ee543d8ece358aa1dc1bd0bb150e63b38d3ea6e306349b85437a5ae15e42bd92b2a86b10cc3af5433836e4c122b8c7ef0ae13a1674281da8f1748ac3c5543188360a74898542f99da1d9c678471fa25a1c7c8945423a84650c4a17912105aa3c22a18c2b505960b24786542f857a0afc78c5423a84642dc77a82c32141508ea118ef3059e4292a16c2b5059a0b248a2542b857a0b048b4542385720adc77c541f8092506e3229234a82f505c216842317ed505e5f3842519a95046a08841f0856) (ReplayFast.packedGroup 6 0x54b63b38d20aa572894a94ca270ece288aa93cba5174e1d9c5d45525841604bc0d7552381b636faa89c5ed0bde544ca9194e71b87370c60b5523aa2617b42f78bf91a5e54862128d18818718d4061551f8d260a8aa8eccf919fa1d9c67d551b8cbe0932a8cc42d1aa133d667a80db14c5472e27491ca9c2300f404c4e038cb2543a6f6cded04d609641388e109bdb380c12a8df504be09dc6f68e271b49384612a8e031c22389c6d34e4380ba093a717c05d0495389e02e8dc98cb2093a6e2c101067d0c8e3b38b58861b37246e2830d064537166e28e269b933724721830b1c5d545e2cd8d70aa2717bca8995158832104c2068bf6aa2717b42f795131a4a102c60055138bda17bc2038411181554462f485ef0415543e12780190c4d54365ac876b16b9542e2128c6caa1310345e954e78856107c6014e138bda17bc21e4dc3883a3542191c323063e370ca738e109b8b0c3c1848dc529ce384aa83c6c70da5541632f824e84830154120550380b203eaa80c697054553fe02b832129f92f1661f8c4b084a2f12a7ec651047d53ee3b38a68a9f302c48eb54f7836e17740e354f5841604f427054f390564fc62c993f0a9e3172c3a654ef8ed62f3aa76c8270f9153ae31986a6a9d3197c31c54e78bd617bc058806101f553962dc87349c530dec1bf90e09c07380c71482731be9380e13582791c05538e1cf835ca9c300b48db47bb8c6e1eeca6fc033236d5376183833b248e08fa301c6030c0e1aa2a6dc07729b31ffc3c252bb8b6607fc95d54d78b1a1d743af865f0746094aa6ac6e306c53fae1bf836921693ee67dc8feb06fe432a7dcc36706d23ee2a69c37f06d2433aa68c5ab0df24a92a67c6bf091a140aa66c4c90a3a532e23d84daa99312d431f8041090102be0a980af0049531e2b2856d0bea49f40ea54c1831e10bc0fb81eca97f16b40448169035552f678c90b705b245a2a5bd347056202ac17d42258e7a08943a654b5a96a42741328e86a96b09641388e92a967003c00e80d4a957190c3a84e8d9d1a09bc131827b1cf13a36a55827504ba3a32a55d4ab1cf952b601e809a9e4b52b4792912f05aa3c2a792c2bd057e3c92a56d0a3218e0b0c77b4889a95a222478682c11df122261638888a95b3cd486e82bf22895296a5282c305aa42baa52cf13057a3c02a4fc3df214107760ee80af01e1525ea4b949f22920b0c79d549f858a0b6c7875497a33a44f41638f2ea91307042ec548583420252a41c62b0d494e862c993a0a8f31e5c41b546d83e607a23b7c5930edd51161fa8c3aa81b0ffc47050f78a3617e2529c20125ad222616c90a48e4f01141174225a52e1004393888914a62e24a228225281a0d640fe8a83065a33ba5c4c3591951294e444872708024a5c5298b89076e2b9a5c4ca53288a2224393822508aa4ba4a368401252a15fc39e8761252e17b4a3c8395291207dca0790f7171246fca4150f78b1a43dc9d981ef037e520ca428f0aa907035402294a0a8f315fc39e85ed292e0aec8c44a53a88a2224393822525d251b420092950afe16342bc873d0ec24a5c2f681f303fa080452994831712525ca3c940f1e15525e8e89130a90732a45b78be314b6333c1da81b902fe10742ee83a91e4e042c69b8ea50b36024c65e544591121c9c112845525d251b42009297288a32a41db835915ce455c0f9841d17c551164448727044a100439e8761252e4ba4a2281f3281e5034a369297076e52b2a22c8890e4e089422a92e928da100494a857f0b1a15e439e92970bda51148ab948329130edc586841d1591520e0fe8a531e2e51e6a25841d168e02f451a544b973602f4541544591121c9c11283ed252e4ba4a5b8391289606dc9a987ad24b2511410094970bba0da49df54458e4e4a5c444940d86b244a61db8b0ca24f1a741574d378202043c5eed3af03a52e2615d82b91e55294e8df80d50076010c0d748b585a64522444c3b90e4f089422a840107da4a542bf873d0ec24a5c97485ed1112294c45a820103f6080c8e88b890e4e5112555d1bf27151c9e94b8b8907a21c9c3908aab07a228042bf85790e7a17b40dc8c3b017a2bf4a5494a51e112e265c78d2316022ffc53a81b902be02f40e2879f01f252cc98248b594a62224112845525d251b420083ed252a15fc39e8761252e17b445a8b8f1a82348c0dc8b891a7a4744670829d223e0d9ca6090a09713164c0b28c3525d522d65298889044a1154974946d08021cf43b09295116a34dc69048b5a5d2294c94a870f0e7a1d842ce8b89116a2e14a6386c12902347468f851317b934de1f6857f0e7a17b45c681b91a6e4744a40912719be0a741b4911ea24f337c14e911f1f920d9c3e590a0a05f45cc1ef915e9a6f503469d859718752e265298889044a1154974946d08024a542bf85790e7a1d8445a8d3716e61b0414e8b89281e144c39291270d9244a269bc0fd0b3a0fb439e85ed0372177405e81cb0f46496493c882d185617d42898d3729524744a448f0907be3c6a69bc6c11a6d294e974840107da4a54387873d0ec24a5c64d8b61191e24fc49e81b914a632642ce902e94a7100497492971936089410083d115b52226a3c822508024a54387873d0ec24ba4a4f8889171a2dcc101832d142d222639e8761252a1c3c200822528f2527c97486b9296a2224529873d2902)) (q (ReplayFast.packedGroup 6 0x12c1f2564785b24162b15c4112c5559163238480ac871fc43e45641830e10ea28fc0d10a3d58fe024822e809f16dc0b4804eac7b087c10d83b0aa2b1064a8a563b8a6e1b5ab1cc0f923ed58de02495d8ac6b02ec0e64cfd884233f2b19c42d19e558c629b84e4ac5f10f41d5562d86660462b15c41519a958a623d85628a3f132428f84e0ac4f06ec9dd5625817a072a027c47923e61314a39804eac47057497d46018b661802b10d1cd05e9128e251882e89f313e42c7561f8a7a1b6a19bcb4d066e2852a90c42b2a41587638b933eac3747cc0d756198e7a585e21b875eac2b0dac1f356138afe1d72b08c5a72555122e231848aa55f1e4408c45f78d82149c95785f70bf1583e38a875cac1b1c5cb05c247075901a6034802481d71bf495540698322091404080eb091e01a2b04d6091a9a10646b55609881610946c45607808a5762ae5c2192b9558169278250ac07186431187192989580614595e4abff060401255fd80b203c2afdc3af074e1c44748544981225122afcc0a701e157de9c68c56816f02dc15855f5a4521762af9d5f3084a10746a155f39ad610ac69055f18af215ec1d644f789ee1762af7c34908b957b62bc857b075557ae30e82b0aa5f54bc212842b14d957a602c8094abcf10c49b255e58c8a0bb4a9255e39f52065c73a55e1874e0ebc0c58e90abbf05e49ed55dd8aea17629dac6ed2741039e07393b4904349e441055db86a6116aaecc6450469575e3d69538abab5754212842d19d957566b584211a291b6636086d899030bcc3a094b68db3084436c85d3099e19fc640455f8abe0a62ae9c4212a7157469748a9aab9f0d2422b55cd8862115aae5c21d05e557261a78c3c8abf157c04b55c781b63582ae2c05d013151463069450ab870fccae0c29d07d106ae8f981aaaa2b10442058d24aa1f5454a878c0aab7f4304a0b912aab7b0ab43069234a98b118c2a2858ea36b53148da82cd056a45528dad179058244b28a9d177236a0aec8a9514f9e4615347675125a24a0b4c15c914ea24b45d41639124ab77183430a868cab7306040ad4b658af22d92adbc2170c8a1d22adaced71d960b3476755b3843e086c1d655b18afe151c74883ac916b0ae445a4c398aee30e2a87c40b2a1d56be02c803b013156b647688ef004901f646f88dd004901ee03d800100f956ae0c39378920b240c4828024ab5310342038b908a5314a430085770af61414ad3c5d503cd543e203840d1801539e10d950e9c07086c70147bb85b21eeaa42c41329cd50ae01e9484a743176c9d04e29870638a2a0bc2b528554ffe2d293fea823505c3a99410a77f17749df559f8bda567a1f2c64307c94cde1429336a8db060ca3654d780ca535aa57c03f295d4e5e05882a890af063c9cb42118bda215a01cc21100714c160b1859f0bb6154c40880f926094e8e2c985db274556962d3855c94a716cc529543783f650da23bc5a908ed4fae9f591f8ab4708049ba47618e261c3c95892850ec139362a18e4c89db143c24284ecab4307c40c181b1102a4bbaacfc54508c616e4384858eab3b10742108960a1e743cc1be91af07024372879d0f306f246baacdc5850bb156662d392a4ab2f1c24a725577833a163a74fd49b06ce3efa749c5d70e993a3629e957684af3a3474f8257213a09b474944c188c2118c2db84c0ab2b0d3c3438296ab2710041a3845cab231a24369558f8022007c06a958d8a6e55e2ac5c34f08b956260bf8992ab0f088444482d7294956163d481ccab07165461d5581a96e0bca937c5df24dd55fe2f6854508c6559638a9564a77710949dd557d8a3a55e2abdc50d2af3118423284daaaef118423180910b6e12f2abac52b27dd55ceab9876d0ed627daab9c9c90ece2732ab8c46108ca138a9f7c46508c64fba74fce8d1d3e42fc12d9100a85311842319428aadf176c8f093f0aadb0a34a9f556b8b561572ab4c5790ab9559e2dc854508c61c34ab2c1870b1d558e0c19282aac30fd40dc81c8aabf10cc11247a18f424caaaaec16302be23ba8bec37d06d645f23b7c76f03a949be0b281b724dd55661fd9558aab71184a68555982ca177c8e355578b724b4aaaac2250866554e39e85ed291311942a28023003e5222424c0ab1091482607384d10a091716291920887cb156424043e387ca17141f1508b8cf6422a43ac59910e91a6632986990c4d2956aa98c8501b22952aa9c0df01b6292aaa8c0b126b1553e93e81d6aa8f10ac2128c8e9c5b551caa782c905ae38b2aa7cdf505a2381aaa6c9cd138a1d9c4e455459b0a36043b38d82aa5f2a1420e8a76a9bb35446a68e1b8ece353a6f4c009001603ea6dec2a9268e002caa24db5aa5e36d46d982d71b7937966f28de905ae375a70bce1b1c2e0b0471f4e1b857a0b5c70d47f380ae5372109c2130fe54cde0989336a8bb5174335554b843a0ab430f8024aa931dac4f055479c7e388c1668dfcaa8b1834119554381560aa2aa0cb310ed62cb2a9fc6412a4b01141194e418bd2161c2f785752a4a06b26dbce010b0616142c385751c8236daa9ec12b01ed54ee3b58c76aa7306ec98255358c8254d2a9bc1a1041154d6147803f046554bea9782d905aa38faa99c823107554c603b87830f7954be6fe82db1c0d390616c8e409bb3375c12c8dd89b4f54bc6fa82711b4d54be13b826b1b49) (q (ReplayFast.packedGroup 6 0xee40ea8a990f5a5c44972931915355c4e53883b7140d57060dc83f72b81290e1da8a42ae1f5c3c54b889b11321dac3b68a9b2cc62a62b87d71314625c3c64f5713ae2629c461b83b915315c4e61b8a990ed24ccc54d406780ce093ab88d557113622649485687830a02148f552418a661d343a892410ba65a1ab87c44103a24c3c10244a38b36121428784a30be95c3606580d30049596e1f8965a8ec71c243b1570b8cb218e2b84d7091f420e0c83b570986f60df47d64c7198e201cc0368a92ae0f18fc2405705893611aa8c1cf4f202e0c5c80750e189d2145a1ecd03520da0f641ef903ca06b0f641ee903e871712d49b143898712416c81a8f6087130e241878321204d0e267aa83091ea10e1e06a80a903cd0dc66b985111af50dbe009800b01310db61b7838b23060e1c1b68ff086df0dc41b790e106ee431a1b7c36f0712434a1b8cfb31f6a0dc47df518387163f9c1ba8ff687170e2c1c2837323055296009800b0129222644494a505b60b1477947cf814a487c071c0e30f1e1f3ab81c7c90fa25c0611f800505451d960c787652dff175c0f756fd8832027ab7dc6c125c248c29b1c63f0d1914ee29d9362891716dc2458025010a12f2b7cd39903995bde02c945eadeb060c0d895a12de704a4b78c1bd03cd1376217818f28da07cc0de96e52bf615e431c83ab0c2e3a42027c0910b6e11c49ad8531009e12f40b3848b019213729e8c1ad27a206a2b77c2c1239d5bb6267850aadd7005400d80f4ab0b561440c56e982a60702a3cc4010ea14dde0db937729ed2f760db859d0bba2f72884c59d0bba44249df4117a8f2045ab68c299052a017412956cdad9a5b42b73c62f093a01eca6cd4d908d54ace0f981830e124acab72c1b1035a016401e80aeadc700fcb70c64104695b7e9d6808f0f960a4ab6ec5490a8605ca0d5c5ad02d206aab6dd2ab2db31b8c1ae56ab830620540f38149037a4bba0edc1bb02fe10740ed5301a9024c043a454bd8c5e5af41094ef99856059440c87a90389252600580f4928f52f477c493b892e080401a87d58b4e4ada321cc892d56322a2e2c5c521a60de48c145c586ca0d9c870454f84460fcc80a43258af2162438687070e161c244a386850b8a148c397846108ce4e1c37686430c4e24f44ad876b092e1be44a795af23ba51bc2ed85930a9e1ac44a080d706520d3c408893b08360ea43ea82390649251e2c4894712924dac28e9386a6d71c2c383862724be4daab6bc6c127555b562818507091e03c2b69c057060e08fab68d01104f24072b67c3cd079e2b9aa5ed6cf297a0b241658f34a97b5b3c79082d529795b3e16b82d9059a3c6277cd6cf1df23bd416d94bc9df30b4477c56cfa1823c0416790dcad9b09ac1399056ad97493c65956c988820f2c8e156c78d3e4d1ab62c15f013d046628a81188ecb1c543b256c38e2a0ac434f875c8a5303b429456c18b16079ab5fc5132d2a15940ecc82b03b15af63e196bb8fee11aa760c00d00160b9476082acad7300a431596b7893a11aab5ac35b06ba005430b8252ad6716e40c3934523b61c349928923242e0a4471383acad6306e4a2256af8e124ee2ad5c1fd2b555ab63b68496ad571d9c1dc8c8d25d231f2b54c161013d5a9e0dd840b03ad5a964c296a3830e1c34ad956a18d0a4c92b4fc6b12b5d598e9488a50ab5f14bc34286d0aa2b36343b58d70a8ff359c3b58d4a83b307640eb85692cc5156e40280f90ab515963d8947f25b2159427951e78df616ac8f3550faa2a543a294c1f90a5150162c994049d4f0474ad740b78d4202da74ec39f1d3a3a9c15854a98a8652a22e0c5110b8106360c4818c9003165440053d98e2a4f62939c59924e5531e0379286a77710940dd80db0a264eeca6384eead3b1ac43ab56978b365a5aa01c3f328055a5e28a80db2d2d5a6e2d586f912455a66654938f19a553ce289969529e55a5e24284eead2b144c2b644f181be13c2b49c16327415a46342872e8bc7144c06d859b10aa121441584ef100a178a77cc2d31df15a3e385873498e3290c0378c70ad1b19043e5568ba83658a491a56898d0e0a62956c06b25595a1e32184daad0b006400f846301e214129b5c67d0e5d15b640280f901b607640eb856d26d519de1e883b915f112fe29e84bf0cfe19dc93056818cfe5a02b41c4211a315a0633b8626a48b1514922567f83420a5ab3eca871adf144c6b7567ba99a150c56f56798a2a143c5445677830e58bab3ac6110c461bfab39c08301d159c629784daacdf151c37f566d810a47b2b35c4c90a3a1382b34c68909754fd626493f4a60717ac981447d88fa1572b33d35b242e30a2b32c4d50bb151f63fb883c8ab7036c2ad53e1848e57822adc55b0ada13ca418c1bb27c1129603884a48b7f132428cc51927890466037811889df1ec407c92d9105651f427744f18eba1d7c358840528fe075c2df85c30bea20c427856638b7e17d2b30c71508621d8aa3fc7b101f24b64415947ea7c303649f0421189920842b2fc137026a1b6a964c581030a4b22246c48d0b1d597621381b726a51bae39e9481266a1bac94253a78af24e9ab2dc3f7092d59661fb81ccacaf05842a95655801e00840b556538e7a52043b0c7610ebd59461e883cf15a1593e006964d8c1e3a42636cc690ece31b2b25c2c120795926024817287cb) (ReplayFast.packedGroup 6 0x5d3e1638f9b20824114812849d2d72065c02a974d8ffe1e1403c54d984aa0acc76492111dde3bac722940304fe18d47768edf093a01540cb94d900f15cf6b9e8ee71dc20b14777574ba01e407c1629014a123412c16090909bb7376c1608de6ae93421c1609040a97752ec7cd5747a08a0b04846564bae8e0b5cb255747a08e0af483957458c9e5852ba1ce75058e39a2ba0d4ed0cdd5aeeb5d883cae7f423424e9086ae7b5cf482382c320e55cf616d82c720795ceeb9d8ee1056a3b72b9dc2cb0572403aa3ed47d0ce15ce6b9c82d3058e40e2b9cd04705724162908cee31dde0aec77051d5811e4752152c2a50c6e4844b77553baa7631ea9eec5b50e1a4f72b9bd21d0e5d5cd603080f4a8eb0134a3a573388021d3242bc8570bae4932b98c5df02c2102c1f8809eae5f4dc42c7572d869a023c0a044f3890a14442794c318b7230c2b95c16126295ca637c8748ae4f1be42d592d2ae4b108cae057238bbe595ab90c5df02c2071a345c68b2e2150762f285df0a8206e493a873b28395c7e07c8cb483ff07fc8fc460183fe1802b8ec7a703955c6606c9718ae3716e4ad05719885a075ab79c16528094bbe0c181f1102a5bcc97753b585a63aca194c50d2769046608c832908b95c5e2da932eae2b0604941571388461acc39d8756ae2316d4261570fae1e10842118bd2ae1f2f1c2168c62ae03163c25781b0adf3087c10d83a6ad6f18bcb5b56b38ca21a5c18a97008c0f1f0490c920d0c0e2112b56d143222a0c4c7c65615847e53b4335536d88e2136a4e6d59f1399325647f88fd192a125c9b68be30ed6598c5f2536dad5a32562ee859f192a0f442028be317b206e498583f50f3e1f9c1db8bd725d25a6c5f28bdf0e76585461d4c95992a0f349b64c958882065464a803508b53256b598be30df23252b59c767044a2f9264ac5ab12463252208c4110816348ab1cc367232d58ae00b801d01e955960c383af036206b4708c05d1c21505e0c181e6816702cc07a53c59dc603fc7355263a4c64f145fb840917cd4f16203840f17d14dce3ff878500e94b262f69564a3df06148f75263881658aa644cc892021335e16390a0991340e415f8ee2895b12b402f8492990b33945f5841d19ad320e1ef8311073633525eac187030610da27bc181259107960f284f68a5b3224296930f15b12d7e38693b88a5b14b46444a4b8a6a17e2296c52d12770f2424b452d832a327c220803526ba14b449d8c8b032a327c220803526ba14345af81fb17aa06dc10185b10a36292c03785a302f232149ed88090b82199c931452d8a5a320a49dcc9f26e6110449d537387a6125a996d6c7281e1d72943d287285a505c8905287a16e437415d90a4a4f716640bc96c506fa49ba362c6c519d92a6e92a8a928d8b4f146899287089e114c20286c519be10bc21896b317e2345457881bb0e762a6c1a08c89265a54e43d692e507ce49ec1b3941f20292a6e9e28d1308a61b1466f96b315e20f3462446c595364f1468992870df234343628d150e7610141a6834114ce32241f9927b02ba2dfc0dc85df259a02f4b7c4d07830606c4ad0812726e51b163628a67069a2a6e1da8c488d8b4f146898709076e2bc454d843317e205fc0dd9287080a25dc4ba86f30e7a4ea435886c5076a341c6248c7114fe3402a9ec36b0702431aa01c28d04614f161e7834f18914cb61fb8b7ea50f113c3a8527b88a649ec57881a923b62d9466f94e5076a0a44624527b889e114c20283cd076e312466f8341085e10c46448bf11a2a33b41f9873b03764e3c7d087ad25ca500a742c6bb278931c6242851101b63a1254dd4e50c7a555a54bc5692c721e7a549c5df24f52a2e0fa860094ff16e49ee4a6587f617748e3429f83c654f2121c005053e090a52bc2eb295d290e31b82d929bd28c638683aa9443476c9a2803d02e5281e21095d3265a570244cc1fb23f1202e4058a430e1a5c3c5458a7f14ca2264518818f085e28841d595d1140e05bc0af955f2bae2a6c52b8423053a3f3c9a3939706c207ba44cca651486202c53f88992e21226e0b981ae91335c3c545843115361cec21081bb251e2a4c44d8899152e295c20087510dee5c4c50381790b4654e43d687af25ca1e74943806b18e256541238bdaae271d4437b870d11362264a72867517b52a5eb878a8b08622a6c39d842103761c3444d889907e6570c3f687a724ba54e45038a5325c6539454b86f70cea288493085dd039205749f491daae23299453f842103765c3c545880b14864ba454d873b2ba2281caeb8a572b861fb492e9538abaf1004ae755d18e1a2a660c392e329ca4ee41d783ab0cea093c00a92249487202c54c95d1152e29fc5218a312e1e2a2c52992e9140e2a6c21295d710162a64ae88a972e1e2a2c9748a9b148628c453f842503764b94b878a8b25d22a6c39d8a652b86295c2009240aba35c3c54587672ba1290eb878a8b2e22290c54b5711ae1e2a2c538c1fb193d202eb878a8b2e265c54518880b153229c45298a9694e35c3c5458a43aabe1d9c54d480b94fe2884b8997151462060cb878a8b03e629c41ac97110b724a0c0d88a9b240600f439d841f0e0a4c640b992e5037a513443481e70eae1ac4521844f2e1e2a2c2008a57272e202c3e594a094875c3c545958b14855c565388a7f083a05fc0dd97131442))))) (q (q (q (ReplayFast.packedGroup 6 0xacc01582bb20220b1c76e8037097200ec098846729b500de1488ddc804f11b4233802b058e0aec3c082b3004e125424e8499029e1a946ea8dd720223b74732803700860354009801b012e06943fc949c8d4b0124a0f86a51dc639ac82a813301aa004c00d809702e6069495246a5a83e012452b8e45006e11ae06a801b08d305cc0b583c58b5a4a920a7c027093a11b401582bb0f02053c7cb8e5714ae3e720a7c78100560b1c0a78edd004e1274732803b09320aec80880371bae375423682b30ff20e861c19022829f009c24e846d00560aec0a7838320ba295c73b4037826204e4738402788da00ac16382bb0f020e8401390110eea3b8a013c3a108da00ac01382c7056600dc3ba822f14ae085c0048e450c16093c7348ede806f119c16382b30eea00dc2728ee9089e14dc1aa403786220c6418b8edf1de253a4761402780561e0433383a1058e3b7401b900d078a3d3c01380fd0262399401780532d6e1ffc3c2827d00ed009e159846d0cce0e843c0802b058e3b7401b900d078a18d434983550882113c80b91830e4a009c06a8013049e192c32f8669204220ec411885c804f002401380430076092c2358f971cca0e3c3fd819704fa1f941eb43c5814e048403080f529d2147436840378f02193c01b84691cca09a41e24469806e1e0401582c71dba04c41638edd0076193c1598267209648349e58f4e806f193c3c0802b058e3b7431a82b3004e00bc01b8e651f2e04c406a93cb00363d3c1338468874318d401582c70f020acc12a83a1004e00bc01b86a51cce193c3b98edd1cca3e5c09880d52796006c7a78469a41a1f0c3fb84690a9605ca3b9c6a51cce193c12a8635058e0aec159828b2836409473b920d0e465d02352c2550c6a0b1c15d82b3202239aca0d8281208a417481387230c9e5d0490643a180560b1c15d87810566410432786a520223b8c81380450502506c82e838306d648cc7ce904d0c1e05548dc83a102e605ac2d681b08d4b4104327802b058e1e0415990870d4a09fc76f8045283640dc1c1836b24663e64814860f02aa46e40b9816b0b5a4f1a352c78100560aec34982c720821a943278e6700a6029412a8635042a3b74235845f0fea1ffc3b98785029a01e40ca81971d723e5a352c64d0c9e18d4a5e8e6729b23b747a7900d20420484030945f09f6406c3529704a9b3193c159827f1dbe19bc7a854bd8c9e0acc8088ee31eaa409c10c8045014e0184a0d905d07060dac9198f9d209a18440aa80249ccf421c733827f1cc9421e142828b2019412e31a96bca08b0acc8088ee31eaa00fcaf1504184aa18d4b5d866ca04b0acc7328e6b1c8a3944337c0450f710f161e2883d0fee5ada1e2c0550c6a19bcb5b87f50ffe1f043c283c5048111b631a802b05760b143c0974b209e11b412a828b051a09fc73690712056403e017849d00aa193cb5b87f50ffa1ffc3e088430f0a090433783c5878a01e2734c49d005e52f2236c78108da5d2a015c781201e0acc015814f209608bc024908688db0acc393973c80571e04807814f0ea20954a6c90410c6a00ac24a8781201e0acc236814f2806295c13f904b208a39a481287230c9e5912236c781201e536482086350056125412a82b32e724844022941b209648cc32090450e4619c441e87f708da3e6c6d58e69012630a40b7446d806e11b2a6cc781201e40e6159935680571e0480782b300564d5c820402b8f02403c81c802b29b2095414690450c5609fc812864f1cd212740a7904b0e465916337883d0fee36aaa6cc781201e0accb1f8781201e0acc116904b210f0e0c7cd402b8f02403c15997392422011411782b30f02403cb9c9211008a506c82590391cd2095401587cb0c82191c8229041093a36ac3fe88430e4619c26d5c02f2d6d00ae1598781201e5ce49088045207239a47cd802b20825a2cb22402b805609541598781201e5ce490880451b561ffc3c28197210e127482291eb8c8248ca6d5c02b05661e04807973924220114a0d904b0c6611b424e8dab208940e63c0900f056600fca9a90450c5647acb9c90392422506c82594d904aa0a04812864f0e4619ac41d87c12da63d4caf1c11d2795536615994bb807e08ba8f5c781201e0acca5744b5852212d41b75091802603526eec1311bb700ec1b780d48f031e041bf94ba8ff303543a391be8f030b34160903905b23b843c08e69026200ec6ee8ddb2c960acc06a93cb003602a40b9816b0b5a06748df81e70ff213643a392a48ff30b0416c8ee10f0239a401d82b3059a40e4098964b01aa376c6ee91bf27963d4c266863709b64db42ac836f2122095414882852e8e4094391864f00ae5854190831d209240fc227875908791e0616082d91dc20b3481c863704420acc035802d23d61e04138837f1f36010c3fc904309365364a6dc0d5099a136a3fcc0430272035400d817302d616b40d892a5030e53541b3903a8d4b1fe435254d981fa048409c8f532086014ca6d9704a3d70b0416c8ee100d60dfc7cd91eb070242428f5c0470ab20f940b9816f030247aa3dcc0a70f71421e03c807b00a603f49e58f528f035d2480c414f856608b4a0f8645283648cc12a8027009a00fca6c97392e86500c13f974f208e3ea4843973f211a578c81982150146117c327805500f21e043e087730482053c1c7835f20cd) (ReplayFast.packedGroup 6 0x8543b18c9715b6167c5b08c8f15c25ac228bd58b27bd046610a81190a2e2a6c59a4517888210bc0c78517006a513422d81ed2bf601843ca834f049d1e5630b87171d220eaa28bc42f01c65a6c3c2880f11fa1e5428b48fd86a607dc22d47958bba5a6c5e187a10c861d9c52d85151979190e52e8515197d085608c8c9917c22b9410a969b264108565b68ae502be10bc0718cd1088200d40b78ca70a5a108c7d14119823232645b682152d362b9466480e319a2329c21283f50a7d08569908ae48233038c321821502323334b4d80e315d20f446694119842a1d9c08c8ca901c61e149c787ad24b24fdc2ee930a82331104b4d928f006a2b8c65d8ca503764e3c3d687b124b21e5447e92ed190e202c06c811891fb0fb45b585dd2611085607188fd0f0a08549fd87510dda145c2ed859301c6574c3d686732cae203a10ac5db07da4fdc10a81b7039221d43cf872101f25a6247ec8fd07da27fc10a8ad9280a2b863768c2e95b3204440c80f90f524efc5b8938f16c527fe2c98ae915ba2a9c39d81bb084a2a4cb58879f06d61f9c0d948fda51e11042a580350bb64bb4ac5875107521bb447e8ad915ba2b844ff93ed106123f62ed817926de058c939464381c61fd449e893f0ec6190c64b47638b561be4989464395b63274647938f0f5a19ccaa3859f0bb62d84b54911b2cad038e77480e30bb6190c24b92e92abe08942028763253e0fb4a048a9b2d5223f456d4a9b992a2af247ec1b715364d4a3b1c643092e557c974873d01c63ba43b188fd1936323c5eb8b610376164c3a683ed25ed23f632184971dd223f40714c3183fa4bb247eca510ec6089420285930dda23f40bf926f281523f6aaf83b917c51d8e11284052abe4ba4384955729ca1bb477696d918623d3c47e88ff0ec53d3e2c9817f24dd30c649e893f18613bc637696b09ddb236446b9290842b152c10a49578dda2942321c441263d038e77480e314a2190c665876d092e4ba442fc3b9192d190e98f86431dd2217c5b792e907722d8242fd2e92db21bd437e89571dda217c94f4eed877224f242fc22508a2113c1f685ed2abe1cf4a4485dd25d21bd437e928528e24d0c28685790b1a0ee46478bd710be44249368ada971317740db93af24a1255e2f6955f0e7a5224112840525d2255c64d8be3253e4a145c481b702fe49442278451268641a43d7904d0e020c243f1839c81c71c24071925312a2253cb314ee99dd2333c0708eeba5d24c7a774c95512a6598a76fc1fd26f13b0e35c86a29cef023c105467f8cfe1b6a3b1c63d0ec610cc5eb86871ce30ed41d441938032008c0c994c49cdf074c41585690be914c629884e08ec71c243b193e70ebd399e02187cc9bbb43f47bc831322412f965a58b6c94af1a14a37471da9a21be4a55871c90bb25743b38958906b0934a8d87132685203e9fb8b6c8fff49749c647fb83da07ac2c685d7286911be23789568a331ac428c47f5893232623e3c3f525ed1f0e98c81b907ea1e3e3f687a715251e16a008ae48f03185c346477384022db2352c22d0ea119b65f2876717c114fe2ef96a88a2f4ff4654449999361d9c64e446f92a61d9c4ad446da6ea14fc9ae421582c6057c5b540e38df24ad2070c3b9193101d6029849d00ee00aea1f8670804f0c4c02b920d01c21e3c3e340078f0200ac16380751dba001c80c82bb20225d2c159846d004e011c6eb8dd5237e0d4c06a4027889e405c10a873f06a6136480d80470f723d3c230869301aa009c00d801d203a3a4431f84b50d32404c732902107be014c08380e288db1e0403a974b06df0acc20142a78e46127c13e867081c7029418d84e901c60a9a10ac7470e42408a013c62b008e375c6ea87b901aa3d3c009801b003a02a48df80271cca11ac733821506de408424a864d063619a4a9991ca88d7193c13380570626585210ace672a0a4032013c62b08c2375c6ea849f04fa041c0138671201a210c3c1880f00f6438428b8195032e40842738f970cbe47c40b686c708f64ac203ac00700560b1c15d80752072414c775821521060acc022941b211204e422f83831f49117e022941b08d5085615982bb20a60b1c775956d210a0114a0d90890c661ee43ba8a571eb609fc737902d093e009a03ac00700560b14159973d20de191c91940378c9a19b441d87c1062a084a013c64f04d219b4a76920c800f00dc013846d00560aec3c08499202240740038f97032e01d4806921d1e9e0534367901a829b014c017863509365c14083937280eb3e5c0cb82c71dba0aec808802f0c6a015413280752036126cba6970480eb3e5c6eb8dd5056604e41b4901307421fe40069224800f1e0424c802b058e3b7415d9011006e11b415980430f723d3c02980071bae00bc31a846708de06540b9854b0b5a05343ff8785254a1d1ca5480fd027201d424d901a829b00bc41a4007805e18d422f82150036053406a812102723d3c80d80a500a6001cb82446f808600bc22f821502de05ac2a5801b029a11bc06a87ff02423d3c05293ce8933009c01582c70566126477680452836423c35287cb0c1e3a641b590648d4b0acc022941b211e0e0c7d3449980560b1c159814f280648420a7c2b323d500de013846d00560b1c15d82b3006e053c7358e452ada39ca0a7c2b32a6a295c82b40378f0239943c08027203a)) (q (ReplayFast.packedGroup 6 0x6e433681c90396057405d84cb09c6138428e852f1982120465d80410b3606a49dd81f317bd19b62ee879f24b21f9c416931910aa325c9478cba8be7038410a86ed02ca4e840708593042a1bb40d5846f098604642dc8a9b0a1a5ac44a08a4f24be144c28a84cb19463a1465044c3ab1e55c2237c1ab0df21bb4070811901c617cc2378619004600444ae84c312a117ce0d586f90dda038408c80e30c36003c010895b129e130e0b9876b0986125c1f681fd2ac617ca237c1ab023216e42378a9b24bd11be265846e89bb06dc9df925503a911be3a081ab0de6038408c80e308de1dac24b81fd06a6116c26e866d1d321ecc21f466d83fa476c21f45f3823203843b5849703fa0d4c22d8405042a06ac2dc8165280a204440c87e70f524efc5ec873b03720f9c98c835717ae061c38695ab15b20eb226ec5ef2e361524a1d44c3823203843b58c31092d11be07180e1042a1bb40d586f9199a164cb588caa842b08540d581190b722a6c07080e316e2236446b876b0ec6125c1a9846f24be32bc29b84cb0d0a126626d84e1019e5c1a237c11911b206ac46b93bc842b04640d585b911b2235c9898215035604642dc8a9b11b2235c92f86f724c22d8c23786bb099e1a8c9cb96ec88df038446c81ab11ae1d8c5b585db0b26038c5b8876b092e284c08c85b916d24eec59a818303e64a0c0d8803d02e6054cb7581e6842b06ac08c85b91536085446c88d724be1bdc93086ed01c21d8c5b585db142616242be858329ca4a349dc866716ce0ea4038880108ce132c3a691d909c6124c00487f8842b11bc286821488df0384509851516cd08560d581190b724a3434285890e1a130c04983a9076a2d820d5c0e103561d9c5b7811901c62b2c24b821503fa0d4c22d840501c206ac3b38ca90cda143442e846f195e1b5c35884d10932061c9798cbd0a1e331426491d925aa18fc06780c92376120210ac0e103561d9c336850d01c608542898515198a4e6c65e41ab81c632ac40780e319a6038433685f31596125c08c83f503724bdc666877303fa038c070866d0be6334c1fa81b925ee33343b981ab09b91dce33680e301c22f0c32141ab8232061c0d585ad0a86038433680e31596125c1a995ab25e60ea41178cbf2d9a37b4287865726c64764663466d81c62b2c24b80e102321dcc10a81fd1862203c1f687d719a632ac2ce81b90fc619b41dc910925ee12640ae92fb19991f8e0718acb092e04640708773042a1f5c66981fd06a6116c21784dc8faf038c565849701c21dcc10a880f02321d9c65481b903fa0d4c22d84050bba14dc36b86b109a212640c3842f25e64feca07866d197a166c82a90430bea0c04aa7477381c62b2c24b80e110ba11bc08c80fd0ee61d9c654880f0bba0fd40dc87e3198a1f5c5f181f327f6108c35984d1093210bc22d90790d9a41fa3f1c5eb0992476428e84e1299e02ec023956f01aa332c054967a8faf109407e93bb03b2164c65e8bc319951dce0718b7101c2038c669859d1596125c65581190bba0fd40dc85f525ee20ac4168ccd01f249640e4815d0ee64bec0f9866d10624fea3b9c0e319a613761dc87f489a31c1439d9319073b1f5c3ab40e189a20e740708cce873b038c66884d1193225544a9876316da33243e18ca683b71cec20f8705259a4b9443487570fda49743f587e306b205fc0ed839d076a53fa268c52d0232038c268849715964c943438be489a3038c6688ca708461cec08c84d10ee607f40f98a5917c220c43d687b524b221bc26e8ccf0e061d5cb8986b11986132428e93f509c2029cb6a44dd83725a6c66483f5152513462688357194e13746164c2f8512389a616cbe116da06ec6168a5901c6334408c88310f5a1ed492c886f07ea2a4c664969b25f6333c0ae8703038a5c4c05d966b198530b65b680e319a204643d98ccf0e06108c39d81870bca30bc0d88c2d0aee16b44088cc910ca15042ef87572e2620743588cc3098e14ac2814c2f82321ecc667808f079e0ea23d9c1870b721c3499292e3268a56ac1d6863d0de648f470144d1994e04643d98a5903fa13745f081bb023207f40718cd108461cec6188b6d07da0f9c3f592e524f221a4616808f00fe134466785b90e1a4b8c8ed8a9b049e2b92268cc2d0112108c39d818712aa254c3818c2b2e261d5c6648cc30d624bec0b391bb0a56039c2688506985b061c0d893450b5a30b466747b396da329c61784dd17c2038c66884230e7606e43d944dd8232061c4aa8953085e116c0f6834f09b930be0718cd108461cec08c877303e606e45f087b38f665c62572c187242e0eb2571c6e323712b86818827320192b660c38e430361076606d96972d2a076254dc70b0cea1cd24ffc9ff217a097c84d49ff84b209ac87f4943864a4a323c7c34f2772478c343870b283e5b423c2d2a1033104660718119092e2b2c3c289430f1e33245b68b4b23c61bb4b588ca68f1f046424b80e30ed60f24574478581c62b2ca6884610f0a1dac4ad87628f0b038c56594d108c2254c3b1466d81c619b45f1411988821e3c01a811901c624fc1db8784927f534437c92f50e5e494c230863f2caa1c2c962478f927e0fb408c80e313fe2ba445788ad0f0a2a9c56e876303724c643c78ae293ff0edc08c493f88ba04641a78e70842b4a7452e4119823224fc49e80e30fea) (q (ReplayFast.packedGroup 6 0x1b1649f816e8c0310cc2178397030616e40d8803d0c02338c4be897f14d61d8c200920302e632341ac801b017a03547724601830616e40d8803d080a10bc0ae81b90bba113c1f6873b0c0220b436281c910aa1e7c3f383e706b2336420080930d0a08bcb668c3c8d8b10bc1cb8887110a297c3b187c3101518060dc85dd283114b62198d1519da1cec1cb8a670d8a25dc4ba842f19be10143eb8af103064a0c22e815d07da2dfc0dc92cd0fda1e9c3b184011a1a14b42ef80bd039914fe34386d2872f14fc30083970faf10bc1db8cde8c0307dc97843978a7e0e5c9688af08a7f18042f0839708661f5c5768af50e761f8c2ee81b926320fd43f687670f4e2bcc49f8aef0a82059429f47e3872e1f5c554471d8b561c723ebc3b70c0310bc2198ce30ece338466a83970ae32bac2cf896112be1d8c5b98cdd2d621bb41e691e318790e66a178cee872f205c2a5818303ee10bc21987e30c021dcc2dc928325e620040d89203011238bc44188d72dea1f5c68380ed072e30f44ff96e12bb21cba1cbc54106b20ed48838e33188631145a68c4b07320e5c2ca84850ae24c6246bc02302e5220e66a83b5187d1806219860119e233bc3b38a5319d9180621784330c02338c6708a530ece337a300c7e3102e15040fb84330772345c2f2873b0c02176c1a9845d07da2e040dc816526321fb43d3853f903e0734263853e8c0325ec3008d12901f1d9c40747e3886625f43f18021001e205c2a5818303ee05cc94148818ece338242ec8831a21205e40b843310ba344444085b911071d9c687488190ba10bc66e81831dbe0ed4623485d83ee060c40a842f086617bc2d68edf10ba46ec4af83b51249217623094d12c05205e0fb881710ba4dd48ff8cfe90bb205c0fb818325e6340240bc1f70306205440b897512ee46ec6864817892a17bc219842f03ee060c2d9885d0a5206c403f86010c3618944b8849323f6205c38c485d92e6205cb01460183ee060c2d981b125de1802407ca5316fd202693c85529003060c0fb842f0a1a203c400885d19be25d44bb86c52d5604740d885b90772344a400c1f70306205497988811002220c8dd8433101e202421788d70a1e336c6748d050f862dea46bc42f19b2339c67f87c316f1220e4b4850f12d92206286818303ee10bc21984050a5203b40f381b50baa06f428285070aee118c35881ad2b4205744be895f12c625d446d87050e7617741a98757028e21a405d80d124b25964020485d8a1a060c0fb92f3102a203c4ba89770d8a46ec0a58089195e5c1c272480f8a1a2a2a404cd031a16143c68a480192d6143c4b747f9876e2bc23f1c9790ece4b444ba47d7adea341cb5547898526509c14c4773830647522d1c70d276d11b6a589060842b060c21c81e8815b01bc2d081790e4a2022020c0410faa02b49878040815b02b42368041042a2ba43b48788842b085401a87d6842b0f4c056c0410ee608543eb81fb03ea07e424b8ae716de296c96e8cbd0b4601bc95b85330b4e332c0b087e3198a144424287f508ce139426d80ad01aa00ec0218e608feb177c2d193672e551f8e2ef91d908ce154465447d7993e01023b9c21500822f8c3b987d519951ece2d189208ee711b466980410f662dbc3b9930f15cd1ece24b80410f66294c57347b38a9601040ca8789806a327a3b9c5df02c2112cb7e44818e4a1c847ca446d808211b424b9349090119b6a39941a890319b42368497042a01043b98725090119b6020846d092e294c33682250e7a4fa496b85790d924d0a3b9ca5325d2504a240c04108da125c529866d0a360854020846d092e50dc52992e9090203dc52a8f5d08da125c11292e908a248047c696d906ca3e0a336c04126ba00d42ff448197c61e2455e446d842a1204020846d18664ccc33683bf15b519b610a83d3090111b6236804108824c3c0208205193d17ce1f6929e88db010495d844108da17ca321c5df259d17ce20192408a7f02ec96a448180822dbc29f8be309024ada29fc04118664ccc57383bd1935120602085790b4e16cc94a8ccb15ce1014225853e864b078c07b4215986e01020d5c5890e0e4e2208cd4d701c71decb6540e1836e21d2020c0e3023206ac2dc804125c628e4386832501c2327410a8edf1ce1085602082150356478c5a540e18356046402092e30e1a16e451c832501c21dac24b81fd1dbe0ea410a835308b6101424085f329a2118429b87630dae24f44a086b109a117ce1da8c968903046419280e10ed6125c0fe81ab008216e451c81b101124a0c2a581730042008c989446f87ea06e49ce9318864b06ac08c80410b720c94441888126250c9602081ab023216e4192846f26261184a68895088df01040d591e307520464971870d076a24f2192c3250356046402092e30e0e1cbc071848108dd0c960d580410e5e1a1408c92e301c2144c28a8325197112060708215008206ac397868502324b8c38693f110561f9c2408c9326323282240c0e1042a4fc4417880302ca4e8c2338593008206ac8f183a90e5e19f4333811925c61c1c3858071261a476495f894d1296189a237c95d12b6477a020c2150356038407186ed0df211bc0208a5d199a05949d086430a2614544a18cc68083038410a81ab0df211bc26181190b722a6c3b584970be6253c405925f194a1bdc37c85dd07ea) (ReplayFast.packedGroup 6 0x354ab845c58b8a0df4a9e4897883a107c48f44c189e20e2461b82512b1a224c260890d0306273423088e729a21f0c4e044c1938a144c20e81d912be26e2128d58d0b7230dc2788389003e00641288893130e559c44b890d01e6082ca91425184a2187c30c86872d5e0d3ca834251ab1a188c01184c112c2250430c8019124e09444ae4961803e00640f9818301ea07b24aec88b186e264c1c480110046007c00c80f3120a567406d85131ee25a54132825f255d1306ac68c3707120044011801f003210144ae89931116144c260858d03064a3448281d913111306ac6895d111630dc4c984050712004400c84c10132257e29794288983144c2dc80110046007c00c81b103e624140ec89890d0a13024aec5b90022186400c81870e1a4a3c4918099049e2b940d74941830e250248ac461122925562dc870d23b62b6457289229297252c47985df1221254623094d113a1252e2ee85db11d524e60dd81b911a524ce2eb874889e330dc4a5893909e20f24463840b08820e2400f80192b1a082c079889d01b63d646df9567132610ecb5783bb1265252e27883c912aa25444a589f30bde559c4c988f303720fc498c87ed0f4e2444ab885df02ca58d24aacc37118d1dce0f88772929707d48fc493989e230dc48b4915a9a22452278c95509e224e42dc84410a8a118c3b5891f0e124b24b0c493992aa13c420581bb0ed655ec49c895d129524e63b7817702fe567c4cd870d27720f1c49c495d88c615142dc92c90e121104b0c44f187922554455838908c255eca68876b118a233c2c987090e7a13c445949558ed625744a588fb2af60fc40dc895492bb0f242308951114e5344abd83f1037223144aac9432add25460c1959e929f55ec995492588c25344492880a929b14f4a14494b88c253444f5491188c253444f248eb88c20044011801f00325344ad648c18b561c34a62438991d60e244de8911118211844a489db0eda17744ef94d12af627649a88161105a496495189a4929314ccabc491192224c3c4ed4943817655c2488c389137a1184475894313be25244c5876b13c2567ca68818313b2556448849499286277c2dc8389137a151423192c92a91250e1c4876d137922c62d6855c8aeb1cf4a44438988c20044011857513b20e2445889da8713250c4c5838925d227843b389de92870e241dc89de8aeb008c3118e910aea2692490d49b06d23a7a2bac3890a9659d44ef86f10022008c30888eb02e605941fa8ff11fee0d9c20092351f7d0e26490898b0712061c460894312224ba44f0955b13b223ac2ef927b085a25ba1c4c9a51242262c1c4857512461bb4aad89d90e1a25244ed85932d6223aa1c4d55b13b224844c5870d1292276c4a189110712235c97489e108c2188c01195671182269474881bb084a28c4982845122f925262f485b12989250e490898b0c46008c217818f12833a4451843899242262c31180231d220e24488842f031e28c246bd55b0022235a49ec28f2dc5248649089db076e294c460492192420edc4604921924227844d2955b13b24accacf891102ee06ec20e8925aaf61dba490d55b13b223ac3e189a491b7592cba548d983ee186400c870d031e10bc1d7845b069a093a44bc70d112d22c6ad295a302d5225e2f7818f29890e260e884610c3e188c00f86190c2200644b780fb193e225ca68957b116220ac07c88d90d8e0e2429f94e691b34ba44d2938d1315225e00f81d1003203ec4b7861f06a60d2444b894d055a03640038f5e916327649f889da910b17442e5858e91071a44440c6370d4e48b4a704817902e0b2c15f9122902f3c6c15a8f0e822f045c2fa480f87ee5892400c42117051fe62ee87a08fc735ac2048d148faf0f3c1e88ad68f1f51ccb70471d85d608b2300d2bf254a118431345bd8e4245da2b8c6e32db24894af0802323a5049622b845d024a153e0f195fc8a5b043c19f451787ea4b340b285bc87830404722439982e600244a4432994e210bc1cc81f30ae20e64229845103e610bc21983290a2e11440f9842f08660f0457588b115521b143eb43c188a210bc1db8b730372257c2cf86c519ba1d443769444865333544b2896316ea2bb4a178cef0ec633ac0b08601187e1a1c8f183290db50e6621983c1073214b41e0842f0a9e344c1dc8cde8a9f0e5c21784330ff21f8c22e834f06921a942a7878f07ea1c722a7c34918fa153cae447f999c60ee468b47e3910210041f6871d0f1f203c5c0471da9f606e42ee876719164c6405e971d0fd914b61e0842f086615c428bc52d0a2e2bd2296c52d076e338a2b8c7f919bd14b61db88808a2f1d9c57943c18a5a0f042b888168783145c554842f0ae2145cac58b7307822d3228bc5710a2e1172362d55b0e39145e2b8881710021e3c2178433069224fc36287e31f420fdc28b4817830616e40d89563153600f43a886f70df205cc010802317b520063c7842f08660574ab1815d25ea057c3f1c7d715d51e3e2b8958b085e335461f860192ca258c3a687510e82497c1e0870b0cea53945764571872e0fb42b88a6112ca258c5ba85dd0ec610046758c7f02ca02f40e287a324b249e4416940510aa1bb4b488ce68ae315c42178b73080218041db8aa88c0310bc5b995630f1e0ed45a64571885e10cc30095630ae224fc1db87d795ea1f0c57746018c02)))) (q (q (ReplayFast.packedGroup 6 0x56340bd83272aaa1dba193c56d0bba1674219817b0712144c2fa882b01f21d9c38288cf2abe4ba419388aa8e0b177428987a08adb05ecab8958f08024a7c40d4433ab1a05ec382801f003225242b6889d03e610cc07a817b03e6060c1c4861f003e186400c81ed05621b1c4bb842f01ba094c3fd4705929215b444e8389122e554c4f987032c4e1ed4437971312ed15b60bd83890eca1eac2b684052ae2575cac7456d8a26167443585dd0bea20ac2b695530e0921aeaa9881b8ece23ea3d5c76502f607cc21987ab02f607cc1c4861f003e186400c8329085e037412982b101ea1b1c3fdcf511ea60c547b047ab92c205ea3b2c17b0eca21f40f984330edf1d9c4514433803e0064219476583a21d9caa988a2886710cc07a87fa864f4e3445b832711151c163b3891e8e03236c020417b82f6118423296708b8307c40c192f282f725240bd45a18a6e034427241d98a8a118c2d692c882f705ec079838903b216843b6876913e64ccc1df89928b4327bc4ea859b0a1e23dc1f881b90bba17d441692591286072a0ecc17b01e60e240ec85e3071203cc0bd81d90eda563444e41d983b21db43b489d3122e27cc39e85a1090a144420581bb01b6075c40687010e2a56242e041d993de246c4ea8513081607622f1d58d114105ee0bd958d112513c6ad2941f2b3106d621a876482f703cc0bd89492a99064e2308463032505ee0bd89491389064e2d785392cd105ee07989c90712144c2ce817b11ce06e42fa882d24b24a7cab883ed254d05ee2ee88e682e310d4926818f2dfd05b6415880509e503ce0b887090bda05b40798c3709e20e2494b93ab080a1ac40da89c5118e4ba440d8993122e064c0bd81bb0b6a31c44e941b582e205b407984f10712144c39e846129a217b42f188bf13824fc4922882d036a496447389432e41178e40d955289df06e42ee932b017a0fdc8f044c1a0da40d4830417781fa0e2430f801f0c32006419480dd0d661b1c07a8253098105c601186231d2230dc07980110c2205dc46389110a9616640b1817111e606e41db83f525d6264c376870d068e28e4397933d046905de1c48c3701e605b4277838902da144c079846129a205dc46285db114e06e40b283f50e0905de1c4816d0a2630dc278894b02ee1e8447341778a261184a6885e30046188c748851326a220ac432859f27760044011801f00321e84aae969311a61dbc0bb856f02f65c4c03e832914611dbe3769351105e1e742cf8461079a1ecc96588d5255a23a22f1c0110046007c00c87a12b5913be46789f30a261fe447d43278376577a0b6c0f3186e0e240b6894b064e233c45189f311f61e84287894d13ad0f7621988fc864f0e2461b80f3064e0f7497485e309de0edc4c945e38046188c748801102d6178c974861f003e186400c88b7118a229c1ac816506a60ac412988b31fba3f2c17e8fc289df0c9c97484ef0046004400f8019076e01f22f1c4612ad513be61b894b2af61e821eed55f10f2227443e87090b3e4a3444388952ba6037c1cbc4850a1e13ba1a3c92106d6526a193c4f1112603cc27888bf186e27141c488e7064e25344dc432788c2143c193416d81e630dc278846102da271445f88e72af60c9ea6889c10bb6167c23081b902c24cac43093a1105a02ec376925903920fb49d8416d8bc60f741a3832702da30dc1c4894b110e1dbc1cb89008edf0044011801f003223f44698905251e243c28787a08e0b496c9f845e3876e0c9a1eec16d186e25da1a3c32702da4e3c07c882b186e252c4bb859f2af617d2193c16d01e622ca0b6c75301e60e2430f861908461acc36385e302da0f743b780d711b21acc21186230046186400c8363116e094c382971310d61eac193829d115e0d1c4368359221521b617e839322b90c9e30f801f05620c9c1c991388edf187c00f82b10c46008c30c801929820d8c45b825309821dbc89c839321f51dbe14e8313060222bc1a3910287bb186430f86c7003e0ac40798389003222ac07d80df11ae3e4c7bb829d115e0d1c7be82fd1ee60e7c7c283dd1f2211443b7416d8ea6186430f86c7003e0ac41c486b3084603cc00c816d01f6235c43688eb1f263ddc22884531f223df41ee82fd1f0a0e7c7b948eb8c3e007c15880df11a623ac8a5845107ea451a475c29d06260c0447f834722e2440c228839f22d60f748ae48d78c3e007c15886190032094c21f8f93223a0c4c8a5486d8d6605b43b7c61f003e0ac48248f61053a037ca3288ff068e416a0b6c1f70d661184008802329a205b4aae8faa8bc71dbc2f1887c8edf30dc44e80f310f2108c0dd81791249178e07987530c32187c36383890d66108c2f185ef10f20044011818f085e230443d880b02da05847fd45e3986e227407988790712222c382971310da20cc4a7887a89833e141c98f7281e7130407981f311ae558a128d4d102e503ce128895d112e30dcac6890d1272006400f80f309820e2448a817f0bc6249444e45e3922a05fc44b89390bc623cc289876f11d5178e4a58897122a036c0bf893912c60d244b285130bc65afc3b786b112a21a143694965a71a1eb4972931913e5258e008801f01aa010405e83f71d892456469891f0f8624524aec90d253d25060208889ab0e2222493c4510449205e40b90b9214e0ae477d490dab1a007c26080110802) (q (ReplayFast.packedGroup 6 0x2b6408481111ca12b6673581071ea92b2ea12814b03c603ea545ca8b082e10645f64a8b9a06105460d4a718c6209d48db4a598d2e0c5415141218242517a52accf917e2343466f955916fd293e0208a13800e3bbc82382bf203d27fe2d5858e93d748bc4a049e7860217ec91d833a8b4b4ffc2d285930b322cb24f0c5d32995274e0af816513a62b1a4efc7e707d5276e1ec905e93b30edc69e47458e861d14942946293af4f2c004945e93ab1e7c2b4971e93a71ffc57e49d19e5a3cf41ef8f14939b3ff47ed83df1fe127260048ebc89fb13f44b949c58372495c41849bd837252624dcd6a3132125664ac8e8e935b091c1d749a582ca057c58949a380164d7a4c9c18701c60ec237dc5ab13121bec396498f977a0f3c5ac498d8a264e824c5c163174525a64b48922931318fc31e92a48fff10743ff92cc92ff0dfc86447c783721f1a4bdc00d013125de0fe818725e525ce2ee885492df0d2c020496d96e60d645ba4065a49e01924b5c0570c9e0c1cb0a49698c7a1cd24b2d24f0c4d25664ac911492c70c4c18d911892c3508c020495f85e64a1c020495d84520bca3ffc7ff0fd9256613a90988a37146c264939325fd25462dc8922825b078c096820a925715fc2c083aa84c7098c49542e585ca01024a7c01323ad15162a3854527c9253614a859d07511ede3db951e92970e7c954462d8c9a18b413c923e92930a0472149438efe473a49cc5d12c250c0e1819500923f247c6f789391b9e245c1b48e149273150c2a496489257193cb69413f827e04cc17a49258c0619aa490c2f50081247e1bf83671b9e38542a38e989237010cb6e49178a8e152474842bd857a38141628dee857b0b5c15e8e18922b15ccaee490f8ca253fcb2186b6921b23f44808ed6920b0adc79a490185660aec3e58ecc91ff392415d8e4e85870b0c47f8f09058a3c6247fc2db058e4482161cf2122560b0c8b448fd91fa0b2c16982b9215d23f64758f01056a3c4a475c2bb059a3bca474c2cb05a638122d9c3812c7113f693e8830853f17ac2be84fd0bb108161028e291f6a0e047fb40f381e6082a102ce2906f20df47df412b83c604ac2298205041616cc87b829e91b310dcb07843c85431a5c15048d786fe3f32150c315054101de01c85fd234500a6014810d00ed2356142862291a73cdc86f82d92359232e8a78f1c918f5cec64444ab891212ac25684da8247029c09184fb2e691f3e18d87ce918b498c64248bb8bbe49ea45bc02f2dcd134620f84d091671d1476148af83fa5cb2455c5992e55229e38a932c914721b4b3148a18c6a5c1244ec6372ddd225606d96be9037152440d45fb857617ea445c5992e45221e2678e848ff711943fd487da7de02b243cd575015921b6abe80ac90d75be4921481b8b0256c23fdd68501591eae1e596508f431064a90478b809205aa3bdd2db09e501969a0825300ca1dea23ac5bf0d7e13248ee91d909c211d423993cb24c25cca1fec3fd2c491dbe0bf84dc8ecb00ec9e54705928e0bec0204449889236a2311c05d2a0917fe21c8329087d17f631b91b68bf70c04052951e817f02fc3c58a42817f00cc08180be8bf30564912436186c247c22f1c2cd05a63b722d7c2cb008116762ce825904be099c85f459d8b3a09ac13991008b3b425413c909c8aeb3ec47658fbb05a60102277d39709dd15b676d836b1da1156e31b94e08a733c7c77e82cd1e7d13be0f581bf0551130e0c795fa847b0ce4923823c897b3e74901904c871341f48339047190640ca100c98d131e1dac3b68d3f2cc634f20fac08f2445064e2dc81f3274905ee06f841503ad03ce2ff85f90b660812056c1f503a205ec07980ad133e064c4d685e90ed215d44da419381e602b44cf876d02f502b60fa817b01e60e2405689ad2b1a223c47180db0a2605dc5ee86b102fe260cb308767136902b69a4819303ea05ec079838914a6268c4478511015a22ea0fac0f3098608044d681f514e2267a0fac1f501e608044d6817b098612f445d943707a6267a25ec769136907d6261820101e626b42d981f50bfa03cc4da817b14a61da44cf4201898605ec079876d133e05ec3b380f32abe26d20c9c5af08c2004423180190bf6064c29c84bd0406080404a44c381e62422193c1b703ad05ee19384c3186e05ea261c0f31359129604891ec864f0c9c0bd44338d0e4c8a193d58d01e60e244af89a311c6223c28984850bba215441788030b3610cc376832688671184219815d2ad605944d4443388c24e84a6889a8864f1cbc8f18667094a24aa0bdc0f3136105de2ee81b70a26036c2b2855b1cdd03ce193817b01e60e240bb8433119623dc26189f7271e03e4415894f129227ba261c1d12aa510ce52989ef0986265c97489f711ee109421985dd09de279c2c993bb0bc513be2ee84610b5a15741fa815d277e137492c8569273d130e9c687ad25ca23dcaaa931913ed05de0bd832701e6188c011891b2abe27dc277856d06c6265c261958d02ee2282261c4c328d915b621788fd12c113be19380f302f60e2446583b7132e13bc93584c38bae5ccc26144ef885e23dc0fd81f713de228428984ef2bae2562219c5130a1e228474689d4864f10cc4a48327118e05ec230801108ca007c00c958d113a55c406a96710802025c4e9806f118e23cc008802302d60fd40af8e5e864f) (ReplayFast.packedGroup 6 0x2f04400cbbb0fc31bc48da418b86ae31f4638892711f62e742008b7111f211542289357241e322c74c8e91001a062c91a822f0c1a2b9c64a8bc1075e15e42b08bbb104207cc0fe87e11692289c4008bb4991710049078c7d18e2249c5ce8b7108aa11443078711042e325464583ae992b0a0c5c1872f053a2f0464a871e991731c44938c8b173931f6200934f18f9322e0c38a3910422f0263ecc71124e1154228840118fa0aa45ce8b710016322c91a860d268d322e1a38b4d1916268c5c881a3124632545e04c8f8b961d2263ec40118e2249c5b8845504422d3416685b298e3249c2008b7108aa11443a38c7118fa323c15a8c99061a2e0a64dd22500360aa264cc22106fe0d9c64292172941323e5b8822108aa11446478b83061a0d9ca50430da4520aa49cb9347281e02d4a28830d192f150c2ec4c8f88aa485c912801b055232361bf8fc905823f8a63ec92718e22f043a3840116e2115463e92170f0e489400d800d191a321c860922907a2428455c82c703fa035477a4c8d8802249c6388bc1192a2dc263ec45108aa2f0463e8b71191a323c64ac3d1157207f45138c93865a2e0a647cb9d191e42e46f98df507be0f441b490a115723ec491481f30bb202d4b744c8f973a2dc4a0f941b00162e0c154829d06d23f22646c3a716e2323464782d3216a08b4141872522b1323e8678725045a0a0c8c84c8d874e2dc464694a12a863bda646c22d28360a0c0228f2898fb0ee45c84c71924e2e742008b7108aa114437c86f7177631c45c896d906b2323464482d3059a322c3e592331da23c9c0b18c7c99130d646449156991b0d64644918899170d648648c89876e31f620e8ab903e62d22638c9270df22eec3a38b9d08022dc422a845103aa31c45ae822d044631f49148c87066a289c0fe83cd1571321e6f98fb11bea3fac63fc5f90bb131f6493840116e2114422a87470df22eec5ce81d518e22d74111822d29722e0a638c6f30e1a578437c8bbb11f62e745b888f918e22e0c14e8c7d18fe0eac3c38c8502c62ae49118289264932167eb8fc9059a3eba63fc187031e2ae45a4816308423f3a63ed229272e1a74154830d003602d491285d90b0228c2638c6f70de6497c95c93e09003249c4008c4787a22ae2400c927173a07cc4008b48976b249c47d84550a9653cc5da91d90a3a4bfc36d847512db011cb8347e194a6249c0fe952907da2efc622873b037610941f387ed24ba1f82410c3570b77249c1f683d115721cec3b38ab5040607ec4fc8aa3037610941f387ed24ba20c455441d588aa249c228854b080205bc0d181f303aa485c49188210082311c21285ba90432dc45a48801188d07562a5816f03fa294c0cd815d08a25be44938a3103aa2efc5138bc111f61bc49d0850d0a2614545da8475176107562a5816f0336114451881f303aa16ee622838d8ece2d1a0eac40100821cec2f2854b02de07f452981a102ba15040dd842503aa0e342dd85db104250122ddc4010082152c0b781fd084a294c0dd8a230b761f864188b7e8b771cec3d692e52b862dfa0eac4c70b7610940dd81fd0e761154228854b07da066c0d08c470fc2204407c87e710ca075c0ea83e72b86035c2b787570d6213ac4b68b7b260e142a623c1551d3205cc30e800b0086012415688168fc305740dd845107da0e34a0285530ad2165c0ea8bbd0f5a28c4972928117190e360dd845508a20fb437686f106d60f9c8ab8ea50fda0e0492e90c903ae08643e5963f237a0414307861115ce28920bac1fd14a61004020873b0bca249c2a083ed02ca177c0dc87c3187e55843cf87a324b203e43f3881d0fc249e44168175084a07541f3856906d65ac20bac1f314a61004020845107da05d45fe8c23071a061c3868a31242e4b8a0bac4c70b2605d21c6cbfd1846061c3868a310b724c941d792e306ae06bc376838d0512088c5e74c4594a607cc5a24c3f8de2165c61696b1150230f63b38a84985b02f477c4c1b98360b341698e4698373a241658e4e97db3cec1668efa95c32b84133825920392f2e0378bca87b70df41ed89db242e2f8a1edc3db06fb306c82f8bed06f20df4809963720d5306e1b3836b06ca0da483b90152c6e3e825f6d05f06f63e7a5f2c0cb27a52f8e5f0901506fe3e825f0c37906f63e5a4edd2bd06fa0de481147378e6e138a260d01b06ce418a1edc3db2e12489400695d887b7012474c860f04690f6626083d913b60f6c81d4bc5a1aa2f141c0837f2342485c7f94bc5a1aa0d9c8bd445988021162261d44d031e07b426187950c711e6eb878bc48f331e6461e8c3f083e312a3ccc7990846106c62b4799989a10a463141d383fa02240d441c7830a59b2081c5dd036e1e643cd879d01f2496441781d3038e040c2fa46098c6618225efc1fd011e0d34b6f82930c820a5a373c35d2db21b9c9714399add60e6259ad29116692f665ec922297bb06bc5ecc1a90306082a15fc8fd218244ac15f8f2097af038c1d64b79a91e524c0b94b6d87f60fbc5cd441188222ffc2038c0896d7113c1124b69836e52625b3d739242102fe16c80be918b498c4628b670836109c6014b67ad062fe25a6cb4d22be0d9c8624b4d87020dac85a4b4b9e2e0dac7914b358b6a1c2499c4af18afe47c495c4ae9869e1b6a573d08b0e5d2b9602c84fb02522b6e05880f495b3))) (q (ReplayFast.packedGroup 6 0x331c66181bb07ce1fb43d3925d271e2a9456985dd0395331e11190b904ee3a0a55ec3a9006a1be4b6741978802010455e8401131e11540cb836706fe331464280ab224e035400692250eaa3fba662c29b056a323255ec4250802263c1f681fd03ee330c1e68abd0446065a661cb3303722f325e8c5f92be9065e2128401131e1d1c22a875517a2245c2fc92251986006c0068df5190e43047d880d51d761354097811f217642f473e8f67032e05325e8cbd106d2528489390d097a33ecc7de83df224e32125e6c6ed157621d41e88bcd0df22f42661c74708aa249c200821f122e17e4912801b001a008c06a81fd03ee04bc66185d91b9a369c6d281971575330e265879b19830f3c1e6827904ee2b247438cbf8cea497a4c7c73b08aa10041f6834706ae263c0208cbf198202ec4efc1b907020e0c7d88fbb038a0aec4ef879e99830e041c18574997f10042288455008232f4872875521ea46d489394c2997b0dfc7f282cd2015263e2288401116a010465e876707a20f3c4c78a53154932f65ad8c9d044610947db838321c9237e14e88df06fe429a65dcbb90ece2eda156c60d0c1e4d3415648b583aa22d4645d2211d21237e14e84231f9d22d6374870d08a228e41d780150e5e19648f1824e8dd30754186c35d0dd25b643a441d58316075418688b50846107c5b948b5916a1d1c22a84510802010446f8b959c4a322ca0f8cba91bf10042288455116a1d1c46f8b95059a32e66ff8c8a972b114420088b511be24ac1b390e296c30b2c16990e291bf507ca0d92370016237c573d18906d23fe246fc2d305760aa478748b583160c340ea845508a2100445a88df083e2432495d0c9059a4622486c45106b2462c0208381070643247f491bd23120b4c15d8f27055e44c246fc40108a211540c581d5061a22d4486845111be2374495918b07020e0c39090c91fd22e3c8de87cb2c7e183c573492b91be2374228836b06ce0da48728ffd237a1f2cb1f860f0c822b9c8d88725171d24365b08425167207dc0fd8a17171a0cd45a791e30ece2e3a45ac8b5169a31142128b3903f62e343b38b8f0e5e478c11848b5883e0d648ab430d83aa2e141dc83b7076a2e6c5568b5114a607cc0fe8b99167628648f1818b085610045b1845508a21be45cb94f3172a2dd4343832d01b251dc7bd41d588020c345b181d503161154228892b283e506c322923700162dd41548cb9167610b465d88b5121a0da47934cbb9fc20da48ab4cb983e6063c5568a31194f0f445cd492b88020c345b188e308a224ac0ea8747074e5be40c584551916329c7f58cb906ce1d5470f915d23a2528265cc455080243046fa87551f62430c8e8865f21420b1c77a91bf155632a40fe91f1260205ba653cb75085a0cb459d81f7143132861e68335155a07f450c4c8b92fe329c85c8e0121c60b4c6508bed245202ac65485d8861b11440ea874703161154200830d11f2322c653822d125642e470090e305a632845f69229015617644bf8ca9955607dcb744ca7994e0d9c8ab4ca7859a0d9c8c44c8b884a329c6458c9c994f28c40c3818f16660f345514c9d96b62d1c0f983cd156d31f61e783d1166607cc55248f988020102186c3a718fa23e464580410ece1c941868c9d22de448c8b682c1050642e2186c30d192617a45bf4c9d993a48dc651cca121c60ad48a44ca18576515264ec8b511fa0a0c79c4c95801646fca0d88fc992748a49a382a928a202d464b4c8b884631c40fd8c898ece2dfa63ec3a70df228c4386857b030e063c39a816f050625fc638c423084a2cda4bfcc4712fe3fa2623c36706d23eda47ccb6f17020a74211830d22620d9c1b490a70617507c7e741d588a223e41858b9b031607542118b8083ab114422a81d5188b45cc1b5915683ab114447c830b08022dbc0ea918b06ce0da48728ffd237a46cc15d93472299075622888f9061610045b78b9b074e0dac1c083831fd243240ea93570f9646f4b1f8bb9230a190423b91890502461c5d782bb268e127474a430b880201040c5830b07a22ab45298b718ece2e62185c451074e115420087e1080211449cb818b08aa0f445b8872122be3e1c8c58767061631125b8c3d103161144200836706d60da43b3872516e243942118c45884a31145544b71874e36f41419347237a401a3f0c7e116e21c848174b71856a0aec5b8836b07be46ca5b8d1930e42434c4e6c28304611f863f0872122751f861b3836b06d242cc4e687cb0e4a19048a9418b924e1144638818b0fc22ae41db8b9111f20f445e048f9947228c23f0c18b18fa31c44938b9d08022dc422a845103fa289c47c8b91074e061c1d585790fc20d1c0d78c95297523e60fe8a2719120ee419a8bc123c62d723f0c18b18e2249c5ce840116e211540ea8bbb254a4d5c6498b4c831731c40c58731a4423a620c5c7e118e2249c47d88f908a2062c5e08a390e5e200455c87310af2311c1d786592589311e1db8b908e63248c98d873090032544373418b924e11542008b7118e231f40c5880125ea2f0495585ad188d2ed63a486d70db6194c93047e198e2249c3078e990fc258a45dd47e1976a183c3068c71124e23ec47c87e117824b8c5738ab9079a2d723f0c18b18fa31c4493840116e211543f04bb58c1e0d7474c818b18fa31c4493840116e211542bc870d01d6) (q (ReplayFast.packedGroup 6 0x7143d1925924f220b444586ed124650842da8c5f12e6316a19aca5303e607f462f8bc7147a17740db80bd03961e7c92c80f9105a47043b38973189a31849478c5a8337065c22a840103360cd40208223079a0f3c5568b0d127e05bc6238b08866b066c0cb8401066a16bc1358041079a0f3c13b8ca1161a24fc0b78b0902ca39640978eca866b066c0cb840100820cd41e68a028337066c0cb840107da294c0f981fd0a7220040208335143228b4447888d150206dc2ee81cb0f3e1e8c07c927923821d9c5368a830b721d8c491880b0dda5bca400c5390b5f066c20085af0802010420080bb08aa0b4c5b082bf0eaa503c878453983fa07cc0cd819708aa11442008041044637d485c8df30eaa0f3c861853917a2512c2dc898f03aa1ba447188e110020d840c38cd124bd263e05e8a2d0faf10b4530453988aa37d40fe8401193a14e4a488cc11f6248941c190c48a7310040fe81f308aa16b45e687470e7e2d3474c92aa8337065c49384011956066c0fe8a85066a2af20cdc927032e10046558b9d08aa31f460d898e832f2fb40cb818b0372249c20083ed033631fc1d4853915ae057c666820303ee31e45e987d7076e17743fc859f02f2293463d8c570f4624fc386879d24f231d40cc887511561bb424d933b18e5333656b815f14921f5c1db8c7b18ae24fc9478c7518e6027443a806f0702396229cc1b914a607cc0fe8c7917a6292429c85dd03961e7c92c80f9105a4e3442a8c5718e64a3c63d9499199a31d263fc19b17da065c0c581b9124e11441f68c7f14a607cc0fe88f9066a088c54f8a3719b2202c0b294990b263edc55096b12a5e16e4376892299b30cd40fe892725ea0f3c5504cd38cae1a3263fc19b17da065c2008041131f062c49383cd18fe059459592f5131d31fe4938223079a0cd45068455080209dc72c812f0ae9297609b86d683372fb40cb8455124e1144200819b14ba05440aa8549002a09ac1e7825f04ee306c0fe81a10346369c73c8cd318fe581260dc16f127e263a52ec19b02a205540cb818b124e11441f68a5d02ce24fc60d4a5d837231d40b79499152607cc63d879f17a628c407c95f68337065c493819b03fa05bc49f8a5d18372b5c1e88c7a94bb05bc49f8927131f0f341e78b308337263c5f681970316249c200819b017614e46698a5d04ee306a669c335008114e652480bd0751066e0cb892717da05741f6818b038a4964416819b131e334c20083a91492115460d88fd022248a429c84e30a66012c666817299a709ac13b8e468337065c0c58455124e100448d804301aa05cc0b5801d003e16b452981a1033633346d391bf0e8e4a9423d926119a3493c32b859c999b33445244bed832e062c22a892708020fb45f68041157a292405e8bd1193a33340ae8043038a05cc0b5925914a620b4668cc7912e62f0c6394ccd99823a44912922099930e047f24cc199820dfc1b38fdc99833fac7d84c9d8036003406a4abd8802115402082231bea37cc55e8fb107063fac86285f9244a1d1c2ec801b001a430491480d521420b1c5e84abd88aa10040208927031631f40cd8abd08aa088c1da83cf1be637d40c5892708a210043a3921715562f4405e8a7718ff28c45504bed83fa01040dc8c7d0fae31ec49f816f17d931f611187d7079a2cc449f8b2b02de311e0b28fb097db2b5c0af83d11f6231ec1c0893f10ea31d25e8cef506ce0e041bf8f171e46485c7674b6188a22d8477d4bcda952169c2d6820696af2fb478d492ba2de0b0489142afa9420abc3aa892b22ad0abe15782cd1c6e465471a91d0855f387c70e91d122b9065e39d845507da065c0ae88f9055e485c0ea8b5706ce528414d81b907d61fb43d381c505960b648ad4b578802114422a88f9055e1d1c0cb9217197210945ab81d503720fb43aa8bd1294223f41ef891b1be242c464a8aab195207f40fb812f23e24914b2a8cc117992f46914845108aa2d5c3aa940f1c16382487885d905a602d46548c4696af37d485c8df3216a1d541ef90c323a24282157c19708aa0abc55ec731169927f600594a2855f27f40cb88f908aa1d2439f87411d322af41b590cf29420b4c1578ef6957b46d415794c293fb065c47c874908aa1cfc4fe8e99059a2d32514c36b1bed27f639f8e990b65263e0d088d1807a05aa0cbc4010082065c4c7874708aa11442008abd032e263c3a384550802331c46894430ae927ee48b8c7e91a333242008455131e1d1c0cb8cc7084a108c20f83ed17a227ec4fe86e918fa234464e8aa52d36058c5ab49fd82be02f44fe81f3145133262008455131e1d1c0cb8cc7084a108c20f83ed0bde2f444fd8a29017a2cca663d5b51987330c1bf8db299870dfc623c755188d27ee200845108aa1d1c55e83cf079a088c2ba875513f6330c6d98c46998707cc11184551986283c46883351be9330e0b280bd10161be451a48d18e8e07cca4481d50dd2327446889170bf2061c38685b90bb24b7c265925e93f7088c3a38455080227ec2f78c471552059405e8a0114165a6c4054c479e0236c477a8f0323a223aa4fdc9fb154602f419a8ef497a307f40fb8cc3079e0f341118ac9157e2a8c2ba969b02ca2b1a55ec97f102e36dc48b8bd0832f263c39d845508a2100422083ed0176065c4bf8c47244a006c00680d503fa080c0fb812f157a) (ReplayFast.packedGroup 6 0x1d9ca688a7491bf06e439d8a0104062bfc2ee876703962c043cf87a329a21f9c93c8afd13a622d60d9836b2809218637481b90e761cc41f6815f038a1e7c07c87e7271e570c5f3881783ee297a404c5dd2d891cc62288401029a483c39882d30f6e20068c4836b23651ede0a684510802507c573473188aa11442008c450e8e2e522ddc2b9058e45ba262c5bb139a0e9c3c384c48b771c3439787350f0e15ec51844c58e1a28e41d742bf857e131416c8cd6898b3bd41608f08833724ac85c414d8802053402041979e0a0ae4859414d8b76245c10f84c5032e1154200814d11fa066c1f081cf070646d43a386e3244a17e4b6c8023193a04bc1498299048e18f431384cb0bb217a670382bb1be10f8690b8730839f321415d8fba83370ad41668381193245520a6c5bb098a11540a68c8d0702485c8da414d8b760d5c262819b039e115422883ed2172430485082c707c22f440a687470e7e46d474c89de829b11546fa90c10b76245c0cd84010e92485c91285f91f62327475d815f025e047c09b90bb1cfa3d9c0a690bc8b7713140e7819708aa114420088f90b7617a43d9874706ce32e4a4f87b319720f7c48f8df1192a0da46428043155632a40fe812f0bb249140b5816f2caa0a4c26581510aae1bd437e89648f670dac8da45e9902e0d9c1ef88fd214116ee47c84c508aa528229cc0a30f6e290a262c4010082115420082a90156006c9a3861d1d22126c05a800b2d8e48a43a484c52dba176224dc49b0a7236ca262c45519821314474849b0bb1131622a84c52b6914e629c82cd06ce38da29cc3671c3d126e24d8e0705a637d224dc36705b238da1d4c347134647d43a443358e7e4d348fa419b839e11542288401031607540cd81f303fa010419a934f141e31c459b829d065a448a19ac401039e062c0ea819b008207f422a8451084a0cd49a78817193a322a19ac45508a210049128c9b193a205a0cdc6e90802110419a819b006a5a6c5b7419b87520cd40c5849b170224fc0b7819b16f9126e0ea818b039e115422884010846126c4d18155055205ac02188168937062c0e7842307da07541ab83a9055e0cd410f86e908a2100424d88b511be23dc5a382a9272e063c009800b10cd126e0c581cf0846075422884011936237a1d4c33503aa062c0e7845108022a9c55b893f02de22d464d8aa90846237a19ac1d506ae16ec0e742af8e7606ec212944f271d073e0e782af155a329c0e78aad08022d8c0c5893f172e05bc0cdc16303350abe0e786e90316065c5298b990ece2d7c5cd41cf832e115449383ed055e23e41d481cf066a126c0fe85af24b220b429c8a8512e6356c0498689053114e63b385388b5f4efc0e280bd145914e629c890712121d8c6044539a77e1e7c07c85390df2478a29cc1b715065c64677449b839e17741d482af124e0fb449f849b0a72148460496c50aeb10b46774539924e073c157893f0ece126e58783d11ad90cd60e782af124e05740af92f5066a07f429c4335855e057497a81cf0be20ea447c8455124e100410385ad25561d1c24d8335098b11545e888fd1936534c16683691ded126e0ae92ab193a52a4262922501aa3304a6980ab05760b346f841cf91f20abc22a892708a2100424d815d02be15d46b58b0b03fa16b454081cf255615743a385af193a52a4912935b09b217ac6ab8fb90a2235722d7ccc716ad15d60af815d075223e41578455124e114420085e914a6080cb088b0f14061d1c05e8bcd19862d5a24dc3a911f2249c20083ed093615d4529820315822c3c50181b7017a07143cf80f92e322bb22bacd6b1616301c0fe81b71502073c0e2879f01f25c64676453f89962b7a290c93f1619126e1d488f9055e0fb40ca893f07a235a46048203036e05e4a258a83038a1e7c3d180f90f3a4f6c3d98d5f0a4235621d4c2af03e607ec49f83a91ad20f4458543a9855e07cc49f81f7124e10041f683a90936057c29c449b838a4964416849b0a732c3c3b38b0c89370f445418973178635621d4c2af03e624fc0fb88f9124e0cd605e8c3d28950abe2008041032e249c1f6849b055e05946b38b0914a607cc0fe8d63180a202c2ee81b7017a072c3cf925901f220b48e0876712e6347c6b293dd1aa90abe0cb8455124e0fb4157816f0342294c0f981fd05320cd41d48d67287a35921d4cc3f1ad23024a258a830b2606dc43085150d12356219ac455032e0abc0b781a12d110abe24d8927055e14e4529819b1ad6359c2c98334855f11540cb892708a210041f68fb70aea0abc05d8fbd0eaa359c1d48ef91ad914e6493819b161d126e0cb8455124e10040ca815f02de066c6b38599066a0f446b683a9855e14fa19ac45508020fb46628c8524520cd46e88cc119921d1c4fd43358bbe0b2c0e287a307022022157c2af1f61066e22a84510802066c7d88fb70eaa3ef4157c5751f76449c15d8fae833711542008cc5190a066c9a783468337115422884010e8e326c1b382ae832f066c0cb83ed16a210041d4892718c60cd4567849b127e16ba24dc19703362d441f684010752249c6318335159e057c62e8539189a126c2d7c3d118c114e60cd819707da2d4420083a9124e318c19a83b7159d126e2cc85df0a7228f410181f718be2f1c0bc93bf0f464964947879d24f220b462d81991156126c9954539817a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120495243eb83720fac2628d3f29322a4c6a287a324f215843768875280a2c0c5298d428ac3266c10c872f0462190433d92c4898b4d5ca6885630cda3514240c5ad07a22c0a1f5d35702ca057c69f8b030b5a19b42b141d5880205340ea83eb03fa07cc52993570f0e205c2b1830b0316249c1f68481187e359c61084211a2112062008451029a131449385bd1ad90fae493818b080205349ab81d50f0e205c2b1835708a213141f68561090235b46d081b915261e7c3f383eb0e631ce43a445bd984e108468b4561924e062c200814d26ae07543c388170ac61144262822109030f44595859716561f1c58742219ada0a7468b41d58316053422a892708a210041d381d5044216f424095ed0ac248dc3368611100115860c58401029a4d5c22a89270ac218442dd82b90e3f3f741b58fe48c2305940af8b2a8903061c24081ae8b7b00fc140822e8443062c0ea840108a205342ba83a7139a0c2c262935704321154493941f00921f2cb1f861104aa091414082210e3e06540f981fd03464a944fe80f10e6202f415c82c7224a2a8475088b70b791cc65a582ff057623fc53581051d8d1c7e0b789a3254a0644240c579075508860a684010f96507c11041d5880205342ba81d5246e48cc0fd822191c607f409b816f13c21d220eac40108a205342ba83a7139a1154110828103aa507c4c7882106d6521a16ec2d3223d07562008455029a088412a935703aa23a40af8369226a44cc45b8e9483f707ec7ed836922750886116963f104207ee1c1836b1f9505d60a6840102ea07ec24082210f0e507c91b857503ab075405e8ecd06d23c2a110c481061607ec07e840108a2053426284550e62075405e822102ba05944c783a7139a03f49ab94150ac602ac3f08423065a1c7c6b24221817a03f439883a704420fb40e287a50fa60b744c78775008a50549e588e3050202ac47b8f48931f15d4785892b86d62082398c2ad102e1cc4410838311d33f5c430cfc905a63b32410d12d1e2a0b4c8aa4481880205340fd8481017a0c2c22884c510420a742168b9b16760f440f98aac904307545c08b7518e207cc410448190c207ec07e814d08aa100424087870e620e0c79182bb1e8512060ae829b061603f42008451029a13149ab845503aa0e9c0b289cd11d248dc022856327961f8414e8317090235923f0cd0f0fc233aa474c369291921860fd80fd029a1154200886103aa02f42dd941f11c62d2c15d8f2b06d63d0a471d35708bd16ee0a684550802248c15d8fed1dae0dac91b85ba90c303f4200814d08aa205c398880190020ae41638fe290033b3c15d8ed68e6348cc64e964c8b773f9415d900a83f707ec185c14d08aa1144200857510c20c2c2dd880111d21cc41b492371e4d218622a84510f0e205c398c5750e6245341c18fce8e631cc447448178f96183c74c4731870645cc15d91b2861744c41b58369061645322bad347055215a6306923883f71004228814d098a15a40fd8569080211440a684c5124e15d440b8a2d085a1cc240bc203102e1d9c6034817885a50ba2bac57518111cc62008451029a13149ab83ed143228ac54181b72932202c27888e3040d07ee0fb81fb15061d9c5404569880211440a684c5084615a40fb81fb29f6299a2b4c401029a11442628425084628ac5f98203084a108c3b38bf0855b0ab4760923482eb15a40ba87310846205ca08473194da07dca0841758ad21ba4200814d26ae08641f680bd10c21cc40ba898315ee294c0f98d2117ee17740db81cb0f4649e449594d10b72347c0b2940512cb1bb498941758dd211541f681b9084a05d455f81fb15fe17740e59259105a25cc3b38afb14ae2c020bac6e9080205349ab81f302ea22c45fd473190c21ba405e80fd0ad210040a6920f08aa1144a0f968d0e5e24ac212873114a607cc5fe876717fd24ae57b8d2314a654b2430c14d08022184495941f2d1a1cbc1e88d2292572184374815f017a10040a6920f08aa248c1968cd492473f74767836b246e3f92430c6e9017a0fb40af81c50f4a1f4c0ca80fd0ad210040a6920f04421154228873110c23f741ef82dc90c310042288455029a483c07e86e9017a0654398815f0ad22184483c14d08aa10044838daf0ada36b476687550e8e474476c490781fa48cc02294152796190400980ab28de3d2404b88f7820a3972430c3df05763fb2398d41f0092268c06a95bd13a20dac5a5948b1e1515a63748401029a483c22a845107da1cc405e88610e7606e42b4815f038a1e7c3f383e911d22006a0f8c4505762002474cfe105763fe22b4c6e907da115439880bd10c206e439d8401029a23a42b481f315fe17740e5879f0fce570c57548e9a6ae294c2788afd185a30dc58045698dd20fb422a886103721cec07e8401029a4d5c10381750ad234ec471c5ad11bf19b495245698bba1d9c0e5879f24b203e4432882d0ad22feca688bfe8ad3177465a85690ade17d43ab850d0d621b5a430c86115ee294c0f98d2117ee17740db81cb0f3e496407c9695105a075c68e897301ae477468d486182be07143cf925901f220b4a198bf703f634842ee89730ece4d4468d8d230a1a4a2a398c6e907da1cc453681fd040607dc57b8d2110122fda398c73110c2237c0f981f71401237e3748401029a4d5c1f688df14a607f40ba8a731016) (ReplayFast.packedGroup 6 0x23da01ac353019a00d420080d105ed065eac980358082277c066803506a6065cb6c82bf2942263c3d9c369039d065e3d989df019a00d41a98a3d02de4afc0cb958f0a6e1d2449389e1116d065e9019495032e2d3251ec9df006a0d1c961835c832f0d9c1b581968f67277c066803506a61ecc18694a08f67277c0668353057e1ecc4c783691909263e4c787472b1e0d4c0b78559290214dc26d8927099622da515cf4306ee3caa4efc98f13be03341a9814d16ce01024efc35324661904657498f86a6263c65749d3a8361d424cdc02d00aa193ca204075805e01d2063c465018d263e4c78219272a266ca9f958f13a319e45ed49cda68610fa4cdc35300820334161498f819a0d4c162450388c6119428180ac858b010415bd287131e0b1415b82d1215d0b1686082c52141263e943942d05ae56fa4bbc2c300810336066890c92cb02ac4b0d1f50e99248eaf98bfd180e107c612490d86a614dc91486d7242a4b52484c6d72aa2449c0a3474b85960102290c3b717f5033601a80cc87532c3c3b38520819b10041a9845d03ee115c94f843e806b0d4c1c783a902ea033401a85e919025cca2f4d6c70e9900d61a9838f075205d406682f312121d2c01a85e925d21d443a686fd0e822434313892312c1249e36b86530db5248e09b965f0ca61b5a486c61b00821b1c52e8946921314ac1a9838f075205d401a80cd0ea21d3437e874b0936087c02094a106ca4a1a3a5d58f12c117a639f86f50e95031e23188e3015900d6066838f075205d41a984410bd200d417d82f3018e04dc8eb86d68bd303341d4838f02ea0d4c159816f128e550c2f49286920b1d9c59448fda8a62ada374cc210ece307a2f4c37b039d0b3e37495d517e2108c61240cd84320e3c1d4817525d20d4c16794f11d261d4432285e92cbe047c09b80cd0dae08d4329828310365ccc8f885d324c21b1c23188e291d3475c36945e9871e0ea40ba8353059e0bdc05b92d48ad30514a7c86d6859f0ea41c7817506a611042ba82ce8937174ca679260859f1a9410c8751246e506c3c3864500220b0c01a81d50e9a15e42bd960b24c10b0e161849b059e0ae448242cf893645141678f1289370b4416982bb1e190ea697483530ad24bb420083a911fa126c0459535246a1b6c369860b0c1a14ac363449b8292050429592330c161834320950687534bb4200804125da23a420083530bd24d3caa1940f2d8e0ea424d86d30d0e324a2f4c8e92bb64bb420083530ad210bc15f958f0bd259544d183e12dd2246c02181910a6e32bc0a486d70d0219e461788b7075a16148f845e988020d4c15f958f039e24241bf83690e8e528410f8917073e17e43718293052a04cc34086790dae189c34d91f10bd2321a0e7cc85198a073a484d1b512120e0c0e7c1cf1f6123a697683530802010447482b4920f0c1c87c4569abb6241c1598569272e0d4c15a48b782de595445b4909870232f22b4c42f25d20d4c48485690a562434919947b2469243632094768ad337a491a864112121b4c36d8129052e091412380fb0ad21b1a484c231042e1b4ca3b860b0c1a1b1a483d593008123fe15f804091fb1dd4117803f028123de15a804091d3550c1549397028e0504009800b0a7a026a471c52b0a09237e007802102e522de9309300915f16e454d925f26d64b8a44bc1a52dba55da3f0c2a9268e004c00d86150c3a093c74883a68fa70d4c4bb9397281e550c9a386d3115e18544aa95ba80cb0894974873d0bda053420093ad011e2f7c9d394d7268601949d992a90b5a399c457429d853a16ba3e5c015001205ca2b0c5dd039602ec2b047b78156552a3d2c1650bbe561461545618ac22d9a374d5d5180d19b60038b67056a379c8df94148c23010c02283468bc716b40ea45bdabf60ebc0aa8b648337328c0cd41d3845e58fc0e942b5800e16bc82c82b5203d16ee0a684010ac116be00390468ac315d4278d543059713c42f1901f05963bba278d0112c8e3b8a240c14d08b50e1e01d8765070d0afe47e82be88570aa49cb83eb816a079a185c11d03cd05362008041061612040fe81f314a60fac0ba838f0dd210040a693570432249c020842b09e2225c20e8c21184a0ee42c98c272d6216e44b244f19ace2a146b58c0b02ca02f40bf937723b2571a215c401124e05d40a6838f090207cc374804103fa294c1f5821907da107c2158c05180e24240b285df187e164c2d78c090f4616e493c89650aa5131601f953528361cba240c48107d61004220803502ea131420f830a898b10042288455029a05d41c7920f0dd211041f5803502de0edc5848165098a3f847f4836b1ffa48dc3db82d31da913160ba838f0dd20fac2008455029a483c220803502de12041db8b0902ca10ac56081f7140602f449185bb120d12060ba8927098a249c0ba838f0dd20fac200861102de0534907845106b23fa420d83b715e90fae0ba8401029a4d5c49394d103aa16b41f58480898b0edc5874481876e0ee459843eb880205340ea85a90b5a4d5c27894d102ea0e3c374920f08aa11441f59319083e0edc1ac87ed0772455c4198b1f165a24344b992372c62282a1f5c3eb076e2c2a1f5c767225107569ab88de82eb10040ba8040831714543fc4175880205349ab892707da05d40c581d51a4a06e41f5941f2d1a1cbc6a294991a7e)) (q (ReplayFast.packedGroup 6 0x7f42ee873d252e493420283f52d8a14a2218c4310812108c6c244318bba4c2c3cf87e70ff214341fa81b90862202c28a83cd0792319c9ee8d7088634dec21883c91b0910c63b5873b2b860fa424b829b0b4203441a5962083fb2c4c22c876d0ac22ca20c5c43103fa062c687876725d234420c5d28f19fe03340c5880a83fb10c497481fd019a202c436838f0bba05bc1fa87f902be143428a8513138a1ba42178175084627a46c684751b2d05d67f981751f4507f60fe928f019a202c1fa8335118610842118c20866b03340a1818f085e053451895d70ea21d349128787066a010464e8888918717743fc96c50a2a3062218caef11864ba421848c383fa4a3c58d81b916561cec21180cd101625cc27e882b158e1f9c21795c32bae0102290c401253d0a7e14f82010a420edc594876d162514861008521076e1582456c56905e9158646188a28a4308041db84588a17106cae04201840234a222ccb2b0ed62c4a14fc0e3053e00d440585dd08b2142c57e8cdd07ea057c4e2955f17f5142e1db83b91651116621889d9076e50e2218c90516550a7e07180351016116421887090e7a32c43ae94350d620edc14f445995fa1fe41e6850d18a21a1c5744431806a202c0dc85dd0862116402083f7017a072c3cf87e7076e4c64595445990da17741a484012e66295c3a887390ba61d0437b95810432486c0a48cbf2572136c27186d30a1a032c069865d26e22214aeb8591080a17d441587e7259910c640581b90bba17c421f820708b201041fb80bd03961e7c07c938d0a422b1a071c0e3172d0f0e3b58bba83ef1c3494688af0a164c920dacba30ed62eec476876d11462ee2081c6ed25c5038e08180e31a9607dc1e180e381c630140da8d650ece557c6b341b581c630149348193007a17bc4d489a7115e05ccb6e8741099650ea071c0e303690f0e4d388a328fd07f6218929681c706dc67585dd01c607f46b292e9280d07f64d489a70b721c349478a9b277225a46aa93d91ace0f0c40581fd12a90f0e9f6971881c706dc6758d1f2cba1eb492c80e31aca1d9c1e18d6718ba4a7c1a783ed029a10042b08ca481c733ac68f965d0f5a49640db81d10bba269c45180cd087e202c07195d719490f862dc8a9b27720f8244dc76d183d1a2e29780930d1514a648988a28a4b190432287328a17132c24c45098a6e142224cc53709310f861278e430012226a0f5c50b0159040e5cb8103036b352c3b581ea833306643b583e08333360c3b38d8482072c240da92e90206359c217818f0ece35945188143019a575c0b7814d0ea2202c652815f07fe489405e8c9d1da5040e602817925d2359c2cf87671aca4a3c0668d55101601bc0af81030331142696a86db0e92132c65f450781924c5a247d2b90b1d07ae6a5876d03d635921f0cd850eda36821d1c0bd03890a7e5598ac702ee2c8a0fbc76d1ac907ae4d388a31acd06d658483b71a3d050e0c7842f0e1a0ebc518926b037a07b422d92252e6d038e05e83ff039502ce05980e321b60b6c77f40e385ae0b6479940b39e8243b416a91a881370e8c1d280e280c7018c2be85d9053e02ca032c09b00ca03b42958143036a07ac09a834b0d96500c2839229128107ae29586d703ee03b4295814505f61aec0f5852500810bee02296e083ef04ec097893d0e0906d60a1809b03ee242403280ed018e0d440da812f28c224f44a382fb127622b20dac351013607dc032852907c2086410e81b5056e0bcc4ad89530ed6125a0dac35101da1b0428481b5091e1e22292c2b3056e48a490a850687c3050c34080ed018e19e493080650e9907ae1a59580831b26944c58aae8287026c032852b2cbe1b4436d834b06a24d6402086a51111026e03280ed0a560f8404d88f906964d640a187008293497c3a8414391f252bc022814281370f8436080ed0136162c0c788e30baa07ac0668438813714ac07680c7031a0f84360890900ca079c2ea852511c616240f6809b06a256cc22e84388137005c04d814906a62432484c06501da031c29581f103060f840f381ed0baa238c484818d25da175447185890d822436ad9843892130224a5f8143292230e247fc34b080523e60a4803b028d1f4e3e983c907662b323e9cc4f076e2b42032c0650fa523de3d583c9078e2b523e9c51f0805074e0e9953a8f671ecc3b6876b1a2d1ece68a87691a2519fe3b5876d13e914f649689370ed624c21f0c0ed0a56141c28485d52d8106360768025031a569ca2b430d98da31aa0e9c76d0ed231e2066c035186201962008041080224341a981d3195e5a3401a82bf07c2528448d8537124e1b5c43680cd06d646d41f284db23b2132c18680650a790c36a6888af00425242032c0650d8d074e01a867f08020d4c0fe830d0da6074c8938dbd0e95074e3d98353061a1b4c47b8035080219fc0fe81d30352546c09982bf12991ece47b80350cfe10041a981fd0fa6074c3d9430d91ee00d433f840106a607f4118830d0fa61ece0d4813311fd0c361a9803511ee1b2429580ad061a08740fe845b03522d9497789cc861b0d4c01a84010cfe08c447c830d0f651e06307878091ef00d433f8401019a0d4c0fe86db124e242429e84010462476c37380410f671ecca50467f83fa4eb229ec68d26c618f4a2c40cd806a0d4c0fe944901a214f433f9233121a) (q (ReplayFast.packedGroup 6 0x255cb5848739de21d2242fc73d249a0e5c419c3b31a81103e4048d23081e33ba407c3971066059439e8b0d07e2203c9268ac909eb30d427a4833901e0e5c39e8b6d266620cc3d19279186a222a42bcbf308123022419c1610bbe49d40e481b7181120c605e8a7489130d14244480f872e5b22223c44d088e4142406c20d10ad2026204840719c11ec69ea92e0872f1ec41cb43eba3ae53e41f547cda3ae002caec47b18e7a4ea435c86c10a961ec405696a3115d1ec6384928d08821cf49d486b90d824a5cb5785b92c2e2f543d88017001e237c0d7928303e202623d8c0ad115d170e00a8181196513b6179960705ed0b1617982c4857f0afc4904397872e1cf49d485b1264e1b2494d4397872e4a5c20283fb12ae19b21cbd297072e10d41e488a911450e5e1fd839714a21bb4384928d163a1cf49d486c1015a4a44b5888b8872f0584384928d163a1cf49d486c10d62177c52886ed0aa64bac40885c3037220141de8d1d1a4213b468d417b81be0e5c0bd466d836e19b23ced4b712bd19b654989d5187517de2ca8d3089eb06dc2ef81c9152e4baa0bac175077f2ca41e4853e82eb0efc29f80350cda2b1c57781b70ed22cac3b68b270bee1cf496e8b2326222c6c0bd80df0af212143d881750eba203496c880b0d62143427a92f1098e4b5409a83e689131a0436d43bf8a7e0efc1e48b28877f14fc244866d26660efc57e46a38a2258b2336c3d30a7d12261e984888a7f00d46c1803507a22c4a267c0dd09e512263b48b2a8403080469d43e1899e1a8a0edc03d0f9a02620cbc1850361062e24486c681c71004af7403581c600d45298bb70882358c0c5871b032e10c469d87710a7e0f844398c1d1b3e1f140ed419794a627944f1814d115e1d043a6418b81c600d45298bb71b3a065c60e86e90315065e5298d63037236740cb8d9f019a202c212866d03ae1eb4972873b1a1a5704294419794a64ba40c5c3b91a7500d60c58035193d062e0718b27176e00d46b18197101605bc0c5815f08021e4e7d48041000e02f4aa18ec88ef71a241a7946e8ec30a740204035829a490401a417581b61214288880c806b038c01a817518391d1628e91d92956126a36ad7130d6603743bd417581c6557c6cf8d631a1a108c5938bb702de0fd41db815f1a7610bc0ba403583a200d4103466d81b2343222cc42f08ad0f9e36d84db12da13821f0c0e313c6033445192e90cd90cd63a2876085eb07143c9811a83172c9ca238bb681c7038c0a5818a853f1c542f6873d14a24d54775885f0ebd06d60c383e0831706d42f8818b2abe2eec14f8ab30a7e32ea14fc18b2abe2eec2f8829f066a32ea14fc3b71715062e06688ed0be2062c14f92e917761d9c5dc85b908621c3454d896908b10a7e5a180cd11da2e2c14f8bbb114619b214fd38d0f5a4b9420e81bb11da23bc39d8cbb115e1d041ac874d07da0f9a0c5c80b168606ec559859f02f20edc5c592e917761cec3b3938f084a2ee43d687af251e4b943ce94c71755052e17a818b02960a7c36a43e190da16e4b5183e08dab060c2f7933303321b54386876b27720f1c63a46d5938226fc0cc85b907c31c344578a9b27724b8c3a084cb13f60eb41f08015049d05b60b6897285eb038c14f82f4828f060c29b85a101a207c40a342f584020ecc17a931f05ea596c10084390da90bd61008831137e228c4078d851016134498c86b10fda56bc41989732a29052e071818b053e052a0bbc00b0561051e1a592f3028e0bd20a5c14b10123bac38a81870bda2174528873d26aa4d0c3af86b110be202c461876d113605dc6ca48c3982205dc6bc485f8a6e0d2c06885a109c2158436d85cf099a2b2c25491fc90bb5a8c45148098296202410083b310630ee46c148098e1258620a5c809029507deb51886d03ed20262f881992d4621b40fb885e8297052cb2d820108761b5642e840306b21d44b6c917a8297202441841478296051ca6494f90da920262f881991012217e99285b90e1a082c3438685087a5592418c5f11012202c105883090bb107c2038d84906310ec10081b90bba0fd41ac88310f3e20ac0e589730176545429784e10ba61d2446296d920c120c607c87e7271a4c64610480f81a20d2c29b851f25aa1b5c49384cb0d8d20262d080d1069614dc0cc85610db6147c0a286851bd25c1a14fc18b053e038a336c5ed14a24a7c39e8521192605345b5866d10be332a374c1f324d6175c21796f9030607b4a26886d0e925b9491295ec85eb486c17a45618a6e1684a6486da853f158414f873d0bda0334528929f0a4205345b58041192619b22b0c29f25661c2494680cd1146202c4b8891309fa273a285ce9907590a7e14f818303e6158442e850b008210ac14e4561853e14fe9348193007a16e454d85ef10da5b740b98021037a4c4c45786f70a7d0a7e2ee829f0dd20334405885d10621eb492c81fd0a530104285c34908eb5ccc20087410e7e1d449eb9580853f16e454d829f2d461c344b4843108b321b40a68bda88634c9434385b91536255214fc5dd087e0334aeb880b008207f43cf80f90fce0a7c66e883117f50a7e9c68bef18421cec28541fd8372203a0c5c29f01c6062c0fe843103324a7c39e93330e2a0fb422c889b182111663af8405101110c60c5843119ee25c43b588a31a2110c60c581fd0862) (ReplayFast.packedGroup 6 0x17dc37a86270d76221c66986d08cdb040c3b58c268be71dac6b6447f877a040c04884411b3a27bc4f68d69153a06e41f88d130be611fc61185511b4610f4336879f0dce0f1c63b46e7830e16b44f689ef011e03a40ae816902ce0714afd80bb048a070c012466d8e76102407c87e710ca47dc9f183e90ade0c6c3ab41c38a6e070a23fc18713da27bc23f45f3820620ca2cac183278505ee0278d930b3605ea246c5eb0e2e1232266c4cd26b611c4297816709150ef61de8103079255022b3c5370e9227845da43bd8122040c0ba85670b2a554c1de88c90aa10ef6048810302ea16542b395530be61c541de85dd0e7a1d7c20285512d8a24622a8c7150aa1165699985678882040c8e143bd820602440ba83bd0e2a27b44f785518e7a4d0c99a8748877b040c1de809102ea11044f689ef086e594a1ded33302062cb41de8d4086870d0c02041eb88c611940f545198816215a1f1c18303e206b217ac29b07c5040e61b810283ef1be44a84103820607dc2d586f925ea534495f881308c21464386895105e9146697a815d0a321544b93876b14ca26642a545518a325c9c2a5876b1239152ea6884610ec5146637c91e3121911f6840901706ea41820fbc0910206052c28c870d088211f41e48b27030e25440fb92172c5d14660a583b31a7511f64f188a2880f02b42f588c0836b05a423e4103986e040a0d5d6eb2391040e04881030ed624441d981ab13721d8c0d583b30bde11040da8200835724fc1e48b268207024408186f929a21184b9381ab0a96101c4a88518880f177497a815d0df2154495184070f3e1f9c39892cc8aa3534423089b32799152e08197270356534423089f127990bd637d88b68357534423086f90bde479c17a8748820706ac081453b8cba163a28dd20900c9146637c85ab13324c4a282c18308ff07c49e143fbad46559c8dd43978a0a02b217ac74125ea1be42d5854328d259540a892612572195c39641ab91465c9c0a589e28207052c6cf409181224c3c08182f5072d040e1e48103161a024429d8b1f0b2a06ac56481b702ca0fc42a5844125d61bb4373439787f606ae0488567035630cc17ac1030122152c96e924107da11fc17a8a0b161a2bcc58f8b250372037435984f3100e496454942f581224adc2c892dd0a66040c1cb8a8319de35646af833305e911fe92092b70aee4b7429991d9099236e497f851b08fe0f9c17793ca872f177c28c41ab812230cc2b38103072e2a8468b83331ada0fc404885df166216642a88467154214cc96e8d9303560bd60378161090a14443fa82f508ce02ec2724567a5a2024228cc551283a119c0d943fb82060e5c6b68b312e62309a0d9c4c709b50246048876b0122040c6b4840d0e7606e40b285e50bbe1504951879f0fce219440e81b3098e344c1b596b10ace1654b8987571b1e14646cc409182060e5c2ef8da31ada164c0b292a30f46496493c882d262a17d423383fb15420e5c0818d6d1b4611042ef81652546164c3d19279262a119cb5886ed13ea27dc2a583c901222cc225fd6f100c902463738749012212fa223c1b7037230221fdc513035747646cd4103986e040c46681ab072e1dac2238419036e152c22083fb2ab219b454986ed0f3e254407c87e710ca348465a83270e7615bc1f4875706362952223c44708821ccc1e394ee8e671c342dc86872cee1ccc3718e9923b61fa673b80e8888f1dac60387c317f9040e46681ab072e30dc223870d07f6152c2208103036e4a344a886ed0fd2164c975815d03ef476c0fb820a8207111c38683fb181630940dc81650b26040c97546e78a6e1d243a885d308060d2c1f34447986e217c2c988c3126e111c2dc853712761a1494680912791111e1fd86e72a1e110421d820b20da111c20182eb08d924ee2a58ef10e921cbc2e98498926f556469248c3876630023f4cd9102ca0fec3f445f7811e03a20d5c8cd0bde152c0da8397119a06ac61985f70ed624322fbc397119a06ac3b593b923c61a2c61986ed11861f0c2fb96b08d17162434548c3876634822e0c345080506ae2f7854b036a170461988c303560ecc1e38c568357164c2dc8a9b2772478c37686f702ca4e84b58850d0a2626d44d981ab1ac124361d983c718a517062e0890d186617bc2a581b50ed60ecc53945c18a9611042e0490d9866152c220890d0b26170454296b107661bb44a88a768b8307c40c185b9035a4e9446f808902e6008c2e0493185b23b9a489c3450081170627a85c0921b152c4f989f1153e13d4461490992fa2416436802480f719c4a1f807a91df168402048cd986e0e5c466876b11dd23e62eb873f03ce477c2bd858d0e5923be46683c9161610341f888ef0dda059439d81b90bbe30ecab08567163a1e7cad788652d3923be8f183c715a523361e48b0f03720fc45978593119a233e3768c3a919b233c46692c691db1bb4a2c48e3882e103467648c38766350a27ac1830bde16e40f895a109ea06f49c8489b80ce0eb242fcc252ab2350a407c18500fe06c2033c58f249e019a2e0c1830b724e94941808911be10e407244f5830616e438691db144217042a4815517ad0e5e407930f072e217c1fd84f50b26230c2c9889b1811230e0db8957187513d61cb885f0e7a308c0b283fb09ea35a242fc73d249a217c2c98873072e22a61d98d229137)))) (q (q (ReplayFast.packedGroup 6 0x1d9c522426191865c2c056810b1e0e3b9c130844d064a0cd418648c99c96043c01848c3820a392c0808e5285ef0bdc4bb48c1a76a392a082c10502163b12456c099013a16e48f74145893a0512450ce971d6a3a3c17e83390fba1f643e292192d6517f60828e6c8893112488740019142211c42587c1245600e42fe911100020c24a7e48ab86120c3c7b748a98c9a194488a48a18c6e395244fc111020a3e2a3f9d09921fa0b3488b469f92be52dc34f874c8eef1a74424412980b204a219dc109060e1fcc19d87770c0520e641c8daa910f209cb8141298252026242fca11154a01bc5aa4857981a58cc6bb441390ae56a45ce84131709215e5c98ba9083e2e1a42ac8550812105c5ce485596ea10345c148519ad6350c20d8d1490672814588807115a120264048ac500e22aea404c06d1795201e4038cf501b2037c5444807945e303c06e8bea8fd3036c50f80df1429036e06c80db16f51f8e3f18b93084a2ea23f1c41908162e72179c2f32b021e5605b88508713001c1c44791800e3ea23b2c00720e51d8e839893120291cce01d855e8e6352ec117804903511b9e37686b392a229ba0f6d6e503d91a8e92b93848cff57ec3ca824e8cdb0eec0d845f38be628fc0398a868be701bc0368c648ac31c5c4d64551a0ea0c5481e45398b5a1fa497d452d8452010228cc08f052d13de74d80ff1ef1133e34b80550ca20c54266c23f2c861ad2255c29f2c31129e2b080d11159126e17780408913122402044938992123456f4487890e12aa0e1c2d30a5901961e58064819303240e1447f888223da23cc2c10a7102fe16988ea8143028405f445f805a29c2223c11d0ec9103e2ef88aa805f00bc45043fd806a2e8a0dac5ad03690fc635e86b90d8202b431343c1a7561ae435e96d7015a497a1dec5b72e0104960588124806f09a401b43bb8b0e13da0f2c5eb03c90bd643e94708383238c3f1417b85e2117a013c0a5004d05163269380823744147bf83212301044e93293c5020a0f02081c7170b121c449c440eb89d20c84487409182ba5582032c1130122040c075806482271f5403240eba61e05d2034c49300260702032c10300ca20cc220810300ca11fc6b483f100d2368c2068d130666044c0a280ea8227344c07e8c23041610f406c906d1eb2414420180f705de59aa075c3bd030e019423f8333020635a40348da3081a02446ce81b907e216b42a180eb25561bd49ad8d8f02f61e440d7806b022602ecb358d9901ba1a8a089c9ef13da046c089851101ae36649fa848d270505ee39d89ef13da1f9c40283e901f60a6c6cc851d091a126c31386bb27a905161de8091020601946ce816702d205740c3847f1ad201a46d183f10b5a27bc4f680e7028a071405d80bd199e17bc4f789ed078e31dc17a86f50dfa15640bd8be509c6132c43542f58a861d2495285d30bae1cfc23d8adf1d3258320bdc5430dea1bf4912855923b2138c04d84cb23a60eb20a2cd8f13de27b43cf880501f6366428e91d9299a126c1f2874881f71acc2674069820601940488d9d13de27b42a8883280cb02440a5810300ca05ec454406582f6040c3b581450766040c0bd806910121cf407d83bd0b5a4aacb6c93690aba1184075806507e217744ca96530dd64d0c97083bb1a662154415882d0fce4964951836905ea4f5207dc0650ed60ef40bd8069030617bc2d685dd020605740b492a324b220b442a83fd2c0619fc07d43fd8766040c0bd80650bba05749519259105a21549018441132a265c699929f0dd60f1c2018c55068a5642032c17b00ca040c1d98a74877716b42ae81830bde150c973847903be176426981c7004905ee0348103266617cc0dc817b07750f8e19987b28777040c03493330ed60eec9ad8d9287770ef42d6855d08ce040c032876b154201a40c185dd0b36215428a882d105e496440183fd00820f1c0d78c7b00d60d1425384a30cce366c28e86da82f7040c034933300ca1dac550867f08820ef4ab985dd02ba05a49519259105a215407dcd9301cf14bc266936c80d3040c2208065041617741de8b6d00d2039c4d789b11812348c3b591c71ada05744a240e780d20ef42208065041616b407396190b1a49b4073844100d258640818065041610442f6873d29121c3c1ae80fb0eb6520422385dd25461e7c07c817b07662ffa0bdc589238a5a9c4ca8a7501ae036c97096ed1a7103eeb29817b20c1039e081806908220ef45b6844100ca082c2d685dd08761dac6a28c2706b2471c830815d2db501a608180e7077a16b4032810300d255fc38a93550aa214649a1891913ba227c358889480d3040c5b681030882019410585dd077a1ecc3b58c271542588c4e240658122052c1de80fb00d216b41f181f1030620540b38065015a4de408195a1132a0eec49a417b86b2265207dc44100d210dc081840f02f621e4b298eb7002e087c00e891912f226bc4ee899501f6037c1ac8f8082f7040c034876b028b0ecc6a240698122052c1de818700d207c4a5f814510f21c5421a963d01c905161de806903e2061c40a8103088255cc33f91ba81cf26bc4d885510be501a61de818700d221e438a95b30aa101a608183bd088e19b43b58d1713ee27d40bd8d9b0a561b9c0b4816701ce0f1c63d8351011e01a406481448dcf150c2d68187091a14ac2f592ab01d6) (ReplayFast.packedGroup 6 0x27764ec899713ba00dc24e8eb293bb39a44e7c9cf1d011a7e34f91a2938346a48a182c71e650c5e18b89c08c6318ac31890dc93b309a48d4499b932e2654b5689b9062618c474b8107093e266a4aac34b026a255218bc3171ede0c447ba4317863a0c5c87c49d584b6233408389d19d023acc4e7c2c11d2d27364e290c706d23ed24e2c36706fe3f9a4e0cf89221e0c4c89e49b9a14a42641898f6a936b099c4b149b38d32469a429ceb31d6a214c7584145a1ba437c86d8e81028a435a4d8c9b121b609f474049b184e209cc75849af9882312c3b58c48935b1eac23f83cd162d15462e585d1266e38bc721805d0132061c25b961c861b44f486a82c12339074e0e9830c86331b9418c812b0aa12566326898a84b7096c4ac49a9a3560c847c649a79f1e3b1416c8f6a92a743548ce82d91e5d2326464895305b246b41908f8e934b04ac3b1499789ee445a134d0db0582450a12dc25b04ba09a47404037a35a46a486e91451d66445c3188036932b3e3c4c7cf6b05823dd24c5c63104ea517422f49779d2e487c729425ba1b63ac412d911492d3150c4ff45518aa240aa18cc96906324464188914692d344f48cf8315221d148e75385232ded258e88a827321310c6618f831921f11a9e34886a710a618dc86d4953a1be0c847b549419e0e0b6484c48c99e6e0c8476242f985f2250243dd0d905b23cc2274d21d0cb2390c7c78eb300a613a408387ce8e33114c3b246e58dca446487c831b1edd1b963728963062a3e42372d14706423dd234fd0d7058244fa34cd1410582436227bd099058243e2062c73f272a1a6200fc01f1192031400f92dd0e9a174c364935d07cd04267498ade803f1a7c062801f11c61e7200fc01f0ea21be437b871b021245a406286870f3a459c36d84f705ee1a744c788f28d3f007c06286bd0d720cbc36080ad029113de12a862b12a648cc89082b3239e212c41f86710cd6125432793c121fa458c140849d1d35067e327866a81b713dc78c401fa53e1a7c37281091c42388c062887b0ea20334a9580db1e320bdc34e801f0db61474363865b0cba51bc48682b129f24f4c009800b1ef2155407f858f1d36413c0cf8096803f031434e87510c8a0cbc329801e81b71d4432280cd021245a419780c5008a254c43691210d261c648b386db0c56147406d80d517b61364159865f0d52458c6ee884b2dee13fc6d58e9a81b7448400980a71ef2377418b80db01ba197c1299161085e2d0238cc7510c8a194c5ed46e5a53e21e20f0c6e50e3104260f08109119314cc36d41e19192078447348fbaa1a2d4a473c9770ea107863a881e10df20314436896912e12326197875103c203141e0810911ce0334ac593f3119221b447d85fe91cf0cbc3a881e1018a0f0408488e7066632bc47dc98b0cbe1afc4c788fb05ed263e3a886f912d325a4486c79d016e2474486498b865e1d4437b8bda86672dfc191cb830ed62dda0f0d29f10f20334a95887b03c20cc419141e18ea203140f086450f39078643d8879019a042406281e105ee0ccc32f86bf11f724dcb7b8296866721b41978bda83c321e4066952b018a1e7447d86170cb6197434e87510e9a17442e596c705620ccc11380130dfe115c22e897d040e025c0f08e4c92fb069c0cf858e91f7031434e81090db623ce28e86c6803f1d34930801f056121e6a938337866e1db43b58bc0866f2ef43b48bbe865f086410e895e8213042406286530d920cdc197929b0022257c479887912e1004632982fb2dc20bdc008897091e70334062895f12e2239e47388f30ed623ea197c0cd272a194c34692dd12f24a7c191832f2a4d25e65c08b770eda2dfa19bd395018a194c19b895f043225b63a6887d90da498219bc0c50d92042419b828f12a615a219bc0c502121c140689214866753e44a988c28213031432986c906660cdc35c955f25d21b0443e879d01ee08640a4893d021228941dc8a16866f4e5406286530ea20cdc4b6886d12e225de4af84ed0d4925c610e869d029125b634692dd2a560c8c198887b970232245c1432396b60c8c5ae4337a72a0314329896d043a0cdc43d8bda92db0ccc06286c9272a194c4af821905060a3c22b845d12ee078c1f1c7fb17b50cde364879d051e254c44f4333818a1b241998687253e4e543a8896d066e4d743a6873f0dfd0cde1f19526866725c419b8333065e2842464c459264a081a3cec79d12bd227e44f88c892ef24dc0848a1492e32ddc5a98331143525b65128a270ed2286a2a7c29708ae153c22e47b38f6654723cec69d0f3925a62da8a9a92b7201c7ab49578bde5cba4aac7650081254e1739214929b196c363493b823e1d9208cc6c1015a1af435c85ed07e24b849588547023124de4838f7505fa3dba483c301120d227e088810b1e61042644f8eaf0212394a49ac2950cbe5b422fec5fd1ead1cce3998298926319ac9be9482923b0b9c4b2491983220eb2488c51d015a2f6a487c6510d2254fc26c82b305ce458c8908635062a1aa4423877f24325c0c90f82651ef23a9c74d44cd8ca21332486d21b09c523de960857721ed23ae022804d09c5031634f86d30dae147406288e38ea21d342e99607239a138a062c0ad0c8208644e840c18182000c06246658aee15e433292309157016c04a819f08b90c1e4559119060e3e42466ca471492)) (q (ReplayFast.packedGroup 6 0xbe410e80eb1e6a0a4475983251d7e48a430686150c3e38f471f8108864b0a344d380ff069e0a343658687119225e40328a628023000448980eb00220c7609a907280230acc00086cf0d960042075c0eb00010c660ca820c8613298c0328a14860f3b9c07f8f56821b043479880ff1f15043608681071d890b667c58313228108f64e887771d6903ae148828d04aa0d441a286cf0d960104008887b11a61a4407589a7027b00dc02a8077018b26944a940379d020b6472540118a0619e4a59805e8003000401b823d0db6004409e823d018a000418e8037047a031400083190da61b6c4af869d14ae147404e86c70e165392008c037047a1b4c062848f065e007c032892f00221ae435e814885f724dc6ee423d818a00dc11e413d827a4bb211ec6750209031601b80c50da600043a8830d0f39069e8b490fd22ce3de489081118c5611aa062c23d000200dc36b84b913ea000401b86d70972123c0e9893d272a0334382803b0e9a22aca7885d1034e1172018c937207a00c489e402f9052473a008c7510dda15c2000c03700021d44008802e806351dc192402f806e1e7400040118f9a239a000c001006e1b4a000c031006e123c000802f0d92444c00f80651d1e43f40888011018900c601b848f005e3a3c87e80010d92444c0888030818b43f488b87f3115a4262018c6530d920cbc38c887f00bd00060178037091e1b5c4719119222e43f438287f321321364000402f806e00c401780110f3900be47180370dae14dc01b848f006200bc197801f00ca031417d402f8dae3a6c29b90b712be1c14197802e85f719f433a892f17b500c6018848f0e3109869a181d2806300c411ec653006e0416197831e806300c4266864b0c82123c01b832f003e019436b823d04c2115c22e81050a3a0c92082c105060e28ea130c92f03a628fc4fa86d904c108f617d864a80631334325848f006e007c0328eb3047a1b2401882fb1182227c51f88cd0676115c22e86c1064a394a11eceb31d6a0c2432886910ad2230419c823d0fb20e3c1ca88231d561ad43a985fe8ad354fc15982e71141133626680370c961b8436482fb0ad20bda370c0372c75133601b8e9b0c96123c26686c905f6121a266c05522d245ac36b869100ee4584370845d0e023c6428e83251ef203fc19088cd0ea61332380c52f121d0c7e9ca896c80ef1a443aa831f099900be01691690156259438082b3008e01dc44191630f7a45ac3fe86c9005e459238cc0cd0dc1031622e84570e0a257c197801f00ca0312325c037091e1c6437084570c961172456c02d24e1192e01b848f0dc2257c382832f003e019406680c5818a25940698704818b4e54055874d10da03545ed8745018a0acc3258325060e0ce43ee87c5047e5b4c02a8e528e33257c3828e9b0dc211748b490b70e3222b409b86d70d3a52da456c0ab01aa0acc440869123ae45aa38cc04306fe3f7a380d1690e9a035443680c50566220c8b546e1a53e074a32ac7290e564ca445641a7813a069c669448f91c600dc24790fd04d64262247c03704b2097c85b4319807e0c6218ec7092b2e27ba18cd5d90ea108ce18f831d11a655444d3403784660d2401b874d1e9a5b1c4f542df8b5616d490d423386321d4424782df0c8a08cc0058960891f4a7c24787510dda074c2b8c6f90a7b23ec0328c69096b319c2c996b118b1123e01b84870d9e258a243c78d0e99111e5478a910ece2a3218cc037062f238c17c430d807e5762132c20b2e7900de01b80ab05c6258201bc037031757943a840378e0200dc365818b0692010412d8995062e0c3494f8264861b0d24020899700ae276431889b484b7111c9e5825b13a2011c4bb4265806e1b340c58349008226cc36589ed29661d34ac785d10ba61d1402f84db13ae196c32e8047132a03544ea94a512fa236a0c5d29f006e09941aa86cd0d961d4437b80cb01a61d344f9886d0ba61d042da818b090e277c5ed89630a79062e2da971124ee062a132c0370d96258c0e9405f97b61d34a55945a806f00dc1a983490082017c367851d13ba275c372405fa53e00dc1a480410da2140c4cb835329661d443a6939517b6174c3a086e10caa136c023871901aa57841868571096a1e6413289e4806f1c0401b405b99f201945bf403786320d544fb86cf056653c429787510dee1be49e080370076026404e886d0e9a005c02d805f0b7217443a0848e93ef0c64368868513e51c0609a834b0e010c6694f831893eb4d0c9ca933086330c643d949f38e9a1d4437c85d32782136a4eec6d10a5e136434f8ddb13b927c632f894f049d27be39a85b5013927b670b8dfc93d304c401d95c493cb3a5c7478eab19063a8a4f1c06115b52786323804d046a0d1491a49b58e36258cba24317936a0c5a4efc61b0cb6221402d95ff012926e64ec834f0da2147426c81210d3e265424e89b1188631bc06e8a40936b114c46d48d7932e26544dc831311ad210e4ec869f093a36ac3fe88430e4a19c24bbc9d9132e1a7c318900e92c7258c4da825921b5214e305824e88d71c94235463b908e212c90c922b028a18ec852914304ea00e231dc63b08be437c90f8f6a8c7746ac90f8f8c828b25dc75a412180c2048201bc25b028a00dc8d191a511063ab201bc25b007218ec3df877f10a6277c8d4849d006d277e35391cf228d) (q (ReplayFast.packedGroup 6 0x49418d8f8d02363daa092d0a52286046e13a8880822b0c244d7833300e201946794105828a3ad43e880eb8efe1a9a058c0310da204e41aa407780124242022c0010cb2086c18f40318d960046000921d0d9e196410d81eb00bd000600082550022007c0328031222e43f4022871b016201dc88a8297020a0bdc783812505a63dbc0758dc4820b0a5414b845d04aa0412058c0450e3600c488b801121fa007c032800104aa02c417b8f0705a601dc88a80eb0386371419f91131ede042c747902b15ca04b4224911881d718ac0b640b1823601dc01891170022007c032800104aa1b6c09980b101d5015e0688040808b00c488b801121fa007c032800104aa015c08a82f71e0e0b4c02291150c5604f409287251ede37140b6c7dd0fb620fc4148924827b00c40008011022a0a5c022d11721fa3c1c1698705003e019412a828f1d1e042c0224105825e04440b68104822b015c01891170022007c032800104aa046c09e86db02660a54058c1110162041687e90f905763dbc17d92890bf5015e008803121fa007c03280010236015c17b87051e0e0a3c88a86db0da62b943928f6f020214dc54740578176046c0358031222e004487e801f00ca000412a8077222a1b6c315850d026603ac48e90f90e4a0aec3498a8f1b0e40ac10680931aea25cc41b8797022a241c3bc4045867e1f6c414803f8d561814357403180ae033402280110db600c417b86d30e0a015c082803f08ba1474056852f065e1d443a6890d0dfa49848eb85d10b96197432d801312fa025a06dc8c301b505b6053854e827b0044000828f12be02ac01d845d025e03541478e930e9a17442e582f2823700440008077052d044605582e7282904362ec80b523ad015e02b80310a6e121a02bc01100621c1417b832f003e000412a80450db61b4c286869d020a2b9402b91e30dda191428e80ad25721cd49dc85ab041a413c086811102023d5a088c065151a281440581612741015e36982f70db62b94358801f00ca14bc28e8057021204340808f8d0e4a361c6ba816d1af904367998f351d8a1c94315896a82132a345478767253e2a4202bd16922ce3de4315872500ae2a3cba280dd1af9041600880450209031e0328a05076e29ba022c001002200c43408679065e24442434031806203440188011008a1b6c0998108808b259400086810cf201040188011065e24ec0224055ab1e017a022c0c717b500c6008801f00ca000412a807701d6011415982e700620154058d4772ded015617d81a706721f743ec87c5243201543038f8f1f1a547c3278005047d01568a182631ee900c636d801f00ca02c426c810d00aa0c1417e803080ab015419c87dd0fb61f144148213047e180c8d4410da2d244848b391630c561a4c41c404580ee011407541098022041614b800081d7004414a8000818b1ec43ae40b19d363acc74b82fd06721f743ec87db0f8a4864414951f000a180c11f4077800219e4008810480eb17f4827402ba4461634a724027893a51f46d54011804e445c00891150c56000412a8345008200ac4a08f0705160b1c74790f90e4a01d47b79551223222a4335883d0fee5ae403b407581fe01d403bc9e1222100ae000834512ca00041a28041004e445c02284f6804f00041a8802680530bb4a0a4027802200041a28109004e00ac8d493971e6a0d141a78f8f00520a2c75980ff06120c84a0791ac80530d1412a8028805700041a280270212004412a802b2aa23afc34780b1051603ac0628055235601dc8cd812b20e103ae75f868f1d620316327862b0e4a24c2058d5510082095405988d3027a18c432780412aa2234c75f868f0162095402c80f50e4a139c335883b10461adc11980c48057009c0008345281e00040088109004e00ac1458345069e0954075810d1352193c31587250cd620ec3e08241071e0e4c08d835f0ea104360f5821d06120c1c3a8820d04161914a0f8183035e488c33287b281d73ac47298eb50c56015c39283212e8900ae1a2804104aa02cc014c041134e015c318872501d65d12013c10900020d14020834f0022095417c89c10516009c8a28eb31e6a0154392810d235a1b348d3849f005600a2086c315099e0c243a980bd0665009e013810900020d1402080111382193c17c828b04aa18ac392866b10761f040868241072a525c095973c821b392c1638e96804f00041a28041069e042413281d10022270432782f90516095408691451f1e3acc79a80ff004d0436000810905f20a2c1a28041002227041a782550c56044402a87252e8a1b94366810d05b2127c3b2831900f50426000834512ca00041a2804100220424337825a821300041a7801104aa0a348d491451f1e193c02b8313241a0c243e488270fe2492c8d781090d9a469c0838eb32c0218c41484109a352193c36891ad09b21a5c35a91a30ea618bc084428d80020d14008828d0d9a011419241119d623a5c0888e52864b0d14020834f04aa27644c786990c560a444e7899b020e0c22148c057068a01041a782550e4a5d1446d820d0342235a146c001068a01041a7801104aa0a34022c04513a50a3637289d9131e18ac02b929f02135d1438d87b2802300040088109043a1b3c36586790a06017a084c28d222e13dc48940118002244c0008351002103aea0788c880230acc000828d0022) (ReplayFast.packedGroup 6 0x101497e8d8b085a33ea0c5ca4b0b624bc410183c9174d05de0778a4b0b624bc40fc82030a6a4d741f6817700ca05d420180d10f1a1d2437680e110ea06e4601417781de292c2d8857b0af24bc40fc82030a6a4d7425583c90a7e150497881f904062cf40bc85e725ba2e7c5c98a4b0b221f8c5d495390e061cec3d787b50efa21bc242875717421ac447b40b1aa1e02c2077cc3701dd05c637686f92d62202a096cec92a861e42090c1b702f20482077c0ef029a327a077d2dd256e14cc64f85770b4e03cc09684c923b259ac6dc83e7008e03bc17780d4825b14cc95b85a725ba0fb4096853f028a05c458b89bd160905c60b0816d10321ea432181c5037202ec6a38d4909ca119c53c848500de14443fa416d881e222c23388ec828b2abc1e88ba6827b1c0c36a412d80ca04b409cc3c9156d04b60328c9f0a6603cc1e9876915724cccb6441258e760fa2090c5990c8605843c2411b982201945a1411994f2019450c4115945e01945074111981a019459f4109950e019450e41078cee470a082c3d1182903ae0db8c0281b710942118bea818f39ac82b8275202102ce5e4950b18b102c60588dc31a5d02c63d0948517f10266927863880f7001c73a407980ca0cda03acd770ece35d202fc1df041101767408e5f06e63a8a022c04511e101562a387430ebe014e2f68759021901460ab835a808b01944e1403b83125bc2016c46308ca0e5a00fc44700ca21e200cc6870529004608f806103c657e2000c01f019a0004016865f0022086c02f805100320bdca07822912d900660088045003e000401686db0cbe086c00c95cd0a3a02b401d401980be0444008800100a200b432f821b04a6006403b895d17b5014600880450db60004016865f049e147400c824d003e086cae6803a808b017c00082830c8200b4364865f003e004410d84572a3610bc1f1401f8022011436d8537005a014436080110002197c00f806500aa53e40298171129e094a02ac02d00a21b0405680550022011436d80010cbe007c032821b12be0bdc140812300a605c4129807712ba14bc26a92b1066a046448a81df00ea0424b5780c680a301440088045195d01460088001005a0174a7c80550cbe007c032805f0502044406d889300a1017e01680110f3901760008011005a257c32f821b0ea219144b640558022000401689f111cd014e105895a80a325c4223403b80be1b1a01bc0091b9100c62118d88805b004402286d280531f2c65b4011802200a41a2940f000200a426f802d21ba43cc1b3837f22fe485c7fa402d8002004414386d106a200a4016851d13c500b6000802900220d1401888a7071e0a1c020834f06a20a1412a84df03d600ec46980b3006e18ac32687250cd621043f28051264a00b2028c87900ca2a3c1eb8319060d00ee00080290022091c10d805f109100c600883450052000401d803104a500ee014800100220d14028402d841a1d8a008c001005227c4008807900220d2c01d401180220d240294011813246b4000802909be43741aa82b3002246a4368864d00aa3acc03d805d1c8648f4331866100590266000802913e2014c04c807b005202c4b618013022902c603580290692004400084df043626c40e986c50ea21bb429e409980a600a417180110566000426f80991c8602c204cc053069600a4008807b0da2000430a86630cc20924075802d82ee026404a84b7005903ae029802905c60044159800109be02c67258e811d6a02c407587be816300a4008800109be26c4521407b800208dc01440798a6e1b42029c00100520144018824e80a31854155403b805200046e4803180262582014c00100520be413f8316805b061c082402980620c74018800100520acc17690dd007609541438285068246a4759845f0e4a00b43de87bf0f06209c028807b02463e3c029849d09b2468a029c05300f20654106907280f746a48d3849f0ce101468d48959235900ee0188029228a0bb486e82b3000200ec365865f11aa1b34a7491a9049e3acc8d38f8f00a2117c0168275093e041ca98403b86920bb486e82b31c7a38fc00091ad007646a4368864d00aa3acc99b89e91c8638bc0c384b7249d015613a898b0e36074c1308715106900ee36784e9234d00a603b80010052197c127827f069e01ea014c031007601040008055069e00a40584055806200ec000811b00a902c61a786d10a5e27a44dc8eb280f700c486e803b2352010400080550d622354366823d234e09d424f8725004e41cc34f820d008e06543dc807b020e3e3a02ac0410da213641aa8255050a210c759403b8002086c32c86cf00a900c60008031016200ea08dc27f03150416442874c81630d3c1a98349005202c432f8077049d00a601495250026214a058c34f0da214bc4f4834900820d4c4dc89ce80bf18345ed403b800200ec32f821b0d9a017c31c834500a9017e4aa803b0d9a000446a803100be095413f8345008209a44e7898f0d32127c083872500f60c6446d405f80761b34000865f0436093c00c805e807700c400086d10076095413f8285068a010426c884313a100ee01886d1000200ec28e8120807700c43688139000202c41768105007615443a641058da24a7c08241158002092c127871726850416159810509b214bc08a811b2356451c8d2862b0d2618ec354411b8d22))))) (q (q (q (ReplayFast.packedGroup 6 0x29bc98c87eb0fda49e43d3881f262a073426384670176138a110c17112a10856201965b0001045e0a3801e81bb144c06e8331022d07f6b3c967c811307c410a4023832616e40f88183274a06b40448023087207b2011c02308c209420c9c18303e220542f7828b2ace0a1a0afd55f03260a3403381f30306033407180410452057c17681fd0ece0ee469241fd9a4633bc19681fd069e41620fec3b518c1057e0f9815f2b160f6a0c9c0cd0be2019c0f9828d0306038c020842b07ee00040af819303fa0d641dc8221154240ec05e835b193a3b820fec29d19c5064e033828d0be207cc071804107ee00040af80cd030617743b382fb14ea33840fe939905c5057e0f9818301c610ac0668193098a0e1c463844f02bd0bee23787c302ba4be401a42ed987a2a0a0b0ca750ece29da0afc1f3032649a401e946d289a175cb948172825b0fd400040ed8e164cfa033c06701da0bb408340ed80ce0bb40b0812d0e1203b4033815e85db04b42f880ed00ce2032096c2ed025a17c4076806500ce007ca6e832f0ff20f3428a81d300ea0d14344946e85db04b40328067060d04b6033812d05da05862ee81610a1a0bec40c831c85f701943d483b726163462176c12d00ca019c2ee8b1915f206542378b04825b17c40768067041a063c386815f05f60bb42d584070df61be409692f485db01940ca870d02de372c1768d4b06324e8437691e3079a316218cc5150a26351cb8b8d4885db177498587f90f46143417642fb8b3e019408c817102db478c1e68a3e82bf01940ca85dd140a2c14ab087a324b249e4416897316224cec37686f9280a2c4a096c813257e22da033d55f051a019c0af8319025a0edc20087510dda17c400083f5069234944c189810ece348c37c86f3006a4e8428a82fb1a3504b618c806702be0a342ee8041025a1e8c92c9279105a0edc1e6935112e614340b6893f063e1d9c62b877b1a690c7e62a877b1a650c6603383b706310c7649f816c8633019c14680ed0bba29dc536876726161fe453a87a30a1a24fc176d27902d90a3621795d7085e17c402083ff00020534a5385f100820ffc0008261829a10bc26141b3a3923a420a1d3f3069e1202004d1e30d0e0d3cb688645246a131400482532b2904b61ff83a280cf557c09683a9025a03b42ee85f107ea000403381430be20fd400080ed0bba1cec3b38401008224fc50582ed160207f49cc92cc80cf17c41fa8001025a03b42ee806702872834200804103fa4964416897317862c82033c5f107ea000409680ed0bba1d9c0338a0b080201040fe879f0fce0b8c5794067831e10bc2f785ab0e1a168c03383ae825b03b42f8803502de05940a188b9140604b4200875105021bb44c68b06825b0c640208001017a05340964143806a05942c985410bba17840dc83f502865584a4c879f0f4649645989279105a1cec98a93f1103a119c28681b2828717c41fa8001006a05942c9816f01da1774200814d0082050cab096b10f461bb493c931508ce0a3405e8ec900ee563ca59826123b2517a146ca0d0f8628020bac6bf0d760522076c5f1051a0cbc18e80ed0e7a49340ba8106863b0a34076873d249a019457c88bd0772228c58b428d87ba03b20b6c16d0295058603287f902c105d61db8065130e26140684161876e3462076c31f019a17742f8806501da5374197930b0ff21e8c93c81610a3e09020b0c50d00ca143c03a85a102da11c40ba40ed8be2033418f828d065e0d2c0c48325063a0584076432f80ca125c201832787fe0002192c325029614dc0b643258bba019440c86730f5220b498593510a1e351a146d2f52caa0a320b0c52b0a3e058498e431d8be201940568d4913760c72146c6c5051a100a18fc0650be2033418388bf117a2c1418ec3f50002100c068c34b0a6e03443c68508851b0d2c37c828c83131a14b0f40ed8a5603b42c581890a3503b60768815097d0c661fa83ff15b90c5e0688486861334bc3b38d2c860f2c5c3b38b18860b17c400042fb8e9a51bc3a0968085e72a0c1718a6885db2cc420f8b00826704cc29142e784aa26b2073c86d01cd0a06140874c817f0b4c05f42e38e765c92083d6c9020d0b661bc89c4852f019442a411b806a046a142c28513d10a4604f9240851b21b42b3408181024d820dac09f17b5039e0da80e68517061c1fd4287ad4613d2140c86d0e8909fe2a485c284eb00f444b42698b0a2bc205fc901017d099648b836080c7160c031426388460492130c8f90e91096e2c68bd50ebd09360c395b2848335fc3b38d7c847f1cf446c8c9083db060c0f6934a847b34ac0328b8c846f2d240328c1681b7103406d4229856608a2119cc1300ca2d12114c42b000d084e7f191750a9a45e2108c5932a2d019e2a185ab00cd07e6228844f056907ae1088d46838b06dc5499255064d070e0db86a280db01b442f80711561069e92a91c0832b057497a818c80db0654036885e813f4c3c04f418b8e1a05de0c383ac81df06ec5c9409f81de4bc452582030b62027c0bb8ab700ca2c5a0bbc09f01de292c2d892f103f2080c29a935d07da05dc032817516d22b0a0bbc09f01de292c2bd857925e207e4101853526ba2abc3b484ab157105862e9878d0932597a04fc0ef149616c497881f9040614d49ae83ed02ee0efc0c580650bbe058460a809f2386) (ReplayFast.packedGroup 6 0xd400084592db20acc01f816306ca3fb2016c14908021d4437c80e3031200d437683492b96573c0f1802d0a1a4e8444c837b000106260c4814908021d4437b80e30692572c12881fd040d09460a4834908021d4437b94f10b72559c54d825083fb16c4056c0ad253506260a4834903fa0622146c2d906f60d947d9428b9fe60d947f44251ab962f6a114ca2500ea2a720afd5b90915052613783490802057c0a4802308b2100400083f50451057e200845d029207cc22c815f156e0edc5c7415f8802052422e81f302be0f44096415f8802052422c845d03e614843b38251076e057a0a4c4010a4211741038457087e061c74995cb29e251e423a85430dfa16b43a685d310da2b7c0a48717050f14ec369427b96920e345a240ad9536149c05681b4829317442e5865724c100b63a886d7005a249c36d81490d0e1a74276426f8faa0a42096cab5025a2c2a136c5ad239a51ccaec83c482bf350c0af8b9084a32cbc0af8ab884831e5415842398cf65a3a0cbc083032d056e0b3815a845334841dc8d6881db16d4076422590a2107c2118cde84431f2c0d742158f9606a2108c5d124c219744ab420f973a2dc45cd41fd8802572c1e0947883d7109420f8b38839b051c5b984231721072e1db8a72828f051c20d84291739051e5ba841f1705031e06381471cca09ec80e41c58b32154a0bacc7700462d6a0a3c0c704de09b473940d9a42e48940b881ae817b0da48094075828e14a40ba81b7006a164c03a929f14a20fb4467407582ea06dc0a38075006a02f406c81cb07fe0714a4c842d1ad9072e21083f3038902f603a80bd02ea051c01a81cd036e164c2ee8d1719de05949dd886323d234220bac023006a164c03a81750ece072c39e81cd2e6601020e6c0bd07fe3be20e5c7c7181505d60a380350b26008c2f88bf318125ac41fa86ed00024afc0a68401268e1d820a3c03502ca17c4011807501fa051c000807107ea0d243a886ed2742143428a85130ff64a2c36b89a102ea354a0a3c1470b722a6c01a816500ea03f40a68401086200243988793008227f4154938b1425062621f95d682e300544bd407180e200020a3c03502ca01d407e80230be2081c0b780e30f2501d601a8593028e05c40c4873d2bce072c0668225150629b420280748397008c0c4873d2aa6579c01a814702e2164c3848cb1019a22345308a6d14fa2e242878b3514f506260a38189006a051c0b880cd111e22340b281cb1176280c4578741039a29b40bf929309b90736447888d115e1d04218814d0e99072e3eb8a84831303341764171804603345164147806a164c0a38171019a06249748225080a1f1c53a816507ea1dba0c4c0cd037217c41fa8a93293200043cf8aa108021f9c1798a5a82e3051c01a8593004603343e38a34828f051c2dc80350b2617c406683f502e2084400092e323c605349d381db16c9051e0b780350b26008c2f880cd040e0334071816502e25ac48f1872f070208c47cb407582fe1bc4937407187fe0102033c3811f2d008e0338147004601c40af85f100ca2674a6e929f0e7a01d42014147828e008c038815f0be20194a6e8d4f1a96059437893a10312144c6a4414780e2057c03385f100ca0cbc0a38a78831314540f5402380ce008c038815f00ca26740c48d5080470194033815f00e21d9c0118d4f133a0662011c76700e2057c0328d4f004601c40af80670be25a8434280651a3251bc1978345076a3162011c0230ea601c40af80670be201944ce899f29ba352c6a385b90a2a0cbc0b293a127461bb423381ca8047019c3a985f102be01c4032899d0045072e40987490ea249847a682f10cfa1922011c06529ba008c08c40918d1629fa038c07102be019404889c70ece272c999811787722612048c071043a086c10f815f00ce060c2f780650b725a941ac80912e4e1c249d589bf11be259c0b28dd31f863f2c2c78239062624b47a587730a0258aa048c06700ca01c40af96a50be20d6410a82b3037217744e5873b263213443f587ed0fde49e43d3811701224bd208bc06510ee083c10d821f0bba17844df88df0a820594a0285c71f863fb437786950ca21822038c5f102be0854033811700e21cf403ad48114a21bd41f893430e26324494f85430bde21b406280b705d22b7c27181df0ab22512038c067022e16b42f8815f00ca06640e6801f00e2039c03a407187ea17c410a81b90bba01942cd851512e620ac416882f100a496440195610396057405d855d2cd6119c12084a3090a03fc03884a109e6074c33386b1068a1b4a0e6c06702be045c0cc95730a09066637c94d1257e11844574117822e1cf40a5859310e5045e08b80fd02be06e42ee81fd03320fd42c996b102ca2a4c0e686ed0f461d2493c85d3262a119cb3841fd80ce16e40fe814b04230fd434281b90bba164cb58816515261bb43d19259267649e44168589262a4fc4233850d097507f608b80fd02be06e41fa814b039b019410885dd02ca2a4c3d1925924f220b498a93f108ce47640fe411782be019c08b9333031207340328a8f077229ba0e6c5f102be08540a38066831316e41e092d2822f17c40af821500ce045c2f8815f042a019c03281cd2d4206245488a6f2d3e13420c4c34b031107360af81b900ce17742f080650422008c4058a910a821cec1fa81650442)) (q (ReplayFast.packedGroup 6 0xda408b40d581aa0e0c1b49196834f05fc1b591791e860ae48aa417fa2b63cac15c9136822f20047eb40d5a0160dac7f6407d805a550a037d0cb06d643aa02ed1251e21005e384870d0871003e02e801700de003c0e6890a801f005c02e88e5002e0174124898502fe045c4e3899d03f201bc1fa800f09ba05944df400f801e017400b88e500de008c4858249130a045c4e38219043e1be4b93807d034e272a007c05d002e23940378023121609244c28117138e17c4010800f0436087c0b58195041203547cf839b1f31092602e8017022e271c03785f104320084007821f2d4623940b5819500460824101cf9f06ce3e5a0fcc405084a4a5c4e54117802e01bc02e81170ece272c39e81f91216091c06a41f9802e017403781cd8046239208bc05d002e01bc3b389cb039a045a03ed27f02ba4efc1f685c4802f01bc3b68065002e23d200ec34b094d005e0328021001e007400b83b300fa5a8c1e488a481ab017445e80d507a2271a06ac05d11ca0084007816b117a22ec97a89be80df09bc0374071851a2732037c04500bb01bc02e814d005a010404f89ab00e221b404f802d00821894310821d0042003c00e8613043e113c435899106b250c44ba406f80ba053401680410432087c003806f13022374011890300e22dac2278999084a11b2038c21d04320ad2037c05d029a01bc22d802d0082087410c81f880df0ed4037834f125101be0168041089e2dac10e8021001e007410f801706b250c4037841f121101be227814d0432087c236405d805a010410e8219001e007410f805d00de0fcc0008a532caa0db4124820308a60352037c05d0432087c03784530b8a092401680410002093403894b2849b087410c821f06ca3c92124c6250c2647e49ba86fe80e301bc229821f069a0df2037c02d0082087410c9423049201c4470405d805a010410c800f043e005c066824d04f622344d592dd14a6268445c80972caa238403783ff00b9093601680410be209340168041281a0c1213dc02d0082087410c821f07e609ec7928001049300b4007801d049109ee13d802d00820fcc10c83df178909ee016804107e6087410c821f225e0d9c85240d581aa508a126c3f3000109269a480d4848f10149b288c4840f00b40208751246e0ada0fec1fd17d233c420c8ce483fb07f420a951883fb302c20b8c0283b35c9c03a419f84ce067a0e6c7150499013e38a81872b66013a0adc20700ca07f2034c3cf18d1013e0ec80250e7a150c2d692c90e2a17b49269343260247c4361804f04fe01a2027c73d0e2a4d0c0ec85430b5a009498085ed06c2061c44d92e90e7a49340ad8483009e082a0adc73d013e1d32073c6fd131211ec32440b99a9e01ee0328b9a804b009430d80e6804b16b40c38617053a01ec0128e9901b249fa012c1cd00f60a7413d85ad0a86061c24687170c361864074824713260ec42f785c90b9a092407b815b06aa009417682ef05c202e2176c1870e2e091c2a185ad091a53c44c94247839a1c5c0c385ad0a860eb4709924e839b01ec14e827b0e2e185c07481870b5a0bb42298247278e07349e842ed80f60a742d68543030e1c5c1d79565249e0534a78424788a63a649e8407b84f61c5c30b8187048e15841d6807b08a63a6497d407b84f60d14201826f0c32186c94f93cd00f50a7638b8617030e16b414e82470a1617da14ec0cd05390b0e1ff83f307f22e4a14ed2bb03ee0a7413d929f069601ea14ec27b053a0b0a16cc2d921260c6c7b142d986420c547b2429d829a113c14e42c391fe09ea143cbc900ca2cca13dc27b0cbe1964369427b850e027c2d681870e2e185c1d783ad1d3206bc97d845104f617bc2e48e4129e90a1ea78827b8b5a150c0c387170cae0a1a103cb5307de2d420fec3f518b103a60c3818880f701c443c4007800e053403d802d00821d440fe82070d4a00b4a0f834f05861e1ca0786d32a6a0a0caf880e8840f1d44322802d246507f6003814d00f603340c3802d0082081c03b8c9d03fa0d3c229867e840f001c0168041029a17a4444400780f600b402085f1000e000422e834f040e550c6de827b05ae0b54777427b9dba0b6c80f420788ba0d3c016873111b5001e97480cd00f61ba42188187005a0104003822b05b20bb464e8a12800f033401680410be21cc42f1857526ae0d3c03a827b000e2d9c03b95f923b21fa47af407b840e0534974802d0082033403d8291085e063c277944d05db00b450982b500ee0d3c33f429184560b6400382b5203e41f41a7829085b308ac016954305960d3c3f0422b805a113c27881f880f70534974802d0aea4d5c115807b089e2d9c919877523b2182c30686812a0d01ee0168575000e41f49748143297608c43cd807b04fa4232115c02d085e49ac2eb81432b6d081e2f880cd005a01043a685e90ba608ac17c82b700ee32741a788db08a6081c0c7867e84571a944e99357045648cc271429d830e4bec2d68167101e19fa148c2230f3506262d6818884a30cac85c90a1062242520fec9472a860ada0f9d3570a6e58c436d8681246507ae4a3885b056d073670883ac831305a4b0d402d819a00b20a4c1870b7a0e9a0a3c1cd028e2e12096c3b5079e2e3a071c1eb172210745a4402d8882052438d802d0ee221c441484010312038c0f98899025a0d243a886f902de) (q (ReplayFast.packedGroup 6 0xb400c832f001e1bcc37c83c101b610f41ae816f1f4641840ca806500f6038c0ccc76b046d00a600c89130d0e0cbc14c802911a201f2014c9130d0e1b6c29789130d0e006400d800d0abe244c14c937b0da6475c09f401992261a1c0cc801929ca1c3401441cf9bae0d9c6f0419983320cbc0c0928302a6244c3438645001e4ee413486d283330cbc2dc819712261a1c00781cf053202340cc41cf865e16e40cb800f039e0666482800f033227f465643439bbe0da46e5432f8d0e00b404f8209264a00b404f820b06860cbc10440298b72003c0cc8a9b00510e8e0c7805087430e7cb5a439b9dee0dac782439183420832176c09f041602f206dc1fd05da036c204807b17e90e2617681fc870f2ccc03d8b5286ff245c14e414b80ca052c6c043778bd613e21b9cba100f62d021acc07b17490d5604f8bcf00f631a217dc9171baa372c1b98dde853f003c371922506220f84b7541d184ca0c4203dc07b03a20bec1aa840b00ca1db41e4829f06b22ada14fc71526861ac40328187009e21749aa8bb3112a0a7c51243598652074617d835503a20194220809f087a1dac03c95d107922ae217dc35903a2110421b83550766019494b82fa86b30d541d980650ed62e421aac35507660744220809f047a1c341bb843d1532027c032835886ef0ca41aa435987922ad21aac3cb00ca027c5de42fb8eda2e3a03dc09f05f601943b58b9d001e228c3b6807a865f16e40078a9b065e0664014c02904a50cbe34385188657059c4824329801e228a192c31d0ebd0c5e6a682fb80ca2e62178c36f05870b0c00042eb8c6a473a163c82122f20b1c79142e189220b82174c61509960c92170c34d12d10b3e1e183fc85670acc9fc42ad85660ab20f9c2b303e507ae15981ea80830e1c020402d805a0102004c2b300110b2e159832e85570c5c02040d181a20102154c2b32715007600e804085230acc91b427b8566205a0eac2b303a909861599542827f04fc0204251856658fa118c2b3246508be15996c6845b0acca0d42278566503a112c2b3283d088e159922e842f0acc914421385661e1a0fdc2b323e9073e113804083370bac020417f85e201020a4c2e90081034e0698040828f0b8402040cb81960102096c2b306a9045e15982a881c72e641ac8b8c819f00b4020814d022e02a406780e2822f480cb6c806681c705346ea8dd7005a010405e901306d6408c3a38aab0595033e166837f06ce3ea49019066815340441bf8367097901de0a6805d00ee00b402087271b7a2d9a03bc14d005a0104115845a80bb01740a6809f089e2dac08b80a900ee001c167846c80ef02a408b80cd00ee2dac227805d029a00b4020809f08da248c067812d0446404c1c8836b20461be403a80e3170904b60a6844f16d6045c054879908d9033e236802d00821e6411190131dba0e441e78831025902a608b814d028e1b8c054920300cd02a60a3861d022e01dc227814d005a033c0a482ab0151033e0a386e3022e113c0a680ce828f045c03b814d005a0104748801b0552284a08bc07716d600b410b822f2c9e045a067c067240605bc4e4815528d615ec33f40a9805a293a03bc0cd005a1c9c0a68c9d00ee010c03ec067244a02f203bc02d0e4e2dac02e814d00820a440168c9d00ee1edc227814d00820d6c125838880bb053402e802d001e01f422780cf01521c9c0bf40cf819e039203ec02d00ba053403e87272abe003c020809f04c207ec109944d06b60bec054819b2942073c1b9814684270ca402e802d029a09840fd809f0426033464e4213805a1c9c007804106b60bec0548cc106560cb411241fb805a033403b417f872e02f202ec14d005a017422784ef02fd07e613d90a306d642ca0bfc05d029a113c1cb802d0082557c5098117829a00b4020809f245e1c740fc82312c7e1cc42b1872f03f6035401a82c70ada05940b188fd15690176016804104a248bc10b822f2c7e08b46de85630c1e003401a8e9100ba084c0bf811714560ddc15c882084a30534016874a844b29140118a10828f092c3cc814704a2008c1128cec81533274021938b279605ac0549416872f5134261835a872b2724a5643938d3a0c420afc86d02bd0e364368594842321b4108438790da5c320f6c86d03d9034643680d0818b21b4062437990da2462081c86d020506d643681b486db21b4249436590da32fa1afc86d116d0206436808086a721b4457434d90da4ae2134c86d04d10cd64368334869721b4962434990da4dc21a2c86d07750d064369300867721b4b7d433790da5a02199c86d0dd506464368190866321b4ad0432590da2b7a057c86d015d039643680e4864321b48ef431f90da497a18ec86d25c10c6643692b0862721b4433431190da189a182c37d13b62b8c5f142fb90da141a098c86d0262033c33642f3876a0f3c69642ef8fa60ed41e383cd15f10bb606d8cfd182d080e105806780ce0dfc1d040bd84060dfc05e406780ce3eb216ec7ab08fe31aa15bc2b716a60ed45c342b7878e0ecc5a7429d853a28a4706429d86ce0e0471c428d86ce0e04796427fa4a64b8c0b7427b87020d9c89d424d9516215a124c21b05760b1c5a5405d8492208402e854d10c1092615d82c7119507e60168574817f07e410d8369017e3f2210dc2dd1e1507e640082bb058e0da478b41cd82fe) (ReplayFast.packedGroup 6 0x1dc03a8a0914462a04067873b14ce281c519842f028501d603b8009005a1d4c3b38007069e01d451291e30d0e0284074c9350da501d60038075127e05841db8a0a819f072c50440af8d3a1b4a004c0af0012003c2a540af801216b4ad18543005a003c0678a23153a0c9c381814d00ee0d3c0cb8a8108b61cec20281d5030e4bec0748a672b824b9443497130eae2a5435893f5299a02bc08741d5877229ca067c0092b4616b401681d50ece001c512832700ee0d3c06740098012294c11487670012202c5118a9d005a30ac40887e715020b8c5334009805a16e410f8a53064e053403b84310472002210fc21f14a6288a10fc02d0be2001c03a820114320fcc000800900ed00d601a8d4a809b087c02685430b9e151c2a48581044a027c81c802d02fe14c427084b11d2205cc8f6820d068508962e8874c843f14bc2e784da840b08140aa85c4842f37e4001405d869e0172109cde71baa0b5c6f142079c7a36ec16a8e04822f085c1179227022d08062dc8a9a83f303dc7ac41e18c2a25b2072c6bf0d760c7a045c471185259c423b86f509960c42040c08b010203920e6c44b0001067e30682e8833b081c17b4089819a02220bbc537055502661e58098827307c41c64059843a0162097c2ad05c9049e10f86e30621047639e800f0666520437183f0821f17ac1b640558e1e0152085c769168d040e35f91d9265e4c0c239810303c101b607e80ff00ca01b2080cd7500ca2eba07fc5f3106503060608df31c0a0b446fd40c181820b2416b8e2a818338f41668e20817f0af448f8e3d058237ea053c02316a5028605090390522089410981cd042e138a051cd2f00f63002050c0a1052208943228213017d0286116821711d5026603283b3171d01be5d380231b0d01860b2954480b3194c1c9403f877200ce6958023170d00be54680231435004603283cb0271001617382dc800700142e2836f0006404c0a685c4800b1714019812f029207e424d8b4d0c220d1c00190d3005e4334002825504be09dc84b8e271cfd00162e2814903f2126c5a690d3219e18cc0029097007e0c0417f80111ed100fe8678059108e1dfc90c87df0bf60ce47b484450023404c00890c8800b433c34982fd00b2211c3bf87c124321f7c1518339000a0ecc11d402fa19e1a4c31982790e4600fc868802f212e0bf40cf864f110d00be333849b219e00bc07e806113ce3da2030c11d053253a2017c6670936433c016809f001e00bc338849500b2211c90c85fb1ed2029ca748061015e4ecc92480f105321ccc13a8391074a4d2a02cd1cf219d00fe349803e8067000c05d803303f2248402c90cd00de0264868402f805e20f204cc64d219e434c39180a30c660d1c4b78913239e211c4259219107e29649258669212e09f473f84951c2101be00190d300b2433439180bb006624840fc90cf0c661b3403791cf109620fc153819f1cfe235484b40598006433c01981f90d2602ec49080a30132016436590d08133434c319921280b3487c52c8f69243a425a019c0030b8a433c01690d3013e0d1c0a38b4d0066434402c90cd013203043bf87df014203f40859013072239fa060c69129d6434a050c33f067a095412f830f212e5c2c7b440998b8a051c2268b4c80b3433c348803f8c664dfc3164033800600cc86990cd0e4617140a38b4d04f21a7401683470e5e113463582990db62b941588f69134604040478a8e806717140a38b4d0006433c01690d3013e0d1c22687210d9201bc087803f109a213c3bf88250dba1f7c3b880c1067e008c13b90132a6e39fa001c003025e17140bb85b30c6e0d9c1c08347053a00cc8af814703f21a4c02c8f8701323aa4138855b12861efa04cc913024e00f41b383812bd206740d28099221a09643dd405987020d9c2d9803322be00b404f80a101fa03fc02c40a192de00b41b3838101420f341e383b5079e2a3c3598a04814311e4050831b231e1b348cc4033805a0804019809f0216016683583911d5100ce31b826b29be1ef436e803300b1080631b826b29be1ef436e803301fa016631480650181000e2e281770b6605240fc869309362d341358611068e18dc1b38381053a003c44e88471096486491585fb236e00e4a708f870006463475484d900b20a8c18184d7015e0bf48cc85d9221a47c439f94e90cbe1224188417786ce0e040bb8b4d059a465a0bbc5c506ce0e040bb845520d505de1b785c4827704ec1c083671c7504ee707836b1bf104be146839a823706dc03283ed23821eb492c92e515264c6408d815d013e00b46a5831725ea386a08dc09f07da00b49df831681c738041b38e3080a700b437c805300321bb403f82b7013e038c0b2811b0bbe164c1198317047a4e3492a9560823701941f696b101d630ea071c09f076a080203fc38706aa019425a40538b7200640c380c30de61be43a3811b005a027c1059325030e1c342dc805301c606ba029c187005a00a403f80b71b920ebc40d843d00a6236208dd3250e1a476c071ce990f9637240bb40c3ac6e0c340d74029827604bc4904027a9aa2b8cb8a4019805205fc172802d0032244c343832f04aa1c6c37686db0a1a038c2d185ab05be05bc08d818d1f4e3ea47ce8f9b1d923e940618301004e3d1472b8747240a51dca81411b813e019403d823315465a4c08d40e3813e)))) (q (q (ReplayFast.packedGroup 6 0x1e443c94dd037204242f7806f237e1e941a495450ab2155c32b8341022a1b249ea411589361b5c34d84da8213027c016808b00f2003402c891b0086126c3a392170c7a003c084801f0416073c8df96e90bb213240cf9665124e0964188835f038a1b7c1a283bc8213015c02c408b80b20564006891b0bda1d1c8df96e924ce010c0a4849b242e18f4376802d001e027c1f6833501161a341f2805704164764062966509820ccc3ad843701ee0de41448ad902320454084880b00f606ecac18a1a811700b402b96e924ce17b448d800f013e082c045819f02de2de412d83bc82b3003402c802d2666075448d87470bda46fc0078043069218f40a4849b242e027c34483e5001e4ccc01691d911de031419987cb29220e643c481530722079a02cc00d00b2038e2ea81530e6d016602c80e30c7a003c3a381470d960312071c059001a485c016809f00f221e44b789130d9e074c071843d01e70f3c03740e3805a038c117818f074e48740f740e381b603cc2364059801a485c016892100b217bc2c385ed0b0a58bc2f685ef2a2610ec07140598e8e18f405b8c972cde176202ad34300b202dc02a401d82d20caa006c00d003a294208fc6f10b2e5ac2006c01d001e003434080978cf20d2a006c01d013e00b403c8879001a025c12f400d803a027c016887900f201441a3927f012e080c25287811d220034b8388ee812f027c086405f813e00b443c8079122625bc0868202803b00b431e801d012e17e437189172db2489437f815700be00b44898004812f027c0168097003a01e443c891312de0bb4086c06f004601a204bc01d028e18f4016800f012e5b643a392670d96244c4b783350eba076446c868d051a15e42c6870f063a134c9b481c7035e1bfc8f98904812f1c5400e86cb2685007631e800f003a1b8c3a3835d012e17b493381d12c1d025e016801d0bf218f4371835d0dfe245c748815700be0d5c04f83ed012e01e4a6e8105817a04141e882af1b1502f61838b14812f00742fc863d0dc61bfc48b8e9100361d1c2f7824113f6248404b96670d1a13544934097803a18f4371835d005a17e42f786ff122e3a440ab805f00360904490874713f6003400a84d70aba16a405e8159012d02f62f786e31d22055c48b863d0dfe0d743a385f9001e0a4c32c839f068206cc0f48361023e0a7a02fc00f013e009408988b10b5a06bc1c5819f0bde14e200ec63d005a027c00e807910f21d1ca6e81b9017a043437f95450dbe0a74b3b805e853b027c0afc3ed293201ba05ec09f005a21e403c80bd005a027c104802300de0f4458a410d8a8600b400788b10b5a04342f79369030608a40c48657035e2414041838a821b16b404f805f030e14e4012838b035d017e058843b12fd007639e85ed001e0074490805f0dae1ae42a2810c80bf0074490863d001e0cd439e85ed005a1b243ae870f063a1bfc350823f192e077c05e401d8e7a003c00e94510d720bd43ae84d92ad1007631e800f066a1cf4933802d013e0c4418e833b06821d74364801d02be017c05e415f8baa1cf43ae86c90bda151c016825b09b612a41f3401d9f721cf42f68547045200b4007809f0bb2007406984d705da4ccc146815f013200ba146c09f041a02f2138c09f087602c4105847c8407027c1014229a37e08a2134c16b0471099e8f681ad095e54444be4229845224820acc5ef00360564120892100520c2a11dc34713460ac209dc09f027508e604f820d00cd01461a380510746061c12f414583065902008c011028908be032809f007f00fc0374217813e019403d8b470eda08ca06ac0d5042e0b4c11d422d814208b411c4217845e15b209dc2090007085c81183670276000a12fc09f0412019a12cc09f04161302098c9fd001e126c1548135026109563a3810d816e043210bc38106d6085a11dc71f07060da48af4239858e0e0c4008fc88437069c5a582bb1256086a117c38306d23cb2116c0a1045a08bc40082bb07063d0a117c0a1045a20841c18ecc845b0ae4169915507063f5c1b5913702aa16bc02490390f1605cc0d192a4845302d490341138dfa1bd40128310821f008c0328c151a5a043c3b740e18282044c004807b01c10896634806516b1087e2dc823884333d343a640ff80ca065203ac219043a0b12039c0fd01fe01ec404406d80da03fc03a810900ca01cc42f41f788860002017c1c5005d076618c88b3063a1d720eac1d5078e0f2c1d98c5483ab0bcc63583b9189d072e10580a7814e31a20e2c37102db14546b7400980122a420b0c00915220194513414384ce09f473c410f821e104460a841d1a59043e2088d4e81c3002451b40cf80ca0024513407580ea002450680cf14164fac50481d913f1033e0048a0d25d20ee45004075940a01944fc400984de0024032876b144500260048a79001209bc017811514362a34067880b0b2601d43a9801f0e761ffc37396b0819f01d4004826f0ea6007c0fb8a7914de00bc50d9299022901d6004826f11221d4c00f854b001228143a9826f003e05b4004826f0dda00bc0048a05101601d41f68a2f01c2286a03ac009140a202c0b1826f151a176c3a886ed038a204407c8075145e4e3c53c4075801209bc0174009805a002403a85f100020c9c1f98a1880eb01d41378a2280eb0024016826f064d0026004802d013e) (q (ReplayFast.packedGroup 6 0xb414c8295011e0e7c176407d80aa1a74007812f14a10156006801700ee0b94021801a809701dc006801705ca010a006c077001a01f499985ef05ca022402593ab0dee09542b98054811301dc006807d266600b4083407d80ee00b400c800d02920a6c04f83ed10f201e43d9802300de53746c481b90e06098c97288692e2659ac6bd401b80ee051c369400d80ee00344d1816f2dd202242a1809f005a08241728147127e010cb6681d3053223440aa81cf0481003604f8077005a082417282fb001a00642f693ab04aa097a006c09f00ee00b410482e5001a01f400d8077028e23a2044c5ed0482475c49c406190f201e4030407780ee020602e836e80ef16ec1b74063801e05a2028c07700a2018c90180ea80a300b4028813b2406097a028c0771266323c1bf804b0086051c0168089052a01444d1824080a3003c028834704723a74040408980ee012c02181470112018e0318346811327241ca803d2c3e025203bc04b0086051c016829903a9018e1ad835d003657aa029c22502ea1db4053404b805a005c00c873d27521a74158801b06b608ea00cc053013e005c00c804b0046018a025c04b0d0e01dc04f804b005602245d28017003203bc004809d173e14542199692813b4f741db8b868097027c044801700960062044c09f002e0f24039407786a232ba039c065156a1dac55c402b859e2eda00cc019002e027c1f6802b044a0a1c1c380b30bba04c4b628ad08057014c00c801702de0fb4015815902620f345574053802e24fa015c0530055006600c91e280c7019458a83cd076e089469591e30b461bb42c885ab1b025ac418b402b80ca0bbc13780730412018c033802b0dda065449f8f971f3a09ac03f407380ca012a031c20917c5014e007805305de1c3403185b10a4a02b2031c05305de473403280010eea00ac0ca94d100c6319c56880a717920d542ef8593038608240db88bb02f2048476480d71f3a101469b806b02824a5c004406380ca0f3407782091f3a09e413b8fa7127a395a029c01704de0002025c0ef079a029a024c0af05ed00ce3489150805701dc47f870d002e00ac03b836f0336012497a828d00ce01f43768157009601fc0299297251a0f1c01940538de61bdc3a3891706de066ca718dd915c21cac32b812704ca2362025c07706de066c00b802b00920a3403385f90e8e245c03e800f072e00ecb75806301ca07949c383650da101263868017001e05bc4d185430b56534437c804b0e5a51ac08a87491312064432b887c806705bc04e816100e6063472b402b813e11541064017805601dc00b8052804f25bc36d4017804e00ac0248017030616e403b96d90e1a4c943718e99122e099c06c4027802e01240c981f1004d005e0ce8017019a16e4007803300a60224198815326d100ce024802b0b721c349928187075a19647218dc90df2088200bc017033a16e454d80490056027c03b80530df22f743e5824f031600cc15b40178b722a6c0158e43005601dc0248053002e0c340ce809f0316038c21c897e833b012400783c080ab1c2402a932680a701241b78052802f060c2f78049005616e400781a1007a5b740f68655002e1cd20ccc20b000502c607180b0826301ec0cc4033813e019401180331b120c5c3e18d8081c7104c03280230066362420f831680931cbc9718707001e0c82015c5b9009200ac4a892e30e5e28e438381af051e0d741a3401986de0062015c049195a053402493b90b1a07d43438cad013e082c2e086d300921a1c015808d277216340fa85850afe16e42d18cad2d5e32dc10f800f063e47c421c81dd062501268f180490b721be43a3813101c6012437c85b90e8e04c410f800f063e132c27183e5009629fcb6e959a8093087c00793b90afe16140d381b30e521be418f8299009206720d9c21f001e06ca0d3d3b9043e003c04681a703671cbc341834a834f16142bf800f0df20c7c0cec17302a6067a0bec56527c505a639e8324825f1bd437e831081ab028406a812f0459045608a8dd682b3027c1ac8232828701ec60e411fa96a09cc0a1410b80f601940858b48823304640d34031838233e40188d4c8233092410d836b05a60b1a08acdeb06ea3782059c0b300f654245e340a9a55210d40c78312800f033450c802d16ea0cb408c811504de2e64003929f14a201740a680a10151046608f91e30232047c1a78687005a1b4c113819c823f2d441378b99000e0ed45c24119869e00b40a68481014208aa08ac26f041d03f604f80f980de0f44077caaf00462c5202cc5432cdd010e0218a5100b103ae0d080028117022c0dc80ea811703bc59e405980b200b404f807929ba21e40dc8043001a05741f687490e721cfc74c808b1b16361c60a85e50bba10949df84dd00061e7c2b5856f02fa082c07c87e710ca207407e81d707d21d5c27587ce811700b402c8043001a1d2439f8e990276027c03c800f01160454aa283c50b5a18fc29b8601004a09c208ac09f00f2537408f887882130fb4a4c408b805a0164021800d0e921cfc74c813b0ba6027c03c94dd10f206e400783ed09c202ec24d87a5124e551443e85ad1311016604f802d10f2008c03c806f0086003c3a4805910fa19e40344059813e00b443c802300f201bc340806880870034016800f013e0fb43a3805901760524021891b0116) (ReplayFast.packedGroup 6 0x361c60a8d7d19f6037c0be401b803a00a4016801a803b009c00286d30db6000c014817f005a027c005800d0a5613ec018400d801600a404f802d00f20034105801c801b009c657400b805200b4013800c800b000c0028283006e5b82002c0030c8200a402786ed000a1bfc90587470dbe002c008c029005a004400dd333013e026401f4011805200b404f83ed042e022cb0c83ad04b6169429f818d25d60042005c02d013e01e443c801f29ba06e4029800b00ba0ee400d400b813e00b403c94dd2a8a007c43c83ad031e0152002c04f005200b4007809f07da002c03c86f529ba012c0028679025e017c02c806106ae3a6429c810480c300a4016843d074d0166001809f00f2537443c864100b2003c011806f01fa060c6c48d730b5a04e40d781b102c2485c1d383ad0f66078c0ef8589027a21646bd405f805a027c03c803f005a017404f807910f20ee46c5811b1829017604f8079061208f2002c00304da0012005c73d00061904007804f00160474062404f800619040278029005a027c528807910f2007caa294dd0372014c02ac1b90bbe027c1f681c929321e7c3d18d8b1b0e30543f392790e76109445a4053813e01e4aa2815f10f1014633c887c809f003ca3a80970469012e00185a90d121e3a021c09f02863602014c027000600a402180d5029e1b6c36980030462183430588f28087000c81c802704a2010c0f9817a8087009c00180a1001609ec08c40298006009c0508a50804f0174001836f0335007e04f801900c1007621e80db100e07e2001c01d0006012c016800b013e00a400c81d3008625bc0138921027e04dc063401d803a012c016801f008600a43a4873f009e3a64101805f0019013e04f801f005201e4025802d10f2000c086801d009600b404f819880530074528401f803a012c0168017003208e4384827e800700740258003008600b452880188007012c031801d009600b4005809f000600a41c8820d04160d1c04680830306012c005800f12261b4c49082950db6252c09183128007007c00e804b005a019c001803d02aa09a4041801d00ce000c0aa804b0016003c48980411241007e025800b027e009a00ec04b003a01440218537004d0076027801f003a015402580510086014a00dc09f07da361c087801a80a71cf42f6804b005a244c36986db052a0a6436086bd126a12b438a875f04ea0e84176404f803e0074025805100864ccc48980e8803f0074028801f009600b499981d4803f012c028801d003e0154016809f0416012c02196cd15c220d439e804f2c1e541446a8214803f1bb4016801f00fe047411f401f813e014a00ec0510096010c00e801f00c7244c14c401f80a2027c025802d00f2010c00f401d80a2027c025802d00f2010c00e801f83a603cc025802d013e082c21e80db202e09cc83d401d80a2027c025802d10f201e43a3801f00aa010c005800f07da244c04680930106248400683450176082c0318ef92a8a16b40d680cb0039018e025802d013e01e4a6e8879182a361c08084fd0f650156025805500a2010c005891312421b6c297873280ab0144025802d00090146025802d001e0f0400c404b8102002c1b7814d0569009604f8d87002e2c5200dcb4700f62e9a009c11d14a10036006809f00f203e2006c09f00f2003404f83ed2a8a21e403789bd29b9003604f88790596027c03c8879004636240c181890b5a150c2f7800f0da61b6ca6e86b109a208f4012800d04da14b443e834123e206fc0de89052ce60914b3f8196801b027c43c802300f23624a6e86b109a208f40378183031216b42a185ef0016003c15f800d052a0a64122812301260c4c04d83a506ed003604f806880170034005801300ee0b940a3804b003627c412b403184160382006c00b0026003400b807705ca051c021859d0c46006a005c00b001a005c04f807900a2027c03b800d002e00b4037800b10f253740118d890e061cec03b802d0016027c006801710f206e4028802305ca0a6c1f6804300361ecc01886b1073a098a028c00b001a005c03b82e5005a0a6c04f83ed00a2022ca6e80550466361c6c496090e061cec09292e5008621a4b4e801a80ab027c005805100ee003400b802d00aa022c172814707da018c3b382370772526405195450a72010c0ae86db0a1a4422031c09f0016014403b800d002e00b4a6e808b05ca051c14d83ed1b16305421281250fda010c92e82990f665c64047816080ab002c006801700ee00b404f887880a3002c00680170215004e03b802d013e003400b81d30017003400b807705ca051c04f804b0016004c14a859d02ea01dc016801305ca002c0a3804b001a01540c183eb052a07c404f859d03961db4112401380160144305807d009601dc17281470026167404e40138016012c03b82e5028e0a52005c0510c1601f4307804b00aa53e439e800f29ae475c009800b269a27f4129950501521c5404483aa80a3012c02a94f90d3a1cf42f6800f00c602dc8eb8013001602d464b89fd00a25414054808925510146056807705ca02bc028805523ae02dc39e85ed016a325c4fe869d00c6012c9998089013902be03b804b05ca051c2ce40ad80ee01548eb873d0bda003400b82e5028e0164114409d801a005c03b802d07da0a1c1c3807b036e31aca4c8c668113003403b82e5028e))) (q (ReplayFast.packedGroup 6 0xce000805f00da1a1413e8fa6804300040c680ff00e6058c015401f922600cc00780050d0e1bdc02c86f9251a486c02540038002000c2dc80050de60ca400f81ff12de00ccb1b80c3030e051402b80b1001a0dec01f401f800a1bdc007801f040206d200fc001000616e4030801f00422f740018061003e00141f2804a8043001437c817103b60084002401f800a1a14b508063010a00e4b6c801e80732b8ca15803880c7017c99286f900c61f2c125811e80c700045ec40618002000c2dc80052c6e0c345ee4003801e1a1c1a98913000501260008ba900463622009c01304de0182012c001003a05b2009c26f0002012400981010ece005c6bb401380022e7c0128d270026044467980012cba1eb49729259084e26dc2a58d710a2e351a012c00100c62e7c0098111136e09342a58d71004a22ec5884025800226dc4a893250dee19d40124063800226dc4514061800201243b6876b00ca2ec41948100809300040248d7280bf0004137815b001901760008cf900462dda009c0010025016e01982b3004d0166001834c80af061c0c08362805f04d4017405580020bc2024c0651759000613780008007000c0244053800601d2027c0030181012e0018218808b000c0e640438006084a020c003017d00fe001828a807b000c0f5403b800605da01cc00306f900de0018e928067000c3824031800636d2017c0031bc900b60018e2c8053000c17c402780060b12000c003000200b2012c00312d9004e6b98023173d001e0018013000e09bc16140078006001a00dc0030e99001e13780130003000419383f3000d005614b8388802709bc0018751253e006c00a82f900ae00b40078281002606ac010d225003d004e00180010416004c7d18385202d007e0018070803709bc00d8003001e0a0200dc0030e9a1d042e585d10ea24a7c17c80d301960b14016801b129a1b1c21e84390c16186c0c789130d9a0844a2d8555278203b42db807903a601bc1ea80ee8037000c94f802d087a006c02d80230645006e001802d253e10e417c801b002a015c162801f00420c6c18a8001122614bc012802700520e147a3402980060004099812b005206a40364029870a396a013c2d902564032012c003073e01c2010c4d901a6244c29786cf0042439c87790f105d61a4c423884b243213fc6d58e8b02520a147b68845213d0086001800100420e148044021913a212c9158385200a3ffc22f80391cc609741428fc6803f000c00a8001003e3f641c290b0803f000c00082f909b2005406982c5122614bc367801f215a42a4857862b0d221ab442584ff1b5639ec094828505b1007e00f83851fad007e31b86910d5a0e144258fd51fa248ac01c845f04ba39741428fc08037000c3a6873f0e821d4494f801505f2015c016945b00361b4421e801f10f201e4011802f008a0cda00dc00329561d4416282f9005a244c36884391c060e3c00d90e92156426c18a87b3003f4bd434293c08037000c000801b070a400200dc6370036211c3e09219070a3f4c7e290030542296432882428037227401986ac8033300c1fa8b3c802b000c17c80150032000c007804101a605cc37c801b0e9d0066001802d00320b141378913003e01bc1e780a6803f000c94f807880371d042e581731d7216b4073818505c221f200cc00305f200540078041005a015c137820b01a60064002816b2d0e0f9200cc003058a244c007802d05f2015c137820b002a034c0b98eb908d216b4073801903c2044a00cc003060900561378003253e000c0aa81510a92005416282f90196015c016801b0bde007c4898019004203d40d5803b087208340d1889b040a059c1d287110dfe18f408f81d28043000c0108280803305440a98549004200541c88171003200ec297945f020616fa00fc00302a600842a482f900ae032c00a8155003617bc0cf802d003e0d4c106401f8006008400a82f900ae00eca2f801d80060a0200dc003005a082c078843d07b207f481f901720fa3d6434980a50549006601e81a50129005e001929e8027000c0fb83888023000c10382d705b636c2006c0030001002e00188da800b1d44001c011003600340018005127a002a008ca51004e000c002893d0da61ae4007873d0d7a0d044a4801b0dda1914905831d00210036002806b005200b404f83ed002e08cc0ac807b001a1c6c00c80250e7a0484b948042801b027c014802d002e08cc03d80270006001449e86db1b0e004c021851d0019004e0ac809f046606dc084400d804e000c002893d0da6004c00640178052009c0018005127a1b6c28686d30d62007400b80370d8200fc35c86bd0e7a00b410b800f013e0d04018801e807f1cf4016821706e62cf45bb80df0116091c2b281d6806f009c0018005127a1b6c28e801d002e000c002893d001900760138003000a24f436d850d005200b404f801b042e007443c80bd0ff2537200ec0270006001449e86d30d821ae435e873d005200b400d8217013e1ac436d850d001e0d0400f853f031a1bc49d04005800a006e014802d06520062002c029005a009c04f80050da61ac400e873d0d82006c10b8247006e2e9459e8373112a32bc50d4037813e00a40168027000a1b6c28686d30d620074360801b042e007c39e86b9001e1af41a08031805200b4045809f07da52640a5401f8172) (q (ReplayFast.packedGroup 4 0x98414880268007005c000800700050006006800100120fd4011802c8013005c022800100ba0ca4024801b001e0024008800b002600942c985db0bea20ac402801d01f6007a005c01b008a00442c985db002e000402e8055000a1bb400180bb001e002400e801f0a260374b49805f0122002a000c01b00aa00143768017000602ec0228329001e002400680010032008400894f3003a007a010c3f502ca00b4a0291e529ed006e00b800f0a960114194800d00560fd401a4017802e0034014807907ea008200ac96f000f001c29b945b0035002600b80cf0011000600080148033000400c400980020022016c001062d00a6000887880430004a6e401f80022e82008c0011749002e0008aae800f00dc81c8007005200c4137800d0022045a003c01f000e03240108223001607ec013400b826a07ec0054021800e0d44010860d0c8e016a010c007003e13641a886db00a60142003d039008e00f402384b3000d007e00084d709b2011c48a801f0afa15242a1802d009e0104010821d0156001409689052782021ca334021803e0084016c543009a486a010c04f026a010a00fc4d704de4c0c2ec9039005a00bc00090390bde03dc00683f9100e371c16b8dc08007000400180050df20ca40b7803b003e09bc106800d004200cc72b830d17c1) (ReplayFast.packedGroup 0 0x26f002e000c0008015000a001c02980d0800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37572 : (runProg 6 (evenMask 217) (s37572,get4 s37572 0) p37572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R Z7279 u118 118),(R u1 Z3 1)⟩,⟨Z822,Z4739,Z822,Z822⟩,⟨(R u126 Z1560 126),Z5257,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R Z2486 u128 128),Z6320,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z173,Z3990,(R Z7375 u16 16),Z173⟩,⟨Z1018,(R Z4854 u93 93),Z1018,Z1018⟩,⟨Z1781,(R Z5421 u87 87),Z1781,Z1781⟩,⟨(R u120 Z2667 120),Z6784,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z356,(R Z4200 u87 87),Z7507,Z356⟩,⟨Z1151,Z4999,Z1151,Z1151⟩,⟨Z2041,(R Z5554 u87 87),Z2041,Z2041⟩,⟨Z2999,(R Z6942 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R Z4470 u93 93),Z7702,(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z5112 u78 78) u87 87),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2234 107),Z5774,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7304 u16 16),(R u65 Z31 65)⟩,⟨Z883,(R Z4762 u78 78),Z883,Z883⟩,⟨Z1586,Z5302,Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z6458,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4040,Z7411,(R u1 Z195 1)⟩,⟨Z1064,Z4902,Z1064,Z1064⟩,⟨Z1858,(R Z5455 u93 93),Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R Z6825 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z4254,Z7569,Z382⟩,⟨Z1167,Z5028,Z1167,Z1167⟩,⟨Z2080,(R Z5658 u93 93),Z2080,Z2080⟩,⟨(R u64 (R u28 Z3065 28) 64),(R Z6978 u118 118),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨Z602,(R Z4518 u93 93),Z7774,Z602⟩,⟨Z1400,(R Z5150 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2250 43),Z5861,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3452,(R Z7179 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R Z7325 u16 16),(R u65 Z65 65)⟩,⟨Z960,Z4790,Z960,Z960⟩,⟨Z1625,(R Z5330 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2552 113),(R Z6616 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4096,(R Z7430 u118 118),(R Z271 u38 38)⟩,⟨Z1102,(R Z4926 u93 93),Z1102,Z1102⟩,⟨Z1887,Z5488,Z1887,Z1887⟩,⟨(R u120 Z2821 120),Z6872,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z400,(R Z4326 u93 93),Z7599,Z400⟩,⟨Z1238,(R Z5066 u78 78),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5699,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7027 u118 118),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4568,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u28 Z1421 28),(R Z5191 u78 78),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2306 45),Z6112,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,Z7202,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7345 u16 16),(R u65 Z126 65)⟩,⟨Z995,(R (R Z4815 u87 87) u93 93),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5370 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z6758,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,(R (R Z4146 u78 78) u93 93),Z7459,Z321⟩,⟨Z1123,Z4957,Z1123,Z1123⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z5529 u87 87),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨(R u113 Z2924 113),(R Z6919 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z472,(R Z4376 u87 87),Z7652,Z472⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5090 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2205,(R Z5737 u93 93),Z2205,Z2205⟩,⟨(R Z3261 u128 128),(R Z7065 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z756,Z4672,Z756,Z756⟩,⟨Z1481,Z5217,Z1481,Z1481⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3566,Z7230,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R Z7287 u118 118),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),Z4746,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1574,(R Z5265 u93 93),Z1574,Z1574⟩,⟨(R u49 Z2505 49),Z6338,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z4002,(R Z7381 u16 16),Z178⟩,⟨Z1025,Z4861,Z1025,Z1025⟩,⟨(R u107 Z1818 107),(R Z5426 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2673 120),(R Z6789 u118 118),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z363,(R Z4212 u93 93),Z7517,Z363⟩,⟨Z1155,(R Z5006 u93 93),Z1155,Z1155⟩,⟨Z2047,(R Z5569 u87 87),Z2047,Z2047⟩,⟨(R u107 Z3031 107),Z6959,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4480,(R Z7708 u118 118),(R u107 Z551 107)⟩,⟨(R u26 Z1326 26),(R Z5131 u78 78),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2238 107),Z5782,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3373,Z7137,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7309 u16 16),(R u1 Z36 1)⟩,⟨Z922,Z4768,Z922,Z922⟩,⟨Z1590,(R Z5313 u87 87),Z1590,Z1590⟩,⟨Z2522,Z6476,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z4054,Z7416,(R u65 Z225 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4907 u78 78) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1866,(R Z5461 u93 93),Z1866,Z1866⟩,⟨(R (R Z2757 u38 38) u56 56),Z6837,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z386,(R Z4270 u93 93),Z7573,Z386⟩,⟨Z1201,Z5044,Z1201,Z1201⟩,⟨Z2084,Z5666,Z2084,Z2084⟩,⟨Z3080,Z6987,Z3080,Z3080⟩⟩,⟨⟨(R Z612 u92 92),(R Z4532 u93 93),(R Z7787 u118 118),(R Z612 u92 92)⟩,⟨(R Z1408 u92 92),(R Z5156 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2270 107),Z6006,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3458,(R (R Z7184 u16 16) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R Z7329 u16 16),(R u65 Z69 65)⟩,⟨Z982,Z4798,Z982,Z982⟩,⟨(R u64 Z1634 64),(R Z5335 u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2574 u118 118),Z6718,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u102 Z277 102),Z4110,Z7436,(R u102 Z277 102)⟩,⟨Z1106,Z4934,Z1106,Z1106⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5494,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u120 Z2872 120),(R Z6901 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z404,Z4336,(R Z7608 u118 118),Z404⟩,⟨(R u120 Z1242 120),(R Z5072 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5710 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),Z7040,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4580,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5198,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u109 Z2319 109),Z6160,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,Z7215,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3882,(R Z7350 u16 16),Z139⟩,⟨Z999,(R Z4823 u87 87),Z999,Z999⟩,⟨(R Z1752 u38 38),Z5377,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R Z2649 u56 56),(R Z6766 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z331,(R Z4156 u78 78),Z7476,Z331⟩,⟨Z1129,Z4965,Z1129,Z1129⟩,⟨Z2006,(R (R Z5535 u87 87) u93 93),Z2006,Z2006⟩,⟨(R u113 Z2937 113),(R Z6924 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z500,(R Z4386 u87 87),(R Z7656 u118 118),Z500⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5095 u78 78),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2214 43),(R Z5744 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3271 64),Z7071,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z773,Z4690,Z773,Z773⟩,⟨Z1490,(R (R Z5224 u87 87) u93 93),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6280 u16 16) u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3591,Z7240,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7295 u16 16),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z5271,Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6356,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z4010,(R (R Z7393 u16 16) u118 118),Z185⟩,⟨Z1034,Z4867,Z1034,Z1034⟩,⟨(R u107 Z1830 107),Z5444,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z4228,Z7532,Z372⟩,⟨Z1159,Z5012,Z1159,Z1159⟩,⟨Z2056,(R Z5576 u87 87),Z2056,Z2056⟩,⟨(R u107 Z3041 107),Z6964,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4494,(R Z7723 u118 118),(R u107 Z558 107)⟩,⟨(R u28 Z1361 28),(R Z5137 u78 78),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2242,Z5810,Z2242,Z2242⟩,⟨Z3392,Z7142,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7315 u16 16),(R u1 Z40 1)⟩,⟨(R Z931 u90 90),Z4778,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1605,Z5318,Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4066 u87 87),Z7420,(R u65 Z232 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4912 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1876,Z5467,Z1876,Z1876⟩,⟨Z2787,Z6851,Z2787,Z2787⟩⟩,⟨⟨Z391,Z4294,Z7580,Z391⟩,⟨Z1207,Z5055,Z1207,Z1207⟩,⟨(R u102 Z2088 102),Z5675,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7003,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4544 u93 93),Z7810,(R Z616 u92 92)⟩,⟨Z1412,(R Z5164 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2274 107),Z6042,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3464,Z7190,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R Z7335 u16 16),Z88⟩,⟨Z986,Z4803,Z986,Z986⟩,⟨Z1654,Z5357,Z1654,Z1654⟩,⟨(R u49 Z2588 49),(R Z6732 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4122 u78 78),Z7441,(R u102 Z289 102)⟩,⟨Z1110,Z4942,Z1110,Z1110⟩,⟨(R u109 Z1931 109),Z5502,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),Z6906,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,Z7620,(R u65 Z434 65)⟩,⟨(R u120 Z1246 120),(R (R Z5077 u78 78) u93 93),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2177,(R Z5716 u93 93),Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z7054 u16 16),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5205,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u109 Z2323 109),Z6188,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3525,Z7220,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3888,(R Z7365 u16 16),Z160⟩,⟨(R u28 Z1003 28),Z4843,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u102 Z1768 102),Z5384,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2653 u56 56),(R Z6773 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4170 u78 78),(R Z7483 u118 118),(R Z347 u87 87)⟩,⟨Z1138,(R Z4974 u87 87),Z1138,Z1138⟩,⟨Z2020,(R (R Z5541 u87 87) u93 93),Z2020,Z2020⟩,⟨(R u26 Z2962 26),(R Z6929 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4398 u87 87),Z7664,(R Z509 u90 90)⟩,⟨(R u26 Z1314 26),(R Z5101 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2225 43),Z5755,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7087,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z808,Z4706,Z808,Z808⟩,⟨Z1522,(R Z5230 u87 87),Z1522,Z1522⟩,⟨Z2435,Z6300,Z2435,Z2435⟩,⟨Z3613,Z7246,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7300 u16 16),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4757 u78 78) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,Z5279,Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R Z6434 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z190,Z4026,Z7402,Z190⟩,⟨(R Z1041 u92 92),Z4891,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1849,Z5449,Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z6812,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4242,Z7536,(R Z378 u16 16)⟩,⟨Z1163,Z5020,Z1163,Z1163⟩,⟨(R u102 Z2076 102),(R Z5653 u93 93),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z3047,Z6973,Z3047,Z3047⟩⟩,⟨⟨(R Z587 u16 16),Z4510,Z7730,(R Z587 u16 16)⟩,⟨(R u28 Z1369 28),(R (R Z5143 u78 78) u93 93),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u43 Z2246 43),Z5844,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3432,(R Z7174 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7320 u16 16),(R u1 Z45 1)⟩,⟨Z941,Z4784,Z941,Z941⟩,⟨(R (R Z1620 u87 87) u93 93),Z5324,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),Z6526,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,(R Z4078 u93 93),Z7426,Z244⟩,⟨Z1098,(R Z4920 u78 78),Z1098,Z1098⟩,⟨Z1882,Z5474,Z1882,Z1882⟩,⟨(R u120 Z2815 120),Z6863,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z395,Z4312,Z7585,Z395⟩,⟨(R Z1223 u56 56),(R Z5061 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u120 Z2092 120),Z5690,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3105,Z7011,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z628 45),Z4556,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5180 u78 78),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2278 107),Z6072,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3489,Z7196,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R (R Z7339 u16 16) u118 118),(R u65 Z115 65)⟩,⟨(R u28 Z991 28),Z4808,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5363 u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),Z6749,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,(R Z4132 u78 78),Z7455,Z308⟩,⟨Z1114,(R Z4952 u87 87),Z1114,Z1114⟩,⟨(R u102 Z1982 102),(R Z5523 u87 87),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6914,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4360,Z7638,(R u65 Z449 65)⟩,⟨(R u26 Z1255 26),(R Z5083 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2201,(R Z5722 u93 93),Z2201,Z2201⟩,⟨Z3252,(R Z7060 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R Z749 u16 16),Z4652,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1467,(R Z5211 u93 93),Z1467,Z1467⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6240 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3545,Z7224,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z165,Z3976,(R Z7371 u16 16),Z165⟩,⟨(R u28 Z1007 28),(R Z4849 u93 93),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1772,Z5411,Z1772,Z1772⟩,⟨(R u120 Z2661 120),Z6779,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4186 u78 78),Z7492,(R Z351 u87 87)⟩,⟨(R Z1146 u118 118),Z4992,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2028,(R Z5546 u87 87),Z2028,Z2028⟩,⟨(R u126 Z2984 126),Z6937,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4410 u87 87),(R Z7683 u118 118),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5106 u78 78) u87 87),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2229 107),Z5768,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3322,Z7109,Z3322,Z3322⟩⟩,⟨⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨(R u26 Z1530 26),Z5248,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6308,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3635,(R Z7268 u118 118),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7280,(R u1 Z4 1)⟩,⟨Z823,(R Z4740 u93 93),Z823,Z823⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5258 u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2490 49),Z6332,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z175,Z3992,(R Z7377 u16 16),Z175⟩,⟨Z1019,(R Z4856 u93 93),Z1019,Z1019⟩,⟨Z1784,(R Z5422 u87 87),Z1784,Z1784⟩,⟨Z2669,Z6785,Z2669,Z2669⟩⟩,⟨⟨Z357,Z4206,Z7509,Z357⟩,⟨Z1152,Z5001,Z1152,Z1152⟩,⟨Z2043,(R Z5558 u87 87),Z2043,Z2043⟩,⟨(R u43 Z3005 43),Z6943,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4472 u93 93),Z7703,(R u107 Z545 107)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5114 u78 78) u87 87),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2235 107),Z5776,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7305 u16 16),(R u65 Z32 65)⟩,⟨(R u26 Z894 26),(R Z4763 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1587,Z5304,Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z6460,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4048,Z7412,(R u1 Z200 1)⟩,⟨Z1065,(R Z4904 u78 78),Z1065,Z1065⟩,⟨Z1859,(R Z5457 u93 93),Z1859,Z1859⟩,⟨(R Z2731 u118 118),Z6830,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z383,Z4256,Z7570,Z383⟩,⟨Z1168,Z5036,Z1168,Z1168⟩,⟨(R u120 Z2081 120),(R Z5660 u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u28 Z3067 28),Z6980,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z604,(R Z4520 u93 93),(R Z7778 u118 118),Z604⟩,⟨Z1403,(R Z5151 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2251 43),Z5867,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3454,(R Z7180 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7326 u16 16),(R u65 Z66 65)⟩,⟨Z962,Z4793,Z962,Z962⟩,⟨(R u64 Z1629 64),(R Z5331 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4098,Z7431,(R Z272 u38 38)⟩,⟨Z1103,Z4927,Z1103,Z1103⟩,⟨Z1888,Z5489,Z1888,Z1888⟩,⟨Z2827,(R Z6885 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z401,Z4330,Z7600,Z401⟩,⟨Z1239,(R Z5067 u78 78),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5701,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7032 u118 118),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z688,Z4570,Z688,Z688⟩,⟨(R u28 Z1422 28),Z5193,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 Z2310 45),Z6124,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3500,Z7204,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z7347 u16 16),(R u65 Z127 65)⟩,⟨Z996,(R Z4816 u87 87),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5372 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z6761,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z323,(R (R Z4148 u78 78) u93 93),(R Z7464 u118 118),Z323⟩,⟨Z1124,Z4960,Z1124,Z1124⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z5531 u87 87),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R u113 Z2928 113),(R Z6920 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4378 u87 87) u93 93),Z7653,(R u26 Z475 26)⟩,⟨(R Z1306 u93 93),(R (R Z5091 u78 78) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2206 u110 110),(R Z5738 u93 93),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3262 u128 128),Z7068,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z758,Z4674,Z758,Z758⟩,⟨Z1487,Z5219,Z1487,Z1487⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6258 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,(R Z7234 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7288 u118 118),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),Z4748,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1575,(R Z5267 u93 93),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z6340,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z179,Z4004,(R Z7383 u16 16),Z179⟩,⟨Z1027,Z4862,Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R Z5428 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,Z6790,Z2674,Z2674⟩⟩,⟨⟨Z365,Z4214,Z7519,Z365⟩,⟨Z1156,(R Z5007 u93 93),Z1156,Z1156⟩,⟨Z2048,(R Z5571 u87 87),Z2048,Z2048⟩,⟨(R u107 Z3033 107),Z6960,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4488,Z7710,(R u107 Z554 107)⟩,⟨(R u26 Z1327 26),(R Z5132 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),Z5787,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7311 u16 16),(R u1 Z37 1)⟩,⟨Z925,(R Z4770 u87 87),Z925,Z925⟩,⟨Z1591,Z5315,Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z6478 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4056,Z7417,(R u65 Z226 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4909 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1867,(R Z5463 u93 93),Z1867,Z1867⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z6848,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z387,(R Z4272 u93 93),(R Z7574 u118 118),Z387⟩,⟨Z1202,Z5046,Z1202,Z1202⟩,⟨(R u120 Z2085 120),Z5667,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3092,(R Z6988 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z613,(R Z4534 u93 93),Z7788,Z613⟩,⟨(R Z1409 u92 92),(R Z5159 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2271 107),Z6008,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3460,(R Z7185 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R Z7330 u16 16),(R u65 Z70 65)⟩,⟨(R Z983 u87 87),(R Z4799 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R Z5339 u87 87),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨Z2575,Z6722,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z283 102),Z4112,Z7438,(R u102 Z283 102)⟩,⟨Z1107,Z4937,Z1107,Z1107⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5496,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u120 Z2873 120),Z6902,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z405,Z4342,Z7609,Z405⟩,⟨(R u120 Z1243 120),(R Z5073 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2155,(R Z5711 u93 93),Z2155,Z2155⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7042,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4586,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5199,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u109 Z2320 109),(R Z6170 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3517,Z7216,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z7351 u16 16),Z141⟩,⟨(R u28 Z1000 28),(R Z4825 u87 87),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1754 u38 38),Z5379,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2650 u56 56),(R Z6767 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z333,(R Z4164 u78 78),Z7477,Z333⟩,⟨Z1132,(R Z4967 u87 87),Z1132,Z1132⟩,⟨Z2012,(R (R Z5536 u87 87) u93 93),Z2012,Z2012⟩,⟨Z2942,(R Z6925 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4388 u87 87),Z7657,(R (R Z506 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5096 u78 78),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2218 43),(R Z5746 u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3274 64),Z7073,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨Z1491,(R Z5225 u87 87),Z1491,Z1491⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3593,Z7242,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7296 u16 16),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,Z5272,Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z6372,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z4012,Z7398,Z187⟩,⟨(R Z1036 u92 92),Z4870,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z6801,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4230,Z7533,(R Z374 u16 16)⟩,⟨Z1160,Z5015,Z1160,Z1160⟩,⟨Z2058,(R Z5578 u87 87),Z2058,Z2058⟩,⟨(R u107 Z3042 107),(R Z6967 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z559,Z4496,Z7725,Z559⟩,⟨(R u28 Z1362 28),(R (R Z5138 u78 78) u93 93),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2243 43),Z5815,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3393,Z7149,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7316 u16 16) u118 118),(R u1 Z41 1)⟩,⟨Z932,Z4779,Z932,Z932⟩,⟨Z1608,Z5320,Z1608,Z1608⟩,⟨(R u49 Z2527 49),Z6511,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4068 u87 87),Z7421,(R u65 Z233 65)⟩,⟨Z1095,(R Z4915 u78 78),Z1095,Z1095⟩,⟨Z1877,Z5468,Z1877,Z1877⟩,⟨Z2807,(R Z6852 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z392,Z4296,Z7581,Z392⟩,⟨Z1209,(R Z5057 u78 78),Z1209,Z1209⟩,⟨(R u120 (R u102 Z2089 102) 120),Z5677,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R Z3102 u92 92),Z7004,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4550 u93 93),(R Z7813 u118 118),(R Z617 u92 92)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5175 u78 78),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2275 107),Z6044,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3465,Z7191,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R Z7336 u16 16),(R u1 Z89 1)⟩,⟨(R Z988 u87 87),Z4804,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1659,Z5358,Z1659,Z1659⟩,⟨(R u113 Z2602 113),Z6739,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4124 u78 78),Z7442,(R u102 Z292 102)⟩,⟨Z1111,Z4947,Z1111,Z1111⟩,⟨(R u109 Z1936 109),Z5507,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),Z6908,(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,Z7625,(R u65 Z437 65)⟩,⟨(R u120 Z1247 120),(R Z5078 u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2178,(R Z5718 u93 93),Z2178,Z2178⟩,⟨Z3211,(R Z7055 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),Z4604,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1432 28),Z5207,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2325 109),Z6190,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3889,(R (R Z7366 u16 16) u118 118),Z161⟩,⟨(R u28 Z1004 28),Z4844,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u102 Z1769 102),Z5389,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2654 u56 56),(R Z6774 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z348,(R Z4172 u78 78),(R Z7484 u118 118),Z348⟩,⟨(R Z1143 u118 118),(R Z4976 u87 87),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2021,(R Z5542 u87 87),Z2021,Z2021⟩,⟨(R u126 Z2973 126),Z6933,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4400 u87 87),Z7665,(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1315 26),(R (R Z5103 u78 78) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2226 107),Z5756,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,Z7092,Z3317,Z3317⟩⟩,⟨⟨Z809,Z4708,Z809,Z809⟩,⟨(R u26 Z1524 26),(R Z5232 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u64 Z2452 64),Z6302,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3620,Z7257,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7301 u16 16),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1583,Z5284,Z1583,Z1583⟩,⟨(R u113 Z2514 113),(R Z6436 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z4028,Z7405,Z191⟩,⟨Z1042,Z4893,Z1042,Z1042⟩,⟨Z1850,Z5451,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6820,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4244,Z7540,(R Z379 u16 16)⟩,⟨Z1164,Z5023,Z1164,Z1164⟩,⟨(R u102 Z2077 102),(R Z5654 u93 93),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3052,Z6974,Z3052,Z3052⟩⟩,⟨⟨Z592,Z4512,Z7771,Z592⟩,⟨Z1371,(R (R Z5145 u78 78) u93 93),Z1371,Z1371⟩,⟨(R u43 Z2247 43),Z5851,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3433,(R Z7175 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R Z7321 u16 16),(R u65 Z62 65)⟩,⟨Z957,(R Z4785 u87 87),Z957,Z957⟩,⟨(R Z1621 u93 93),Z5326,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,(R Z4080 u93 93),Z7427,Z247⟩,⟨Z1099,Z4921,Z1099,Z1099⟩,⟨Z1884,Z5475,Z1884,Z1884⟩,⟨(R u120 Z2816 120),Z6869,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z396,(R Z4314 u87 87),Z7586,Z396⟩,⟨(R Z1224 u56 56),(R (R Z5062 u78 78) u93 93),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2093,Z5693,Z2093,Z2093⟩,⟨(R u45 Z3121 45),(R Z7012 u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4562,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1418 28),(R Z5182 u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2299 45),(R Z6086 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,(R Z7198 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7340 u16 16),(R u65 Z116 65)⟩,⟨Z992,Z4810,Z992,Z992⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5364 u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),Z6750,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,(R (R Z4134 u78 78) u87 87),Z7456,Z309⟩,⟨Z1115,Z4954,Z1115,Z1115⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R Z5525 u87 87),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),Z6915,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨Z455,Z4366,(R Z7639 u118 118),Z455⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5085 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z2202 u110 110),(R Z5724 u93 93),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3255,(R Z7061 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z750,Z4656,Z750,Z750⟩,⟨Z1468,Z5212,Z1468,Z1468⟩,⟨(R u45 Z2330 45),(R Z6242 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3546,Z7225,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z166,(R Z3980 u78 78),(R Z7372 u16 16),Z166⟩,⟨Z1008,(R Z4850 u93 93),Z1008,Z1008⟩,⟨(R u102 Z1774 102),Z5416,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2663,Z6780,Z2663,Z2663⟩⟩,⟨⟨(R Z352 u87 87),(R Z4188 u78 78),Z7498,(R Z352 u87 87)⟩,⟨(R Z1147 u118 118),Z4993,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2032,(R Z5548 u87 87),Z2032,Z2032⟩,⟨Z2986,Z6938,Z2986,Z2986⟩⟩,⟨⟨(R u43 Z522 43),(R Z4412 u87 87),Z7697,(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R Z5108 u78 78) u87 87),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2230 107),Z5769,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3326,Z7110,Z3326,Z3326⟩⟩,⟨⟨Z813,Z4734,Z813,Z813⟩,⟨(R u26 Z1531 26),Z5252,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R Z2483 u110 110),Z6314,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3637,Z7269,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,Z7284,(R u1 Z8 1)⟩,⟨(R Z824 u78 78),Z4741,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1572,(R Z5262 u93 93),Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R Z6334 u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z176,(R Z3994 u87 87),(R Z7378 u16 16),Z176⟩,⟨Z1021,(R Z4858 u93 93),Z1021,Z1021⟩,⟨(R u43 Z1789 43),(R Z5424 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2671 120),Z6787,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z359,Z4208,Z7513,Z359⟩,⟨Z1153,(R Z5002 u93 93),Z1153,Z1153⟩,⟨Z2044,(R Z5566 u87 87),Z2044,Z2044⟩,⟨(R u43 Z3018 43),Z6944,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4474,Z7705,(R u107 Z547 107)⟩,⟨(R u26 Z1324 26),(R (R Z5127 u78 78) u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2236 107),Z5778,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7307 u16 16),(R u65 Z34 65)⟩,⟨Z906,(R Z4765 u78 78),Z906,Z906⟩,⟨Z1588,Z5306,Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z6462,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4050 u78 78),Z7414,(R u1 Z206 1)⟩,⟨Z1067,(R Z4905 u78 78),Z1067,Z1067⟩,⟨Z1862,(R Z5458 u93 93),Z1862,Z1862⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z6831,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z384,(R Z4258 u87 87),Z7571,Z384⟩,⟨Z1173,Z5039,Z1173,Z1173⟩,⟨Z2082,(R Z5662 u93 93),Z2082,Z2082⟩,⟨(R u64 (R u28 Z3070 28) 64),Z6983,(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨Z606,(R Z4528 u93 93),Z7779,Z606⟩,⟨Z1404,(R Z5152 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2252 43),Z5972,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3455,(R Z7181 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R Z7327 u16 16),(R u65 Z67 65)⟩,⟨Z970,Z4794,Z970,Z970⟩,⟨(R u28 Z1630 28),(R Z5333 u87 87),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2557 113),(R Z6715 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4100,Z7432,(R Z273 u38 38)⟩,⟨Z1104,Z4928,Z1104,Z1104⟩,⟨Z1889,Z5491,Z1889,Z1889⟩,⟨Z2830,Z6892,Z2830,Z2830⟩⟩,⟨⟨Z402,Z4332,(R Z7601 u118 118),Z402⟩,⟨(R u120 Z1240 120),(R Z5068 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5706,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7037 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4572,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u28 Z1423 28),(R Z5194 u87 87),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 Z2311 45),Z6140,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3501,Z7209,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7348 u16 16),(R u65 Z128 65)⟩,⟨(R u28 Z997 28),(R Z4820 u87 87),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5373,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R Z6764 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z328,(R Z4150 u78 78),Z7466,Z328⟩,⟨Z1126,Z4961,Z1126,Z1126⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R Z5532 u87 87) u93 93),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R u113 Z2930 113),(R Z6921 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4380 u87 87) u93 93),Z7654,(R u26 Z478 26)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5092 u78 78),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2212 43),(R Z5740 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3263,Z7069,Z3263,Z3263⟩⟩,⟨⟨Z764,Z4676,Z764,Z764⟩,⟨Z1488,Z5221,Z1488,Z1488⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6260 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3585,Z7236,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7293 u16 16),(R u65 Z21 65)⟩,⟨(R Z829 u78 78),Z4750,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1576,Z5268,Z1576,Z1576⟩,⟨(R u113 Z2507 113),Z6342,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,(R Z4006 u93 93),(R (R Z7388 u16 16) u118 118),Z181⟩,⟨Z1028,Z4863,Z1028,Z1028⟩,⟨(R u107 Z1827 107),(R Z5430 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2678,Z6794,Z2678,Z2678⟩⟩,⟨⟨Z366,Z4216,Z7520,Z366⟩,⟨Z1157,(R Z5009 u93 93),Z1157,Z1157⟩,⟨Z2049,(R Z5572 u87 87),Z2049,Z2049⟩,⟨(R u107 Z3035 107),Z6962,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4490,Z7716,(R u107 Z556 107)⟩,⟨(R u26 Z1332 26),(R Z5133 u78 78),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2240 107),Z5806,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3378,Z7140,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7313 u16 16),(R u1 Z38 1)⟩,⟨Z928,(R Z4773 u93 93),Z928,Z928⟩,⟨Z1592,(R Z5316 u93 93),Z1592,Z1592⟩,⟨(R u49 Z2524 49),(R Z6480 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4062,Z7418,(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),(R (R Z4910 u78 78) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,Z5464,Z1870,Z1870⟩,⟨(R (R Z2759 u38 38) u62 62),Z6849,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z388,Z4274,Z7576,Z388⟩,⟨Z1204,Z5048,Z1204,Z1204⟩,⟨(R u102 Z2086 102),Z5669,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z3099 u128 128),Z6990,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4536 u93 93),(R Z7791 u118 118),(R Z614 u92 92)⟩,⟨(R Z1410 u92 92),(R Z5160 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2272 107),Z6034,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3462,(R Z7186 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3814,(R Z7332 u16 16),(R u65 Z71 65)⟩,⟨(R Z984 u87 87),Z4801,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R Z5352 u93 93),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u49 Z2576 49),Z6725,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4118,Z7439,Z285⟩,⟨Z1108,Z4940,Z1108,Z1108⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5498,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u120 Z2876 120),Z6904,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z406,Z4344,Z7610,Z406⟩,⟨Z1244,(R (R Z5074 u78 78) u87 87),Z1244,Z1244⟩,⟨Z2175,(R Z5712 u93 93),Z2175,Z2175⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),Z7047,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z696,Z4588,Z696,Z696⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5202,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u109 Z2321 109),Z6176,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3519,Z7218,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z158,Z3885,(R Z7362 u16 16),Z158⟩,⟨Z1001,(R Z4838 u93 93),Z1001,Z1001⟩,⟨Z1755,Z5381,Z1755,Z1755⟩,⟨(R Z2651 u56 56),(R Z6770 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z335,(R Z4166 u78 78),(R Z7479 u118 118),Z335⟩,⟨Z1133,(R (R Z4968 u87 87) u93 93),Z1133,Z1133⟩,⟨Z2017,(R (R Z5537 u87 87) u93 93),Z2017,Z2017⟩,⟨Z2946,(R Z6927 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R Z4394 u87 87),Z7662,(R Z507 u78 78)⟩,⟨(R u26 Z1312 26),(R Z5097 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2223 43),(R Z5751 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3283 64),Z7079,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z775,Z4698,Z775,Z775⟩,⟨Z1519,(R Z5226 u87 87),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6296,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3595,(R Z7244 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7298 u16 16),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4754 u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1580,Z5274,Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z188,Z4016,Z7399,Z188⟩,⟨(R Z1037 u92 92),Z4884,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1837,Z5447,Z1837,Z1837⟩,⟨(R u49 Z2693 49),Z6807,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4232,Z7534,(R Z375 u16 16)⟩,⟨Z1161,Z5016,Z1161,Z1161⟩,⟨Z2067,(R Z5580 u87 87),Z2067,Z2067⟩,⟨(R u107 Z3044 107),Z6969,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z565,Z4502,(R Z7727 u118 118),Z565⟩,⟨(R u28 Z1365 28),(R (R Z5141 u78 78) u93 93),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2244 43),Z5840,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3395,Z7165,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7317 u16 16),(R u1 Z42 1)⟩,⟨(R Z933 u90 90),Z4781,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1617,Z5321,Z1617,Z1617⟩,⟨(R u49 Z2528 49),(R Z6518 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4074,Z7423,(R u65 Z237 65)⟩,⟨Z1096,(R Z4916 u78 78),Z1096,Z1096⟩,⟨Z1879,Z5470,Z1879,Z1879⟩,⟨(R Z2809 u56 56),Z6853,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z393,Z4302,Z7583,Z393⟩,⟨Z1213,(R Z5058 u78 78),Z1213,Z1213⟩,⟨(R u102 Z2090 102),Z5679,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7005 u118 118),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z618,(R Z4552 u93 93),(R Z7844 u118 118),Z618⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5177 u78 78),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2276 107),Z6068,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3467,Z7193,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7337 u16 16),(R u1 Z91 1)⟩,⟨Z989,Z4806,Z989,Z989⟩,⟨Z1665,Z5360,Z1665,Z1665⟩,⟨(R u113 Z2603 113),Z6742,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4128 u78 78),Z7453,(R Z294 u78 78)⟩,⟨Z1112,Z4949,Z1112,Z1112⟩,⟨(R u102 Z1973 102),(R (R Z5521 u87 87) u93 93),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 (R Z2889 u118 118) 120),Z6909,(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R Z7628 u118 118),(R u65 Z440 65)⟩,⟨(R Z1248 u87 87),(R Z5079 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2195,(R Z5719 u93 93),Z2195,Z2195⟩,⟨(R u64 Z3220 64),(R Z7056 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4612,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u28 Z1433 28),(R Z5208 u87 87),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 Z2326 109),(R Z6234 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3536,Z7222,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z163,Z3890,(R Z7367 u16 16),Z163⟩,⟨Z1005,Z4846,Z1005,Z1005⟩,⟨(R u102 Z1770 102),Z5407,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u120 Z2659 120),(R (R Z6775 u16 16) u118 118),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4178 u78 78),Z7486,(R Z349 u87 87)⟩,⟨(R Z1144 u118 118),(R Z4978 u87 87),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2022,(R Z5544 u87 87),Z2022,Z2022⟩,⟨(R u126 Z2978 126),Z6934,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4402 u87 87),(R Z7669 u118 118),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1316 26),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2227 107),Z5758,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3318,Z7098,Z3318,Z3318⟩⟩,⟨⟨Z810,Z4726,Z810,Z810⟩,⟨(R u26 Z1525 26),(R Z5234 u87 87),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R Z2457 u16 16),Z6304,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3632,(R Z7261 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7302 u16 16),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,Z5298,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z192,Z4032,Z7406,Z192⟩,⟨Z1044,Z4895,Z1044,Z1044⟩,⟨Z1853,Z5453,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6823,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z4250,Z7543,Z380⟩,⟨Z1165,Z5024,Z1165,Z1165⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z5656 u93 93),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨(R u28 Z3056 28),Z6975,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z593,(R Z4514 u93 93),(R Z7772 u118 118),Z593⟩,⟨Z1386,(R (R Z5147 u78 78) u93 93),Z1386,Z1386⟩,⟨(R u43 Z2248 43),Z5854,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3434,(R Z7176 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7323 u16 16),(R u65 Z63 65)⟩,⟨Z958,(R Z4788 u93 93),Z958,Z958⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5328 u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),(R Z6586 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z4082,Z7428,Z261⟩,⟨Z1100,Z4922,Z1100,Z1100⟩,⟨Z1885,Z5478,Z1885,Z1885⟩,⟨(R u120 Z2818 120),(R Z6870 u118 118),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z397,Z4322,Z7597,Z397⟩,⟨(R Z1225 u56 56),(R Z5063 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u120 Z2094 120),Z5695,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7014,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4564,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1419 28),(R Z5184 u78 78),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2300 45),(R Z6088 u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7341 u16 16),(R u65 Z117 65)⟩,⟨Z993,Z4812,Z993,Z993⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5367 u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),Z6751,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,(R Z4142 u78 78),(R Z7457 u118 118),Z310⟩,⟨Z1116,(R Z4955 u93 93),Z1116,Z1116⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5526 u87 87),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2893,(R Z6917 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4368,Z7640,Z459⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5087 u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R Z2203 u110 110),(R Z5733 u93 93),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3258 u128 128),(R Z7063 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z752,Z4662,Z752,Z752⟩,⟨Z1471,Z5213,Z1471,Z1471⟩,⟨(R u45 Z2333 45),(R Z6244 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z167,Z3984,(R (R Z7373 u16 16) u118 118),Z167⟩,⟨(R u28 Z1009 28),(R Z4852 u93 93),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u102 Z1775 102),(R Z5419 u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u120 Z2665 120),Z6781,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z353,Z4194,Z7503,Z353⟩,⟨Z1149,Z4996,Z1149,Z1149⟩,⟨Z2035,(R Z5550 u87 87),Z2035,Z2035⟩,⟨(R u126 Z2989 126),Z6940,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4418 u87 87),Z7698,(R u43 Z530 43)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R (R Z5109 u78 78) u87 87),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2232 107),Z5771,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3327,Z7115,Z3327,Z3327⟩⟩,⟨⟨Z820,Z4735,Z820,Z820⟩,⟨Z1533,Z5253,Z1533,Z1533⟩,⟨(R (R Z2484 u110 110) u128 128),Z6316,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3639,Z7270,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,Z7285,(R u1 Z18 1)⟩,⟨(R Z825 u78 78),Z4745,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1573,(R Z5263 u93 93),Z1573,Z1573⟩,⟨(R u49 Z2495 49),(R Z6336 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z177,(R Z3996 u87 87),(R (R Z7379 u16 16) u118 118),Z177⟩,⟨Z1022,Z4859,Z1022,Z1022⟩,⟨(R u107 Z1815 107),(R Z5425 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2672 120),Z6788,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z360,(R Z4210 u93 93),Z7516,Z360⟩,⟨Z1154,(R Z5005 u93 93),Z1154,Z1154⟩,⟨Z2046,(R Z5567 u87 87),Z2046,Z2046⟩,⟨(R u107 Z3028 107),Z6950,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4476,Z7707,(R u107 Z548 107)⟩,⟨(R u26 Z1325 26),(R Z5128 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2237 107),Z5780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,Z7126,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7308 u16 16),Z35⟩,⟨Z921,(R Z4767 u78 78),Z921,Z921⟩,⟨Z1589,Z5311,Z1589,Z1589⟩,⟨(R u113 Z2521 113),Z6464,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4052 u78 78),Z7415,(R u65 Z221 65)⟩,⟨Z1068,(R Z4906 u78 78),Z1068,Z1068⟩,⟨Z1863,(R Z5459 u93 93),Z1863,Z1863⟩,⟨(R (R Z2756 u56 56) u62 62),Z6833,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z385,Z4268,Z7572,Z385⟩,⟨Z1174,Z5042,Z1174,Z1174⟩,⟨(R u120 Z2083 120),Z5663,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u64 (R u28 Z3071 28) 64),Z6984,(R u64 (R u28 Z3071 28) 64),(R u64 (R u28 Z3071 28) 64)⟩⟩,⟨⟨Z609,(R Z4530 u93 93),(R Z7783 u118 118),Z609⟩,⟨(R Z1407 u92 92),(R Z5154 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2269 107),Z5984,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3456,(R Z7183 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R (R Z7328 u16 16) u118 118),(R u65 Z68 65)⟩,⟨Z971,Z4796,Z971,Z971⟩,⟨(R u64 (R u28 Z1632 28) 64),(R Z5334 u87 87),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u113 Z2558 113),Z6716,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4104,Z7435,Z276⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨Z1890,Z5493,Z1890,Z1890⟩,⟨(R Z2839 u87 87),(R Z6897 u118 118),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z403,Z4334,Z7602,Z403⟩,⟨Z1241,(R Z5070 u78 78),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5708 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z3191 126),Z7039,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4578,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5197 u93 93),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 Z2312 45),(R Z6156 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3505,Z7212,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R (R Z7349 u16 16) u118 118),(R u65 Z130 65)⟩,⟨(R u28 Z998 28),(R Z4821 u87 87),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1731,Z5376,Z1731,Z1731⟩,⟨Z2628,(R Z6765 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z330,(R Z4152 u78 78),Z7471,Z330⟩,⟨Z1127,Z4963,Z1127,Z1127⟩,⟨Z1996,(R (R Z5533 u87 87) u93 93),Z1996,Z1996⟩,⟨(R u113 Z2934 113),(R Z6923 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,(R Z4382 u87 87),Z7655,Z489⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5093 u78 78),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2213 43),(R Z5742 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3270 64),Z7070,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨Z1489,(R Z5223 u87 87),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6278 u16 16) u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3589,Z7239,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R Z7294 u16 16),(R u65 Z22 65)⟩,⟨Z830,(R Z4751 u78 78),Z830,Z830⟩,⟨Z1577,Z5270,Z1577,Z1577⟩,⟨(R u113 Z2508 113),Z6344,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z184,(R Z4008 u93 93),(R Z7390 u16 16),Z184⟩,⟨Z1031,Z4865,Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z5443 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,Z6797,Z2681,Z2681⟩⟩,⟨⟨Z369,Z4220,Z7531,Z369⟩,⟨Z1158,(R Z5011 u93 93),Z1158,Z1158⟩,⟨Z2054,(R Z5574 u87 87),Z2054,Z2054⟩,⟨(R u107 Z3037 107),Z6963,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4492,Z7721,(R u107 Z557 107)⟩,⟨Z1360,(R Z5135 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z5808,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3388,(R Z7141 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7314 u16 16),(R u1 Z39 1)⟩,⟨(R Z930 u90 90),Z4774,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1604,Z5317,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6484,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4064,(R Z7419 u118 118),(R u65 Z231 65)⟩,⟨(R Z1093 u93 93),(R Z4911 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1873,Z5466,Z1873,Z1873⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z6850,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z390,Z4276,Z7579,Z390⟩,⟨Z1206,Z5050,Z1206,Z1206⟩,⟨(R u120 (R u102 Z2087 102) 120),Z5671,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7001,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4542 u93 93),(R Z7792 u118 118),(R Z615 u92 92)⟩,⟨(R Z1411 u92 92),(R Z5162 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2273 107),Z6036,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3463,Z7189,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3816,(R Z7334 u16 16),Z87⟩,⟨(R Z985 u87 87),(R Z4802 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1653,Z5353,Z1653,Z1653⟩,⟨(R u49 Z2579 49),(R Z6727 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4120,(R Z7440 u118 118),(R u102 Z286 102)⟩,⟨Z1109,(R Z4941 u93 93),Z1109,Z1109⟩,⟨(R u109 Z1930 109),Z5500,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2885 120),Z6905,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4346,(R Z7614 u118 118),(R u1 Z414 1)⟩,⟨(R u120 Z1245 120),(R Z5076 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2176,(R Z5714 u93 93),Z2176,Z2176⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R Z7053 u16 16),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩,⟨⟨(R Z697 u16 16),Z4598,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5203,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3524,Z7219,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R Z7363 u16 16),Z159⟩,⟨Z1002,Z4839,Z1002,Z1002⟩,⟨(R Z1756 u38 38),Z5383,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2652,(R Z6772 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z341,(R Z4168 u78 78),Z7480,Z341⟩,⟨Z1135,(R Z4973 u87 87),Z1135,Z1135⟩,⟨Z2018,(R (R Z5539 u87 87) u93 93),Z2018,Z2018⟩,⟨(R u26 Z2956 26),(R (R Z6928 u16 16) u118 118),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4396 u87 87),(R Z7663 u118 118),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1313 26),(R Z5099 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2224 43),Z5754,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7086,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨(R u26 Z1520 26),(R Z5229 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6298,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3596,Z7245,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7299 u16 16),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1581,Z5276,Z1581,Z1581⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z4024,Z7400,Z189⟩,⟨(R Z1040 u92 92),Z4889,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1841,Z5448,Z1841,Z1841⟩,⟨(R u49 Z2694 49),Z6809,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4236,(R Z7535 u118 118),(R Z377 u16 16)⟩,⟨Z1162,Z5018,Z1162,Z1162⟩,⟨(R (R Z2072 u38 38) u56 56),(R Z5585 u87 87),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨(R u107 Z3045 107),Z6971,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u28 Z579 28),Z4504,(R Z7728 u118 118),(R u28 Z579 28)⟩,⟨(R u28 Z1368 28),(R (R Z5142 u78 78) u93 93),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u43 Z2245 43),Z5842,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3399,(R Z7173 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7318 u16 16),(R u1 Z44 1)⟩,⟨(R Z934 u90 90),Z4783,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5322,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),(R Z6520 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4076,Z7425,(R u65 Z239 65)⟩,⟨Z1097,(R Z4918 u78 78),Z1097,Z1097⟩,⟨Z1881,Z5472,Z1881,Z1881⟩,⟨(R Z2810 u56 56),Z6857,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z394,Z4310,(R Z7584 u118 118),Z394⟩,⟨Z1218,(R (R Z5059 u78 78) u87 87),Z1218,Z1218⟩,⟨(R u120 (R u102 Z2091 102) 120),Z5687,(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7006,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4554,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5178 u78 78),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2277 107),Z6070,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3488,Z7194,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R Z7338 u16 16),(R u1 Z100 1)⟩,⟨Z990,Z4807,Z990,Z990⟩,⟨(R (R Z1673 u92 92) u128 128),Z5362,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6748 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,(R Z4130 u78 78),Z7454,Z300⟩,⟨Z1113,Z4951,Z1113,Z1113⟩,⟨(R u102 Z1976 102),(R Z5522 u87 87),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R Z6913 u118 118),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,Z7635,(R u65 Z446 65)⟩,⟨Z1254,(R Z5082 u78 78),Z1254,Z1254⟩,⟨Z2197,(R Z5720 u93 93),Z2197,Z2197⟩,⟨Z3237,(R Z7059 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4620,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u28 Z1438 28),Z5210,(R u28 Z1438 28),(R u28 Z1438 28)⟩,⟨(R u109 Z2327 109),(R Z6236 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3540,(R Z7223 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z164,Z3935,(R Z7368 u16 16),Z164⟩,⟨(R u28 Z1006 28),Z4848,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1771,Z5409,Z1771,Z1771⟩,⟨(R u120 Z2660 120),(R Z6777 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4180 u78 78),Z7490,(R Z350 u87 87)⟩,⟨(R Z1145 u118 118),(R Z4991 u93 93),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2026,(R Z5545 u87 87),Z2026,Z2026⟩,⟨(R u126 Z2983 126),Z6935,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z512,(R Z4404 u87 87),Z7680,Z512⟩,⟨(R u26 Z1317 26),(R (R Z5105 u78 78) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2228 107),Z5760,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨Z811,Z4728,Z811,Z811⟩,⟨Z1527,(R Z5247 u93 93),Z1527,Z1527⟩,⟨Z2479,Z6306,Z2479,Z2479⟩,⟨Z3633,Z7263,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7303 u16 16) u118 118),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,Z5300,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z6452,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z193,Z4038,Z7408,Z193⟩,⟨Z1056,Z4897,Z1056,Z1056⟩,⟨Z1856,(R Z5454 u93 93),Z1856,Z1856⟩,⟨(R u113 Z2725 113),Z6824,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z381,Z4252,Z7567,Z381⟩,⟨Z1166,Z5026,Z1166,Z1166⟩,⟨(R u102 Z2079 102),(R Z5657 u93 93),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u64 Z3063 64),Z6976,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z596,(R Z4516 u93 93),Z7773,Z596⟩,⟨Z1397,(R Z5148 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z5856,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3451,(R Z7177 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R Z7324 u16 16),(R u65 Z64 65)⟩,⟨Z959,Z4789,Z959,Z959⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5329 u87 87) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z6588 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4084,Z7429,(R Z270 u38 38)⟩,⟨Z1101,Z4925,Z1101,Z1101⟩,⟨Z1886,Z5480,Z1886,Z1886⟩,⟨(R u120 Z2819 120),Z6871,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z398,Z4324,Z7598,Z398⟩,⟨(R Z1227 u56 56),(R Z5064 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2095 120),Z5697,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7023 u118 118),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4566,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1420 28),(R Z5186 u78 78),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 Z2301 45),(R Z6108 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3496,Z7200,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7344 u16 16),(R u65 Z118 65)⟩,⟨(R u28 Z994 28),(R Z4814 u87 87),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5368 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z6755,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,(R Z4144 u78 78),Z7458,Z320⟩,⟨Z1122,Z4956,Z1122,Z1122⟩,⟨(R (R u102 Z1992 102) u118 118),(R Z5527 u87 87),(R (R u102 Z1992 102) u118 118),(R (R u102 Z1992 102) u118 118)⟩,⟨(R u113 Z2921 113),(R Z6918 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4374 u87 87),Z7641,(R u26 Z471 26)⟩,⟨(R Z1304 u90 90),(R (R Z5088 u78 78) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2204 u110 110),(R Z5735 u93 93),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3260 u128 128),(R (R Z7064 u16 16) u118 118),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z753,Z4664,Z753,Z753⟩,⟨Z1477,Z5216,Z1477,Z1477⟩,⟨(R u45 Z2336 45),(R Z6250 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3551,Z7229,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z3988,(R Z7374 u16 16),Z172⟩,⟨Z1016,(R Z4853 u93 93),Z1016,Z1016⟩,⟨(R u102 Z1776 102),(R (R Z5420 u87 87) u93 93),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u120 Z2666 120),Z6782,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z354,Z4196,Z7506,Z354⟩,⟨Z1150,Z4997,Z1150,Z1150⟩,⟨Z2038,(R Z5553 u87 87),Z2038,Z2038⟩,⟨(R Z2996 u90 90),Z6941,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4420 u87 87),(R Z7701 u118 118),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5110 u78 78) u87 87),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2233 107),Z5773,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,Z7119,Z3328,Z3328⟩⟩,⟨⟨Z821,Z4736,Z821,Z821⟩,⟨(R u26 Z1536 26),Z5255,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6318,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3641,Z7275,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37572 ok37572)
