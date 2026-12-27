import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s11676 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1614019) (lf 141304358985967) (lf 9371900865823608832078)) (node (lf 117108257235091) (lf 1777815) (lf 3490133) (lf 9445588753031174275132)) (node (lf 129205167055019) (lf 15369543845) (lf 1597552) (lf 129205167055019)) (node (lf 12282405017) (lf 66528306159701) (lf 17046683688) (lf 12282405017))) (node (node (lf 13221798021) (lf 114912455614661) (lf 8658083961) (lf 138546787582064)) (node (lf 972861642219094152) (lf 1827037) (lf 3449251) (lf 972861642219094152)) (node (lf 11142328850567594852390) (lf 66527500509225) (lf 12214992950) (lf 11142328850567594852390)) (node (lf 9224227824150620029082) (lf 1135041811574325428) (lf 837765196256067630) (lf 9224227824150620029082))) (node (node (lf 5167489035) (lf 100949364644900102929465358) (lf 3178789) (lf 9002749779680795328532)) (node (lf 999903581552459918) (lf 1024093) (lf 1179683) (lf 999903581552459918)) (node (lf 133603213615283) (lf 139104127639725) (lf 14228324436) (lf 133603213615283)) (node (lf 103916399665325) (lf 2056315) (lf 954862084565925940) (lf 103916399665325))) (node (node (lf 96217938911371) (lf 1745107) (lf 3440955) (lf 8781496947082539794470)) (node (lf 30239724199943) (lf 1892547) (lf 13087653934) (lf 30239724199943)) (node (lf 11363464594523139899412) (lf 1144045712696787118) (lf 1135023664934125652) (lf 11363464594523139899412)) (node (lf 69823216705583) (lf 114852675792889672658419772) (lf 139650191573046) (lf 69823216705583)))) (node (node (node (lf 1138823) (lf 46734412161093) (lf 140204578889919) (lf 14227996756)) (node (lf 1237015) (lf 9076798002143725928598) (lf 3195235) (lf 8781587031169715273788)) (node (lf 11068532865973856059404) (lf 16577798375) (lf 1597560) (lf 11068532865973856059404)) (node (lf 1474712) (lf 66528306045013) (lf 102266124582956) (lf 1474712))) (node (node (lf 13356032135) (lf 8560262138234951729288) (lf 8658067569) (lf 6936723444023752441864)) (node (lf 10671579275) (lf 1728715) (lf 3375485) (lf 10671579275)) (node (lf 11745419407) (lf 15638249672) (lf 1179760) (lf 11745419407)) (node (lf 4094124085) (lf 8523800631) (lf 116559910174766) (lf 4094124085))) (node (node (lf 112709673787531) (lf 8781650092566125265038) (lf 3457327) (lf 9445777882225291624468)) (node (lf 1351843) (lf 778319) (lf 1335448) (lf 1351843)) (node (lf 8929061900174174208146) (lf 1957999) (lf 1294376) (lf 8929061900174174208146)) (node (lf 103916332548268) (lf 8389615675) (lf 139650057355316) (lf 103916332548268))) (node (node (lf 9731956873) (lf 1744981) (lf 3440961) (lf 9445588740936546369574)) (node (lf 1035923583015338118) (lf 1990851) (lf 12482723875) (lf 1035923583015338118)) (node (lf 12685058197) (lf 62129856913489) (lf 17046945918) (lf 12685058197)) (node (lf 105015911243935) (lf 141304224719037) (lf 12483166266) (lf 105015911243935)))) (node (node (node (lf 7158066364012550996100) (lf 8412670172896167502018) (lf 9445881521099733975230) (lf 1135023662652325972)) (node (lf 10671562903) (lf 14564368585) (lf 3375473) (lf 8781713131959281877052)) (node (lf 15906349229) (lf 16040911015) (lf 17047249022) (lf 15906349229)) (node (lf 67623924949035) (lf 139104664576213) (lf 11543642156) (lf 67623924949035))) (node (node (lf 110511187435657) (lf 13758980235) (lf 2105596) (lf 8707709956493916209164)) (node (lf 837756402512576650) (lf 1663131) (lf 3506557) (lf 837756402512576650)) (node (lf 11745468561) (lf 16040943787) (lf 1294488) (lf 11745468561)) (node (lf 68723570860085) (lf 17114783927) (lf 11677925422) (lf 68723570860085))) (node (node (lf 1171471) (lf 62127843434569) (lf 3391797) (lf 9002857874867945439268)) (node (lf 29140078370853) (lf 1826975) (lf 1294403) (lf 29140078370853)) (node (lf 64325524299827) (lf 69826438324271) (lf 12080889908) (lf 64325524299827)) (node (lf 4228341815) (lf 17114833147) (lf 837769594302578742) (lf 4228341815))) (node (node (lf 3422740499) (lf 9003002018649834406084) (lf 3424585) (lf 7010609518202224869418)) (node (lf 57727112224777) (lf 7852564517) (lf 109964249923656) (lf 57727112224777)) (node (lf 11437260579116744491030) (lf 13577380161132323209296) (lf 12214255656) (lf 11437260579116744491030)) (node (lf 140200551833775) (lf 9445872513899808129212) (lf 113263120072776) (lf 140200551833775)))) (node (node (node (lf 13221568645) (lf 13893165191) (lf 2105473) (lf 17046683760)) (node (lf 10671546503) (lf 761883) (lf 3506545) (lf 9445777915210640457808)) (node (lf 25841409253391) (lf 66527500754985) (lf 11543904300) (lf 25841409253391)) (node (lf 94905178124558541550600218) (lf 139104664330421) (lf 98967723868206) (lf 94905178124558541550600218))) (node (node (lf 11476885643) (lf 8117504253868195217548) (lf 3391763) (lf 6936723447322287325198)) (node (lf 761917) (lf 8389369941) (lf 3408255) (lf 761917)) (node (lf 32439284441139) (lf 68727060930605) (lf 12215058486) (lf 32439284441139)) (node (lf 8389107765) (lf 13872528070710259515496) (lf 100067638165556) (lf 8389107765))) (node (node (lf 96216999387271) (lf 114912724066449) (lf 3424567) (lf 7010528451209908797478)) (node (lf 1026915284114751620) (lf 1990885) (lf 13087146024) (lf 1026915284114751620)) (node (lf 33538661720085) (lf 140203773255855) (lf 13691502668) (lf 33538661720085)) (node (lf 8523341879) (lf 17114816699) (lf 116560447045686) (lf 8523341879))) (node (node (lf 7748434236364146507923) (lf 729111) (lf 3457359) (lf 7010609522600271380530)) (node (lf 32438747504683) (lf 16443613413) (lf 13826023502) (lf 32438747504683)) (node (lf 16577454263) (lf 16577880243) (lf 14227767336) (lf 16577454263)) (node (lf 1144019320927797406) (lf 115457138711704186634747998) (lf 116561923440716) (lf 1144019320927797406))))) (node (node (node (node (lf 1106053) (lf 1630403) (lf 141304358985919) (lf 13825409102)) (node (lf 99516071190661) (lf 2023623) (lf 3391835) (lf 7674728343549600366652)) (node (lf 8633859947400709554314) (lf 9003074085041038983332) (lf 983075) (lf 8633859947400709554314)) (node (lf 1491124) (lf 64329148440629) (lf 95669054717996) (lf 1491124))) (node (node (lf 7231862348606289805445) (lf 128106595147973) (lf 8658083953) (lf 1153044111160246308)) (node (lf 1269787) (lf 1810635) (lf 3473785) (lf 1269787)) (node (lf 11142328850567594852366) (lf 108807456308923179341512744) (lf 12483428410) (lf 11142328850567594852366)) (node (lf 9224227824150619963546) (lf 2023543) (lf 109962840309806) (lf 9224227824150619963546))) (node (node (lf 5167489029) (lf 100949364644899552838074382) (lf 3457321) (lf 6936777493816350752788)) (node (lf 999903581552427150) (lf 14832804045) (lf 1335440) (lf 999903581552427150)) (node (lf 6863008549520194945170) (lf 139104127590605) (lf 1245296) (lf 6863008549520194945170)) (node (lf 139100906021045) (lf 8523849851) (lf 12080513076) (lf 139100906021045))) (node (node (lf 96217938911367) (lf 1728707) (lf 3522875) (lf 9002857875967457067046)) (node (lf 56628540203047) (lf 1990891) (lf 13087703092) (lf 56628540203047)) (node (lf 11363716799950764785684) (lf 1144045712428351662) (lf 1294448) (lf 11363716799950764785684)) (node (lf 69823216672815) (lf 114852675792889672658288700) (lf 109963645616186) (lf 69823216672815)))) (node (node (node (lf 1204363) (lf 117111747322053) (lf 140204578824383) (lf 14228062292)) (node (lf 3691175955) (lf 1777753) (lf 3260771) (lf 8707908141265799938108)) (node (lf 11611234469) (lf 15638257863) (lf 16912769148) (lf 11611234469)) (node (lf 1531963) (lf 66528305913909) (lf 109962706092076) (lf 1531963))) (node (node (lf 84122371432583) (lf 5302231115) (lf 8658034801) (lf 8560226073697495678984)) (node (lf 12550660251) (lf 2056403) (lf 3391869) (lf 12550660251)) (node (lf 16040452239) (lf 15638233288) (lf 1179768) (lf 16040452239)) (node (lf 499771) (lf 7986798647) (lf 954858786031042606) (lf 499771))) (node (node (lf 95117487743109) (lf 8781650092016033906830) (lf 3162419) (lf 6936723459416915230756)) (node (lf 1368227) (lf 1040479) (lf 1597592) (lf 1368227)) (node (lf 1482805) (lf 69826572574799) (lf 11544018988) (lf 1482805)) (node (lf 138551150198964) (lf 8523833403) (lf 98964100481076) (lf 138551150198964))) (node (node (lf 14026940559) (lf 102762974726248130400632900) (lf 3473729) (lf 8560226090190170095654)) (node (lf 1035927981061849222) (lf 1597603) (lf 12483584058) (lf 1035927981061849222)) (node (lf 12148056213) (lf 70926084186217) (lf 138549069316216) (lf 12148056213)) (node (lf 140200551866543) (lf 9445872513900345131228) (lf 12483231802) (lf 140200551866543)))) (node (node (node (lf 4630585349) (lf 5302198343) (lf 9445881521099197104318) (lf 1144030862041284692)) (node (lf 10268893319) (lf 14564368537) (lf 3441009) (lf 9445804925813288452156)) (node (lf 8707709974640019669132) (lf 16577781927) (lf 1245328) (lf 8707709974640019669132)) (node (lf 94902964506261946789871642) (lf 139104664576181) (lf 11543707692) (lf 94902964506261946789871642))) (node (node (lf 10403029131) (lf 8634004080183119200394) (lf 3285391) (lf 9002857861673805905932)) (node (lf 172045) (lf 2056347) (lf 3539325) (lf 172045)) (node (lf 11678351504) (lf 15772246187) (lf 1245224) (lf 11678351504)) (node (lf 68723570860077) (lf 1144050111280365750) (lf 138550143057966) (lf 68723570860077))) (node (node (lf 87420906365067) (lf 62127843418185) (lf 3506485) (lf 8560226089090658467876)) (node (lf 88255274414894044026257412) (lf 106994141370981130044981282) (lf 1597598) (lf 88255274414894044026257412)) (node (lf 29140480991253) (lf 69826438094895) (lf 12215107638) (lf 29140480991253)) (node (lf 4228341807) (lf 16980598971) (lf 109963377180726) (lf 4228341807))) (node (node (lf 82814444134824463330082835) (lf 8117540287063797563540) (lf 3359055) (lf 8560136020396645777450)) (node (lf 1333122667058085924) (lf 15906709733) (lf 13691805772) (lf 1333122667058085924)) (node (lf 11437512784544503578662) (lf 13577380161132188991568) (lf 12482723880) (lf 11437512784544503578662)) (node (lf 140200551833759) (lf 9335178535360133824700) (lf 13422690376) (lf 140200551833759)))) (node (node (node (lf 10000375941) (lf 8486430125394151096454) (lf 70927023841401) (lf 16912449656)) (node (lf 12282224791) (lf 1007691) (lf 3375481) (lf 9445804950002544263272)) (node (lf 61026049810471) (lf 66528037642313) (lf 837765197866680366) (lf 61026049810471)) (node (lf 103916399648923) (lf 1135041812513980628) (lf 100067235512366) (lf 103916399648923))) (node (node (lf 13624500363) (lf 8707854109071898132620) (lf 3375389) (lf 6936777490517815869454)) (node (lf 10478164998019837231116) (lf 761941) (lf 3441023) (lf 10478164998019837231116)) (node (lf 92487031319405306755432466) (lf 62129722466349) (lf 12483493946) (lf 92487031319405306755432466)) (node (lf 499757) (lf 13872528070710259515480) (lf 102266661453876) (lf 499757))) (node (node (lf 96217938927759) (lf 114912791199944) (lf 3473719) (lf 7010609516003201613862)) (node (lf 1026919682161262724) (lf 1876163) (lf 11544059948) (lf 1026919682161262724)) (node (lf 64325524299813) (lf 1144045712696983758) (lf 13825720398) (lf 64325524299813)) (node (lf 8523341871) (lf 16846315707) (lf 12214730806) (lf 8523341871))) (node (node (lf 1220629) (lf 974919) (lf 3490127) (lf 8781496953679609561138)) (node (lf 32438747488267) (lf 15906676933) (lf 14228676692) (lf 32438747488267)) (node (lf 12282290327) (lf 16846315699) (lf 917544) (lf 12282290327)) (node (lf 9371806279240076607646) (lf 115457138711704186634616894) (lf 13691191372) (lf 9371806279240076607646))))) (node (node (node (node (lf 1138821) (lf 1663171) (lf 141304358953151) (lf 138552290541646)) (node (lf 117108257235077) (lf 1630359) (lf 3318163) (lf 8560226102284798001212)) (node (lf 8633913991695749628042) (lf 7047274535) (lf 1335416) (lf 8633913991695749628042)) (node (lf 12215287960) (lf 68727597867093) (lf 98967589650476) (lf 12215287960))) (node (node (lf 11208351879) (lf 128107668906181) (lf 70926889590897) (lf 1153037515835310142)) (node (lf 483355) (lf 2056413) (lf 3187075) (lf 483355)) (node (lf 11142328850567594819598) (lf 128108541542600) (lf 13691387980) (lf 11142328850567594819598)) (node (lf 9224218816401005428890) (lf 8523817079) (lf 7822347324439237607470) (lf 9224218816401005428890))) (node (node (lf 5167751181) (lf 131405532717255) (lf 3391789) (lf 9002812830075578630164)) (node (lf 8191210140077751713934) (lf 16980353237) (lf 1179715) (lf 8191210140077751713934)) (node (lf 8929061901273753084066) (lf 139104127590573) (lf 1245304) (lf 8929061901273753084066)) (node (lf 139100906021037) (lf 8389615731) (lf 12080578612) (lf 139100906021037))) (node (node (lf 113811198828687) (lf 1990867) (lf 3375425) (lf 9445579733737291612198)) (node (lf 819750800901554310) (lf 1925315) (lf 12215148598) (lf 819750800901554310)) (node (lf 12685058227) (lf 62129856946281) (lf 1294456) (lf 12685058227)) (node (lf 105015911309471) (lf 114852675792889672121417788) (lf 113262180548666) (lf 105015911309471)))) (node (node (node (lf 1597579) (lf 125908377215173) (lf 140204310388927) (lf 139652204838996)) (node (lf 3691175943) (lf 8120901717) (lf 3309923) (lf 8781695117560772362300)) (node (lf 15906218155) (lf 15638257831) (lf 16913031292) (lf 15906218155)) (node (lf 33539064487979) (lf 68727329169461) (lf 113261241024556) (lf 33539064487979))) (node (node (lf 84122371432581) (lf 13893214411) (lf 17249059068) (lf 8559955859918876213260)) (node (lf 12550627475) (lf 1728667) (lf 3416479) (lf 12550627475)) (node (lf 131403384971407) (lf 16846282987) (lf 16912613500) (lf 131403384971407)) (node (lf 8389107771) (lf 17114783987) (lf 9371900848231422787630) (lf 8389107771))) (node (node (lf 112711552868493) (lf 44535523156041) (lf 3277107) (lf 6936777502612443775012)) (node (lf 1400995) (lf 1827023) (lf 1294371) (lf 1400995)) (node (lf 33538661834789) (lf 69826572574767) (lf 954858789118050350) (lf 33538661834789)) (node (lf 138551150149804) (lf 8255332411) (lf 1135006070466281524) (lf 138551150149804))) (node (node (lf 14026940557) (lf 102762089264516544363790356) (lf 3522881) (lf 9445777892120896274470)) (node (lf 8486322024707295297670) (lf 8929278100447367282850) (lf 13087752250) (lf 8486322024707295297670)) (node (lf 16443154597) (lf 62129722695761) (lf 11543085096) (lf 16443154597)) (node (lf 140200551866527) (lf 9445872513900345131196) (lf 138550948364346) (lf 140200551866527)))) (node (node (node (lf 2483134469) (lf 13893181639) (lf 9445881518900173848766) (lf 983152)) (node (lf 12282175639) (lf 14564270233) (lf 3457393) (lf 9445831947411052724284)) (node (lf 1433647) (lf 15503777959) (lf 1294480) (lf 1433647)) (node (lf 94905178124558541550665770) (lf 139104664461525) (lf 138550008840236) (lf 94905178124558541550665770))) (node (node (lf 13624254603) (lf 44535388872717) (lf 3293443) (lf 9445777877827245113356)) (node (lf 499733) (lf 9224371956932425629850) (lf 3359103) (lf 499733)) (node (lf 1425580) (lf 1941613) (lf 11543969836) (lf 1425580)) (node (lf 8389107771) (lf 70926621122665) (lf 139649654702126) (lf 8389107771))) (node (node (lf 96216999387275) (lf 114912858316945) (lf 3359031) (lf 9445777891021384646692)) (node (lf 99517413499013) (lf 1892581) (lf 1335336) (lf 99517413499013)) (node (lf 64324987412517) (lf 140203773485231) (lf 12483543098) (lf 64324987412517)) (node (lf 8523341883) (lf 17114816755) (lf 112162400469046) (lf 8523341883))) (node (node (lf 12013707411) (lf 9003002018649834406036) (lf 3408207) (lf 9002857878166480322602)) (node (lf 1333122667058085896) (lf 16443580645) (lf 112163273179212) (lf 1333122667058085896)) (node (lf 11437512784544503578646) (lf 7852679219) (lf 13422362664) (lf 11437512784544503578646)) (node (lf 140200551768223) (lf 9445872510601273245884) (lf 13422755912) (lf 140200551768223)))) (node (node (node (lf 13221601413) (lf 1646665) (lf 8658083965) (lf 17046683768)) (node (lf 10268876937) (lf 1007643) (lf 3408249) (lf 9445831971600308535400)) (node (lf 61026049810447) (lf 66528037642281) (lf 11678122030) (lf 61026049810447)) (node (lf 7010609527555859234970) (lf 1135041812513980596) (lf 819750797746552878) (lf 7010609527555859234970))) (node (node (lf 7453250302387237781643) (lf 8707854107422429315212) (lf 3391773) (lf 6567779561946705330196)) (node (lf 999886538786652302) (lf 8389369933) (lf 3473791) (lf 999886538786652302)) (node (lf 102816619602099) (lf 68726792233005) (lf 13691453516) (lf 102816619602099)) (node (lf 1024061) (lf 13872528070710259417176) (lf 837768494790950964) (lf 1024061))) (node (node (lf 113810124972175) (lf 696403) (lf 3359035) (lf 8560136018197622521894)) (node (lf 8412526040113556504708) (lf 1925351) (lf 13087637548) (lf 8412526040113556504708)) (node (lf 64325524299797) (lf 1144045712696983726) (lf 14228373588) (lf 64325524299797)) (node (lf 34638576148527) (lf 16846250171) (lf 12214796342) (lf 34638576148527))) (node (node (lf 5704687637) (lf 974871) (lf 3539279) (lf 9002857882564526833714)) (node (lf 102816082665643) (lf 16443547845) (lf 116561319690324) (lf 102816082665643)) (node (lf 16577388711) (lf 9224480056519836713138) (lf 983080) (lf 16577388711)) (node (lf 1056831) (lf 115457138711704186097745982) (lf 116562057658446) (lf 1056831))))) (node (node (node (node (lf 1204357) (lf 1613893) (lf 141304358887615) (lf 139651802185806)) (node (lf 117110136316053) (lf 2023575) (lf 3514795) (lf 8707800054874742849596)) (node (lf 1417261) (lf 16040927463) (lf 983107) (lf 1417261)) (node (lf 1491096) (lf 68727597867061) (lf 100067101294636) (lf 1491096))) (node (node (lf 11208417415) (lf 7969930299079227113608) (lf 8658067577) (lf 1153044112905076798)) (node (lf 10671579283) (lf 1810587) (lf 3219847) (lf 10671579283)) (node (lf 11745452199) (lf 15638249700) (lf 14228258900) (lf 11745452199)) (node (lf 9224227823600260169882) (lf 8121147447) (lf 113261375242286) (lf 9224227823600260169882))) (node (node (lf 95117487743115) (lf 131405532684431) (lf 3359023) (lf 9002857866071852417044)) (node (lf 303139) (lf 16980353229) (lf 1597584) (lf 303139)) (node (lf 8929043885775664726162) (lf 139104127393965) (lf 17046896766) (lf 8929043885775664726162)) (node (lf 139100905971885) (lf 8389615723) (lf 138550545711156) (lf 139100905971885))) (node (node (lf 9731956877) (lf 1728659) (lf 3408193) (lf 8781505954281794551846)) (node (lf 1035927981531652258) (lf 1925283) (lf 13087719478) (lf 1035927981531652258)) (node (lf 16443154611) (lf 62129856946257) (lf 16912728188) (lf 16443154611)) (node (lf 140200551866551) (lf 114852675792886373586534460) (lf 116560715481146) (lf 140200551866551)))) (node (node (node (lf 1597587) (lf 117111478853765) (lf 9445881521099734106334) (lf 116556286525524)) (node (lf 10268893331) (lf 8120901705) (lf 3211625) (lf 9445777904215524180028)) (node (lf 15906218149) (lf 16040911047) (lf 17046986878) (lf 15906218149)) (node (lf 34638576115755) (lf 64328208916533) (lf 116559775957036) (lf 34638576115755))) (node (node (lf 110511187370117) (lf 15772262603) (lf 2105598) (lf 9445480640251838119948)) (node (lf 12550627467) (lf 2056395) (lf 3441021) (lf 12550627467)) (node (lf 131403384938639) (lf 16040943819) (lf 17046831230) (lf 131403384938639)) (node (lf 4094124085) (lf 17114783975) (lf 11677859886) (lf 4094124085))) (node (node (lf 774698310208405636) (lf 62127843434573) (lf 3375413) (lf 9002812838871671652388)) (node (lf 1466531) (lf 2089183) (lf 1335454) (lf 1466531)) (node (lf 33538661834773) (lf 62129856700463) (lf 11678236718) (lf 33538661834773)) (node (lf 1564735) (lf 8255266875) (lf 102266795671606) (lf 1564735))) (node (node (lf 936828446616682632) (lf 102762974726248130400632852) (lf 3547567) (lf 6936777505910978658346)) (node (lf 22542605918217) (lf 7315726437) (lf 13423370312) (lf 22542605918217)) (node (lf 16443154581) (lf 13577380161132323242064) (lf 11677319208) (lf 16443154581)) (node (lf 105015642808479) (lf 9445872513900345000124) (lf 139650460008506) (lf 105015642808479)))) (node (node (node (lf 10000343173) (lf 13490512007) (lf 9408965512754617893054) (lf 16912449648)) (node (lf 10671546515) (lf 1007709) (lf 3482023) (lf 8560226106682844512324)) (node (lf 34637770743847) (lf 1908841) (lf 1179688) (lf 34637770743847)) (node (lf 94905178124558541550665754) (lf 139104664461493) (lf 139649520484396) (lf 94905178124558541550665754))) (node (node (lf 11476787339) (lf 59928551661581) (lf 3514795) (lf 9445804899425009385484)) (node (lf 499725) (lf 6241820749) (lf 3383707) (lf 499725)) (node (lf 1466419) (lf 68727060930637) (lf 11678187566) (lf 1466419)) (node (lf 499765) (lf 113643749955258445950943320) (lf 6863008549512073887796) (lf 499765))) (node (node (lf 87420906365063) (lf 114912858284177) (lf 3408183) (lf 6936741474914936373286)) (node (lf 125906229502117) (lf 1925349) (lf 1597480) (lf 125906229502117)) (node (lf 64324987412501) (lf 140203773452463) (lf 13423067208) (lf 64324987412501)) (node (lf 4228309039) (lf 17114816747) (lf 113261912113206) (lf 4228309039))) (node (node (lf 12013756563) (lf 974937) (lf 3440975) (lf 9445579735936314867754)) (node (lf 1400875) (lf 15638241477) (lf 13825761358) (lf 1400875)) (node (lf 11437512784544503480342) (lf 16443662515) (lf 13825065000) (lf 11437512784544503480342)) (node (lf 1144019321196298414) (lf 2089087) (lf 139651399532616) (lf 1144019321196298414)))) (node (node (node (lf 11074183301) (lf 99135754527527676485877828) (lf 70927023808625) (lf 139654889193596)) (node (lf 14563877013) (lf 104576584825608356753915930) (lf 3424633) (lf 14563877013)) (node (lf 61026049777679) (lf 62129453998121) (lf 12080775220) (lf 61026049777679)) (node (lf 9224227824150620029098) (lf 1135041812513849524) (lf 102266258800686) (lf 9224227824150620029098))) (node (node (lf 1155085) (lf 100949364644900102929465414) (lf 3490077) (lf 6936714443421567451156)) (node (lf 999903581552459926) (lf 761933) (lf 3539327) (lf 999903581552459926)) (node (lf 102816485367955) (lf 139104127639757) (lf 13825671246) (lf 102816485367955)) (node (lf 4094074925) (lf 13872528070710125199448) (lf 113261777895476) (lf 4094074925))) (node (node (lf 113811198713999) (lf 679955) (lf 3391803) (lf 8707709970787567370278)) (node (lf 30239724216359) (lf 1990887) (lf 11678277678) (lf 30239724216359)) (node (lf 64324987297813) (lf 1076488969238724782) (lf 116558836727892) (lf 64324987297813)) (node (lf 69823216705591) (lf 2072701) (lf 138550679928886) (lf 69823216705591))) (node (node (lf 99516071190675) (lf 2023641) (lf 3391829) (lf 8560145037491505184828)) (node (lf 102816082649227) (lf 16443547813) (lf 1335408) (lf 102816082649227)) (node (lf 9076653868811560468630) (lf 2007157) (lf 16912449576) (lf 9076653868811560468630)) (node (lf 175930450886716) (lf 115457138711701987074490430) (lf 954876378217087054) (lf 175930450886716))))))
set_option maxRecDepth 524288 in
private def p11676 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ce16f839c88c7118c259406387b2105a00cc2130031018603080630021160e19084848adb0f4c0e183f288ff0ea423f44b7840e08a2256c20706fe1b02253c1f3017d128636c826e893f0ec40f98416893307b424bc3d90821123e1a683fc891b09f41dd448b81fe068a11cc0ab018908c6118823887ff0ffc247422f845e0ad209dc455027510de21b849889130e9423fc3c305950e86158824a873f02f405581f685b30e8416c839e8873025c03c4001800210e2237c2c103590c0601083010191103e1e8840e803308ac11f4017802e006413943fb85a211fa069c2c10d5d00260668008818f031c069426f84ba09ba135c25d04d50b2e16583fa87fb0b2c1fe43f985960fe2121c2c9048508fe164823e84830b24120446388de118a1ffc4a707fd110e24b84428907128424f429f895a0a7a039c4ad00e511462568450888b12b4222445d896e1172223c4b7088d0b4e24582d28873123416943ff89120b4a14fc483053d01ce21c807286ef024405f436385960ffa106c2c504190c1e1678306859b0a5437040db8196036a133c0cf06ed037606683628193032406e42118402084203cc26700f103b606580ec81d3032c07440e78196039a072c0cb01c909ce130827284670814119421b8406086a082c0cd02090926166824884970b341254417859e105a207c2cf081d104e16784128293033c0a44147819e051a0a1c0cf028505160678144882b033c34f40c385a2030a05ec2d1017902fe16880be88230b3c2084265859e1052085c3ad04c90016085800486870b441a14535811e0282062c2d10189146602d80ab03d2030616880c087471b441dd420d84c20e541064307875e0c1a140c2cd042a0a22054c2d1015109d60298057002109c61d383ba825714d413a82710d660a542c8859308560d142c4828107a20b3c2a585190b0604ac194c32903fd09d637281ab0d660b3c2b6854b0a32164c2c8809108560c742c181ff08d2128424f827503e6030c02d813484eb164c2c38183090a09d4146858e8257164c2b68591063a0b3c2c5828f090a0ef42c383a303e6105c061812b0269160e0e781d30186016c2c146b38dca06ac2cb83cb03aa1aca374c46d03fd1ace16586b30b251b9e147832107791b9613885888dc70a9c15983f288e3128423846e181221b2601880a08d6710841d283fb096b1b2425a458d87960b2c0ef83a907f5117e359845e890f0f2c0ef819e890b0e9c1de4435852609d2173c2d103e60b9a136c25d04d90e66104821e80030004242843484eb0e6413a444d859e1132240c487090111ce25b8472827b0f4c0e1813c84e3152c2c682708dbf115423246dd84f209dc0bb46db84ba0a3403e838b057609ba18ac2610629163635a858c892b125c24a458d8386060a198c2c707d509c62c6854b07a607b405581a1019e0cc43568186841b0834138433187620cc436346ad83da0b3c356458d8b1a164a35dc2d10d591a8e16886a284eb098416282748b1b165c2b683a508420b2c2a585190a6a0b4405586b501221ab405e8587039e07a4028805d0b06163406f835307fe049425e8449892e1122258c26104e912ae1dd84b109551a9635b846686630f640f380ab0d76068c35283308db31b5c1dd46bb85a2026c05580c4847b0ac411e44b1895a127221fc43f090e12c20d8c3c9070e06c41f146b585a21ad2226c1e708990a8615382a10d751b5e23d849c8dab00b40158010883b0e9420e445782ea065c22b86d3895a117a22ac4b708a90d561aa86ce8da31ae424d46cf875a0ebc176446d88de11b2345c4bd08f3125c23c413b874e1a2a038c17302ee01c409d419f8272067a366c2d103da1a8a13ac08704e91b2e147831b0779116625084588d9312dc1be46b18d6212d21bec46503fd099613283d506f91b1e16783d903da105a362c261058609d2361c26104e91b0613082708d7f0d541ab82ec835b0f240d683e28d7b04e433c413d827a068235dc09b017d02a6054805301791ae625b84b48d5f06f435746b7895a12aa35ac1e501361a8a20ec2cb0786107435783fb09561ace25684b8860f0c1c207443d895a10f2358c4b708c91abe20e83c307c51ab604886a2862b0b0c105827286270c541898288889b0f64173c3b1082103ae065831501d505f6065818302fa0a2418a844c80ef0b8c173807702911aae07e81cc8d530fd422044a585fa0e72226c02901d1085e10b801081d700a4075444b815e02b400843f5894a112a1f6c3ed054a0fd2081c0290511036e01280e880130394073800905ba041206cc0c900420c0406d40058192049c00280d905aa0b5c35440058006001407482dd020510ce219844c8d5303a4004810286ef0ddc0a44331806e0cc4081432b85f60faa01dc03b05690ca624f84a108d1089619582d50651088e112822305110f76198835e87b70f741ed82ec88ff0d0c062832f81520042196c32f065a0ad223dc4ad08fd10de21b847a8bc7178c0f485a28d4f0f4c07e81c503451a9616783b107b2105c09681a286c70cc4082436186c60b741b0419f814a06bc0cb419d833e0acc0ce4343812e029c062433f867e0d0c1764345835606ec2c4434186820d1417646a3815602fa350c1d10d1704e40ba4369827206a40b1436786d20d9c34540358592180a019c033006a0ad234fc075028d) (ReplayFast.packedGroup 6 0xc04c400d801a003c058848a843b04ac10e43a383a21af210ec593084e1652108c21d0422123a0cdc19b00ed0e7e0f282b3093d0a6e02d824882b30a6c0ac437b870a0e941d14151858e0d1c0a8423983d208e21b6c43f01750d9e05583d903da068a183c6930cee046c332428583ea019420b82af0566092c14280c485ff0ae41c2841c85db0d3c09240cf87161282066c0cf019a069a14cc091017904ee1e48387037204e41d382ed05320f8c17f84a904f204ea176c3a7032e115c246846084b309642b5838d0abd09661c3838b0ac1090e16783e684630efc31085cb071a183a117c22f06ce1a141b28686845f1a24346836d0d2105f61e8830682f717040bd817c844f0244359420b82720dec2c641b38c4a1704334415f879206cc25c415d879206d4052819682ab02ac0aa415b85ce0acc0f2415984f6090a0abc22f05d905560f486a681fb03f424440e9805203a20a9c6b10b1905461e981c507e1053e300862a829b0e7c0fc4093829e024c0a9815b029a19120a7c151029e19440ab864c829f053c0ae864e82a318f431f81510c81054e049864302aa191a049c15f02b2054c33e4049816e07fa00ec09300ae02f200bc031052a0b0c105801d04b2005c1138081042e012411842e3849e0b8a315c6150846187201bc0370209173625784830035129e1498085094d12c614984b080f3029c03c426585260b0c13286c48b23076c34142578122030a0f1c1e301be199a120c24f0481018e0f5806280bf095c02f448b84c6164219cc34707e509361e48339049903e607c8122876f0e2c36d847b093a0c52077c62b0ca603bc33542bf876e09ba0dfc1bf057d02ce31a80b30c91112e225848b0021160e18e8484848b0824279422d858e01341a3822c811f01fc0474017852a021400b421b812a0ec40f384ad00c60b3c1e98261058a0a4c24b828908960c3c10d8245056912b606780cb02fd110618e84ac88230c742e64215863a0dc202fc21500bd067606780cd03390eee1c886a284ab0e1c138424d83660f92056c28f0b05023e056808e835b0e140d64101820206720f8c3b103e21042116c22d04aa08ea107c441018d006e14683ba802f083c00b801b003e008a00cc24d00311a8e35f868a8c2309441b845cd86520c5229ac39907c5129613984a50d85123613c848c843f0c6c1478483043e09ec365444d88621132229c1b908a50bee1d881e700c5084617d8210895b0ca424243998d4a07fa1cbc39707260bb2199c253073108ce18e831480770f6401d81a3066608ca246c48309190efe30885350b99085e1018216843f120c23883bf095a087a345c3b103e2105a15bc22b056d12ce1cb83930d7d10462188410872b0e5436142d585aa12ca1cec2db05d20e72308c535071618421d9c2e105d20ecc1dc432585b60b84192435d85c2080c172820506b9128614684a086570bf41084307860e0caa03ac0750291170607280e7004e0c4a01dc2cf07b200ec0d14535870a0e1c2e044b981f20662253c017014110de0e9834f03fe0dc424a846a87c706e41c383e286df0d3c120843706dd09061a7824088a70e1c19b83e08773080c131828880670b3c13082c507a200ca023c0470096004209fc293010214d2047c13f00f3023c03c422980621abc1144195886206521bdc4b90da6065a15bc25d056e0a7a1bcc241086e0dc218ac3b904ee0efa171c34b06c61a2c12042df83d21a8a165c3d103ea104215ec3d108220d5413f8314828f0ec41d681468493026c0f780c280bf017c1ac824884bf0af4229407384be01ca0a0c4210281079604d84a6827b079409e429186f20b8c16f835f06f6105a106c291041905061e581d50595042e0a0810a85970e9416546cf81560b441e982c705691ace05580bc8d5f0b8416d83268d3b0e1434e467184020ba416d829304e61b04043839c86bb0d7412543ff87fe1402114c20104060a541144497859e098c10183e787620f9a247c24d091d0f9e04a8288853b0bb42158508832b07ac24b4193832a0a740c943e187c20a5c1f341a5819e03340d246018856108430c430d861a039a26bc4d709aa1b52188c31101cd009601280e4891307040d1441f806e03720b9c31101b505c60b9827d02e10ff61a983fc87f30e9420f83f88837106c24441e1879607822bac293005a021405043ed863a0c6c2ba42fd85f60bf41f643ff8a120c6c277432f8a0213bc12884f886570bcc193432381f219c218ac2c5072a0cac36042f98b8a17ac09c85dc857f0afc02280ba80430ffc191401f803e0084139423f853608fa13ac2f9073909961ce82fd04e5007614883148037006c00e82728183025c13a8099812e030c0608099065d0166367826480ab015402c801086ab10441aa8412890f02ac06041438286025e0538097017d10e60538438835f0b1c1a383f082c70e2c36d807d035e04e40b1445f890e117c2c64241845609022d6c601069e16b2255c05b0185114e1e4833707c90c2e137816388a6058a17fc3870955032617f80c886130c2c184828885e70bd417941fb85a20b3c0fd43a387860e8c165469f874a0e9c2f04481851a0e1415c84a088a7120422944ab895606c21ddc38507751a0e1a6836285e70bcc1f64591840a0ad2247c2090d0507860f0848e827b02ac09e458b87b206821dbc6d7076d)) (q (ReplayFast.packedGroup 6 0x141404882cf04d200e4072800306220c340758025003a101415382ad0562009c125829500da180c2fa825b042101b60e3822f00da0fcc0b681128073037c04c8657080e064408c80390c720174301404d858e0d1c116804d07e6180c1bf82ed04d60144103823d017902ce0c68134809f00a42a286ad0a5617ac1e480a501ba06f415d804f03fe1194233845d0d6e06641f280f7066a0f7c2188615066e17ec02680b302d205ac08940b38c2a15f416685f5044a0c7c059404f831a16c435685eb0b26013c30a40c5818a17440eb85a081bb17740e885ea805310a401440c583a607442ce401f81ba031400f40fd835606f42f640b182720da4185844f04f209dc05840f98cba0dac32f4075868e0cc2033c3d90a9e15442a581eb01f90126304860b0a4e10ac03a85d902be16a42ae81d7074e150407c82270d5a0174217860d06c204bc13984bf00ce11b4024863681f310ac2ec81d70bce06ac0ff846508d211542418579011b037c36e8582811706ac05281d702721a840cf816106d205c40c9808b011a0a5c1e683cf05e2038c07d80bb002a000203ac52702be150404a842b0aba16a435a85e70356074c03a85f90af207fc18e84650d72078430681f3073e030c1a4805100ba08042fe40758d6a179c0e98095085607fc23284470d720784306807503e60e7c03580c30692163c02880f882bf15040af8526830b024411c415f885615740c680e7019218340e785e7028b05040d584b4825f051409785ff069a16920a2c5ad0c2504be1a9834b0b55013e05282c1009d049e0e881a9027207fc14c819680d70d1c0f98091009a079406182b100d501d60f282b308620b9a035c06b00e9047e04b80610185013e126846302bd008e195802280730b2415b401f807202f2005c2c50602007c09440078016001c027406386ae0ebc031411d873e04bc061411b858e0ce2076c3d9034d036e0d585e4817f06dc0d585bc813f0b141ca409383da0a1203ac2c7047501661ea83d70d7e016201fc07d061500de17b82f50d8100161e880050b8e0acc04f803f006e100c1bb403787b20f440e58005037a01d401b803f012616642dd85b903ea07443404093884e171201bc09f00ea0f6400281bd07a2072c05f855105660ddc04883d90126047408a83d707a20acc15582cf0806102434980bd0a3e00dc00e805d060e03b42df802705aa0d3c14982310d2902fe21380050b89027e03a81848127074c0eb85b680eb0acc0f2803f800a1542013c313004d001600282b303ca060a002c005023606e41e082c10aca109c29a403d8daa0282002c2b3017e079400285308053109c30a4005817e001415981e5023d001615980bf03ca046c0dc83d107b2072c1ea82a5000a01d401482d904b2191c03e855c80530a4c2524005856602fc0f2811b037207f400283870ac900160e78095076205fc1e883d903960aac16780290cfa063c33a8127000a05ec04f80928053073c04a83b102fe0acc25683d107aa0abc15582a5059e0b641ce82d5052612942538081048605ec03d80290022049c06d803d007e0b04052836d08dd02fe0e7811b03720f441ec81cb07aa0acc0a280bf074606141bb8552817f02fc08fc3d90aa902fe0e782b3017e02440c2411d88161004340411982320474330411b82360f442b3411b82360f441ec85ec82370f641ea82b303ca05141e881b70396046c09c85de82370acc0f283d10bbe0f5c1e883d9078207440cf867908c2102c0fa84590cf605c42d9811f023618ec01b866e85331174232428b896a11fa142c0ab0b1504ee213813a850710ac208427388461642131c35d001900ee151803a84bf0a3415f4215849e0dba100c24f06f107ee2158214833710942294103884e0f8a013c1fb01da009c0814173812215d4060412f825e05ca096c19b065900be14a802f01410316096841e80330d6404881f500ca0a14062828307410036265825f09a6003404882d10a1213e410282630a220e9421086b501921aec1d984e1039e0a2c1498295048a0d4c27d84ef097a0dec23c850d0032080212fc4d30d5a003600684ec848b0d4c0ed83628413082436342298932082614386cc81a70e1421383a50b9a034a100c6cf09e506b62e681ac801b00342638229099500362848299001a0b1410084cb05261b041bf827300f610d4104832507fe138c161825f062a139c24e845106d1082617282e905d60b8416d829d0a010036006832f04b614241928201048a13c427e84f504121a5c19084d8848b0034284832f04b60c9410084ef06361a5c12284fa801b0a641638325031613e417282e905d60b8416d81ab07fe0cbc280829d05860b3c1e8800d098e132c048843709c207d425542c385d20bac16d82e505c2140414e84f90a220d6c217834b0d350a6628482e905d60b6c17282e108620a64280829d07360c941ff850d0d3a13ea14cc50105320b0c265429985d20bac16d82e505c20a74192825b065e0ffc34c405b80b60a62161c2c30ce1097e13182030526090a0dac1b504bd0efe2da81d30bdd04a616286c081b704a406d4257816e02d4316423f896a0782109c6b5030507761098251069608fc1fc418d83ea039e02d82568193024416f401f803e0322058c4550d41026606f81dd0cb2063432d400f81ce0c441d7840e8007039c01280e505c2) (q (ReplayFast.packedGroup 6 0x13fc1bf8282809b05bc16640438136148402680010a4214740d5851701be14a42158119008607fa04dc59f0b9e075c00083a70a4613a40c1814b0ae6037c2f4842b063a026c2f3828d057604642c180b509361274251825f08aa11ec2218389070201c413680f501e60fd4009820e81370b441308293086a021c2e08431059a0894336409380020a3407e85ed070a033a03ac2d10406081400683b900ba092c20680c28007000434f85970bc217bc065852f03ee06ac074860d02c603ec2e4861f038e01d4001865a80a7024400086ad0d66165c28785110a5e015c0298213011e07040238011010600bc2c085f706420894300842f04ae1a3a011c1c302a2011c06a8022807f0aec000828d007d02361848037806e0c9a03cc52300f214b2025c2c103610086234848308ce1adc2328455070e040c12a83e1062a0f1c1e2828f0dba0bbc1828020803f14c428981870536007c09a403f871600fa022c0450676042200fc5310a26007c2a18001074a108402586b5053614ec29b81ab021d012e289801f0a86000429c81d9074a1084098853704e612ec24184590119007e28981310996132429885130a8e024c0008543085614dc0c48121073e026c0f9815b003e0304061843100960354028805d038e044c29f8335068e085429e4121812614ec29b81d30a8606ac000842b0a7207fc232846908aa120c046c08d0a65024e00085470242071428985310d6a082436685390a3207b40498367069202241d38537090e04dc07b81d700a205d4091844908b504862a38431045214c2086c25106360432069c1bd0002034c210854d03b612d420d411988561102088c3290159033e194827080fb0aec03e80ce821f09cc0ed84b4821b0d2c1b8849108e61ae40ee40fb857203ea071c3cb01c500ee158803a81a7034c000410b8c4e06ca082c19d089503ee21381ac81c7077c105403b855200ea065c073077d000e065800280f3074409d404d83a2075c28d403d87b207ac07686ab034100a6253811e80130a4c04384b10012059c21c4009812202a401e4001800201242a28565001210640a7802902b603ea004c615001216c42a285050a120004024852b0aca05cc0e780790c3a038c35a8181009a17aa071c173012215d4054814d00ae038a03cc5450a0a142400080490a5615940b981cf0d5a07cc2f581ab03fe119422e81830a0a14240b981cf012202a41498435010e186c050815d0daa04dc03c40fb886a060a004c5450aca14ac30a80c9053606342f585dd0012187207cc1f5057901de13082930486125c1d88095059e0e7c0f9830f095a060400282e708620b1407c807706be091c10c834307f6099c04286c281f302540bd817e81e30f44162809f07761b0a02cc05906a903ae130829304860ec404a82810432086a074c50f03ee14440b940e381c60042072c0bf0491038e034813e80130764211800881c30d3c308407780ee0cb206ec3db02ad02fe040808500c1010e36f86dc8073176c2d780df0af500260d5800880031594000814f0a5600e42e280dd008617ac22f85dd053616c430a80dd0072010c2f581d5009b02fc11f40438aca084c01cc52b0aca037402685b103b6010c0de861b035617ac1e981bb0b26000409e85dd07521514113806500a2180c217814f0c2a00e417185fa809b010c0de861b0376164c0d585eb02aa1592021c04d0002053c29585650a8a03742ee81d9008600242f5404383b20ea4064806503fe16c4021860281bb000430e40c583b6153a059c1d90aa502c60ed81d90b3502660ec81d50b9d022e022852480eb17842c080df0b6901ce0ed81d50b3d01b60ed8353048a05641fe406b837606f42ca406580ba089a027c1ff00871ac41224041835606dc2dd403585120c4c074401580ca0612004c15303fd00062b2852b0012001400a841905ce15140c686ad0b62031401a80010c2900d617c85dd087611540b880df0af900060048005009e005420c85450d5a0aec03681b705ce177403e85eb01620dfc03585fb071e0e0c05282f9031a03142d885030a0e097405d81bf008601042c9807300a2017401a8603048208ac23a8477053e11443698459079e022c0b8827d075603840004073812202f415383ef02220faa035c2c700ea07241f740158a5618542a2818d0b621ab42f581d300da06dc048804f0012001400a81f3093e030c00f805100ba180c039806b0bf60904374847c80e717ac0e483230b2500562f581d3014a140c28381b700fa002415d85dd05f207fc09380b108ca119c1e783cd071e115422e843d08a205c404581930176058407180e104fa03ec00a800180e60002036c0090b89013e2b28029086209a400482d90a8a1ab405f81cb0d2a17141c6861a80130024026c1810a8900a6014861a8073071c0d7400980121592013c393021500262a2804f0d5a14ac2ee861b0bd606340d585b10012106405981c70afa003c06f861502fa197407c831f021e17d4325803101e218a2004c5450d5a14ac0c685b10bd606ac052804f0c360f4406e85dd01220aec05981c70afa037c0ff846508ce111c22a847b02e21b740138009009a1852013c00f0cc9002630a85dd031a16c406f81c7012202a4356802701ee0024082810d0242197c16b82dd06ca0c9c32e40278bf618540e3818d0b620f4435685eb0bba) (ReplayFast.packedGroup 6 0x75c0ff84690906006c2ae80870526119422a80df015a05dc2ab80890d9100160038005001207c40c140098012000c2a785670aa200342268554801b0004213804b03a60e62004c003003e00042a885150ace153c2a982c1084e0e9c03e855d074e075c1c38427099e134426681ff019e11942338279051e115435b855702ee005c06f855903360082003c5690007000c00f8007001206040048001074a108414d81ef0122000428f8249012e0a8426384c300fa018425385268013002400680e7039e03240dd80010842003c00c85ce801f060c006805b054e039c0e780c9001206ec0008421001e10d400c80e7039e032404880a9037600042f382bb0061003e0dd800108420064276807480130034064800902620d12004c00d001e04c402d82a701ce073c00084db09ba0024095858f05fe1652007c00d00b6028c0648001084204c400a400d819200340d58522801b032404c8001084200a2003c0010006108400f80070376003435a807300461ad40dd8039000100360dd800108420fdc04880b1002207dc00e80a9001a025c061805700ba003c011c0190b3d003e0dd8001001e060a00ec0110162008a008c0b10376000421083f7012202ac0c1808f008602a4032800d003a003c26f859b0022020c017856f0222168a007c3a5084207fc02784690aee175c27b8483015a00442f88083005d001e001801f001e0604003400d801a01741314007800210840588007004a05142cf4025800e02c401183f703ee024406180250002017405880390356036c2e7857306a60d840f14039874a108401d4023800210840a28522800f003c00084210122062c055808f000e138426f851d0152019435d801d0b4e004404182cd0bc604342d74007844e014405880010842008c095800700d60df2011c03d044e0094032800d0156007404880a9001e023c1fb81c1007200fc21a83d3034a10bc00886d501060b34011403f837a019400680ab003a000421083f7085a177c285857f008e037c05b862e8073003c0e08227004a00041d2842107ee043c01c842f0cc900f60008521001e1314260818b0162052c1d284210122145c3598051007a06f405c80b50a5a10d4293828d09420e041c4803f04e614a201fc0df074a12ec25e848308b211242428071024a0c64219835105a500f61d28421021e14a2007c001074a108404882d10426060c01e84e109be16642cf851d00fa050405485a909760984149857502e6120c0bc856f05121b9c00785a2807b084c000842100e601041d2803b821e12d40a085e88053148c00cc4b5028100562c3858501c61622003c42108e61ae4036841b0c0a019429640038052000c00f803b031a001c00a81810a410056000818d002a14a400384350a4e0a340dd80c90a4607440264015800e063400c800d03ea024429681810a4201e416f8522800f06340dd81070002001c294842b00a600040c685290856147c0fa8521074e01f429380150a4607240a183a2800f00040c6851f000a06ec08381cd0a5a07c421383870a4200fc1d380ab007a065403e83ad028e149c20a800704ca022c2928633067a09d4318403b8376000428785110a5e0a6c073805b0bc2073c153803b0012183414685810232186201dc29b030500560f480ab07b203340318015001a0614168826105260b1407c80bf0092027c15a839107d2037401d4049802a00340c28293058a02fc36140298006007c00080c900521064213821d00920a6c02c83b1059614b202cc07700930004213842b0832053c0c6801903ea0034024852d07a20b2c0e384ff08260ebc1d6805909660d0406b82f305fa0c0a024c0010c2e176c2e185e909fe03e40b180488053007c00180c900d200a40c08053831a000400281f100a6012428f85170a520c741db405383ea02441d884ad00320034072829301e100a600f8019001a07d40c680010052148c29081ab03a201e4296843500a614a203cc001074e130c04880fb0a4e047c1bb82a7094d00a600c800d03ea063404880010986148c290851f007e058c29382c5005101de14d852e80d3000c2cb81310a5d000e034800280eb13ac2e780090126179a034c1070269014e024828d009b046428b4043820e04ca01fc51f00f21482001c01f0006014c048804303e60ec408e80c3012e06040bf8041026e052403b82910092017401f851e8087000c02980010b6a17bc065852f0b0206ac300861903fe0c74141846b092a010c0c085c880870dfc04880a90a22143c1688001076e0e1c306861f04c20a4c2ba8173058a05e436182890102003c00885f704320384303400f859a020410b400380a6000c021809b030604d40008091015202940d5806900920a3415d800f0b3615c42ed81d308560c7414181ff06fe0e14233846908d6177c21e847b090611c424a83d1038e0ef408d827b0baa0ccc2e982cd00f602ec1368237046a0dca007c28d074e074407d8075038e00c420c842b001e05f42bd80390cba0c841da85f3009a198a018c3a7051a07fc233846908f6120c1de831700fe13542bd803107d901fe1468119015a13fc2f98031852a0b34018807b010601fc1368217096d01d630b81190afd01a60488293010e01d405080a709ca002415380690179029e04380910526028405481ab0002074403480bd054e029c00484b109ae)))) (q (q (ReplayFast.packedGroup 4 0x152400083b1059e007c04a85510ac610ac18e83b70aba098414982c5048600d4006855503a60a0c0ff837f08d211ac09486c3092a036404e80110ab2003c09a401184c20c7400885570502088c110855b049e03ba008c253043d003e2678017045a155c070855a801b025414983b1059e098401a8243058a0c740f382fb02fe0c3c01b857501d60d7c1ee812d0ce619fc08b865c8013000c00f8005030610d42ae8001051a154c2a480090aaa0744003400980061524000801f000a060c21a855d051a052c2b48515001204542a983d109a6133c0f58063004e070c2b1842b063a160c24e84a3088a1254006800f0dc615b40d182c701ee15640228066801f134c2678335067e0dcc2ac8253049e155c02f855a801b070c0b38101072d00260008003003e060c21a855d051a154c2a781d70a92001e08c8562800b001400480010006154c1d38567084e14542b48007000a007c006855503a203ec0ff855d08ce0a4c04386b708de0dfc3628559036a158a006c195050e09fc00f808f07b207ac00080030aa60e9c2b3842709a6133c007855d090201ec050802d0019003e04783d903d6021c2ba80a1001b1b5401580af01fe04140b280ec800f001400380098302007a003c0050006159c00185530a9e000c28a8549003e000c00083a7084e) (ReplayFast.packedGroup 3 0x160a004c0030a9e154c2a480df000a0fdc0fc80c50002108400f8567085a034c149810a800b00140db81bd0006007c28a85670aa210d40c081bb0a961574098854900020a340d581b70376158c21585530b06128c221849d08f6126c22a831d074e0aec266854f03ae037c05a817101ea03cc137826d06ea004c17880c70d5201c2002c01f0012001400180010ad2145400685630a9210ac18e800f0aba0edc008c1810aa1003e2a483d10ac61a2c1ac855b0692134c267826105260b1407882430102021402a809d001e155c10682170d4600cc1c8806f044204a2007c42b04a2087c24981fa801b007c0c080030a9e)) (q (ReplayFast.packedGroup 2 0xc2a48009000a02cc2a98183000e06ec2a581310a29001e0008003003e003c21a855d051a001a007c00100060014210828b0acd003600185148013000c00f80090022000c002854f00020e9421081b7021e158a004c003000a007c0048183086a000421080c50a9e154c2a4855d051a158c1d286830da2) (q (ReplayFast.packedGroup 1 0x1574007800d058a0a4c1308551012a15242b1842f063a04c42a5800b01a21954311808c801f0004210856705820f0c1c38103095e120c1198562800f) (ReplayFast.packedGroup 0 0xf80070302001c00080030a92002400283a508420fdc00f855100fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11676 : (runProg 5 (evenMask 217) (s11676,get4 s11676 0) p11676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h78 h84 h88 h92 h96 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u14 Z780 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z789 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z791 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z793 14) 16) 32)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11676 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u113 (R u65 Z1714 65) 113),Z3239,Z5842⟩,⟨Z489,(R u107 Z2230 107),Z3713,Z7775⟩,⟨Z1083,(R u113 Z2558 113),(R (R (R Z4696 u48 48) u112 112) u120 120),Z1083⟩,⟨(R u92 Z1442 92),Z2949,(R (R (R Z5411 u48 48) u84 84) u112 112),(R u92 Z1442 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1864,(R u32 Z3271 32),(R (R Z5869 u120 120) u124 124)⟩,⟨(R Z613 u80 80),(R u109 Z2313 109),Z3861,(R Z613 u80 80)⟩,⟨(R Z1170 u24 24),Z2648,(R (R (R Z4844 u8 8) u48 48) u112 112),(R Z1170 u24 24)⟩,⟨Z1515,(R Z2998 u124 124),(R Z5539 u124 124),Z1515⟩⟩,⟨⟨(R u14 Z256 14),Z2020,Z3488,Z7200⟩,⟨(R Z774 u80 80),(R u45 (R u14 Z2339 14) 45),(R (R (R Z4029 u8 8) u48 48) u112 112),(R Z774 u80 80)⟩,⟨Z1287,Z2769,(R (R (R Z5042 u12 12) u48 48) u112 112),Z1287⟩,⟨Z1550,Z3105,(R Z5639 u120 120),Z1550⟩⟩,⟨⟨Z340,(R u109 (R u107 Z2129 107) 109),Z3593,Z7536⟩,⟨Z953,(R u113 Z2513 113),(R (R Z4404 u48 48) u112 112),Z953⟩,⟨(R Z1328 u28 28),(R Z2837 u120 120),(R Z5301 u15 15),(R Z1328 u28 28)⟩,⟨Z1587,Z3180,(R (R Z5701 u48 48) u112 112),Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1742,Z3250,(R (R (R Z5853 u48 48) u112 112) u120 120)⟩,⟨Z512,(R u107 Z2241 107),Z3767,Z7784⟩,⟨(R Z1119 u24 24),(R u113 Z2603 113),(R (R (R Z4700 u48 48) u112 112) u124 124),(R Z1119 u24 24)⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),Z2960,(R (R Z5459 u48 48) u112 112),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1887,(R u32 Z3279 32),Z6797⟩,⟨(R u109 Z659 109),(R u109 Z2322 109),Z3873,(R u109 Z659 109)⟩,⟨(R u88 Z1180 88),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R (R Z4894 u8 8) u48 48) u112 112) u120 120),(R u88 Z1180 88)⟩,⟨(R u32 Z1520 32),(R u43 Z3018 43),(R (R Z5572 u48 48) u112 112),(R u32 Z1520 32)⟩⟩,⟨⟨Z277,Z2047,Z3540,Z7286⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2393 43) 45),(R (R (R Z4102 u12 12) u48 48) u112 112),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1305,Z2787,(R (R (R (R Z5203 u15 15) u48 48) u84 84) u112 112),Z1305⟩,⟨(R (R Z1566 u78 78) u96 96),(R u45 Z3115 45),(R (R Z5646 u48 48) u112 112),(R (R Z1566 u78 78) u96 96)⟩⟩,⟨⟨(R u88 Z385 88),Z2155,Z3616,Z7545⟩,⟨(R Z985 u84 84),(R u113 Z2518 113),(R (R Z4533 u48 48) u112 112),(R Z985 u84 84)⟩,⟨(R u92 Z1345 92),Z2846,(R (R (R Z5306 u15 15) u48 48) u112 112),(R u92 Z1345 92)⟩,⟨Z1612,Z3197,(R (R (R Z5743 u48 48) u112 112) u120 120),Z1612⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1778,Z3260,(R Z5858 u120 120)⟩,⟨(R u107 Z545 107),(R u107 Z2270 107),Z3826,Z7791⟩,⟨(R u88 Z1136 88),(R u113 Z2614 113),(R (R Z4708 u48 48) u112 112),(R u88 Z1136 88)⟩,⟨Z1484,Z2978,(R (R (R Z5499 u48 48) u112 112) u120 120),Z1484⟩⟩,⟨⟨Z185,(R u109 Z1925 109),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7005⟩,⟨(R Z665 u78 78),(R u109 Z2326 109),Z3878,(R Z665 u78 78)⟩,⟨(R u88 Z1230 88),(R u113 Z2720 113),(R (R (R (R Z4932 u12 12) u15 15) u48 48) u112 112),(R u88 Z1230 88)⟩,⟨Z1526,(R u107 Z3044 107),(R (R (R Z5578 u48 48) u112 112) u124 124),Z1526⟩⟩,⟨⟨Z300,Z2055,Z3564,Z7459⟩,⟨Z894,(R u109 (R u107 Z2421 107) 109),(R (R (R Z4235 u15 15) u48 48) u112 112),Z894⟩,⟨Z1314,Z2802,(R (R (R Z5242 u15 15) u48 48) u112 112),Z1314⟩,⟨(R u32 Z1573 32),(R u109 Z3134 109),(R Z5660 u124 124),(R u32 Z1573 32)⟩⟩,⟨⟨(R u1 Z420 1),Z2202,Z3654,Z7597⟩,⟨Z1005,(R u49 Z2531 49),(R Z4608 u120 120),Z1005⟩,⟨(R Z1381 u28 28),(R Z2865 u24 24),(R (R (R Z5358 u48 48) u84 84) u112 112),(R Z1381 u28 28)⟩,⟨Z1616,Z3208,(R (R Z5797 u48 48) u112 112),Z1616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u107 Z1828 107),Z3264,(R (R (R Z5865 u48 48) u112 112) u120 120)⟩,⟨(R u107 Z556 107),(R u45 Z2301 45),Z3831,Z7836⟩,⟨Z1160,Z2637,(R (R (R Z4808 u8 8) u48 48) u112 112),Z1160⟩,⟨Z1490,Z2991,(R (R Z5516 u48 48) u112 112),Z1490⟩⟩,⟨⟨(R u65 Z237 65),Z1991,Z3403,Z7086⟩,⟨(R u16 (R u14 Z687 14) 16),(R u45 Z2335 45),Z3882,(R u16 (R u14 Z687 14) 16)⟩,⟨Z1255,Z2749,(R (R (R Z4997 u12 12) u48 48) u112 112),Z1255⟩,⟨(R u32 Z1532 32),(R Z3074 u28 28),(R (R Z5593 u48 48) u112 112),(R u32 Z1532 32)⟩⟩,⟨⟨Z332,Z2088,Z3575,Z7493⟩,⟨(R Z932 u84 84),(R u113 Z2508 113),(R (R Z4300 u84 84) u120 120),(R Z932 u84 84)⟩,⟨Z1324,Z2833,(R (R (R Z5287 u15 15) u48 48) u112 112),Z1324⟩,⟨(R u32 Z1579 32),(R u109 Z3147 109),(R (R Z5693 u48 48) u112 112),(R u32 Z1579 32)⟩⟩,⟨⟨Z455,(R u43 Z2214 43),Z3684,Z7697⟩,⟨Z1044,(R u113 Z2553 113),(R (R Z4656 u48 48) u112 112),Z1044⟩,⟨(R u92 Z1393 92),(R u113 Z2934 113),(R (R (R Z5403 u48 48) u84 84) u112 112),(R u92 Z1393 92)⟩,⟨(R Z1623 u96 96),Z3232,(R (R Z5823 u48 48) u112 112),(R Z1623 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 (R u65 Z1720 65) 113),Z3241,(R (R (R Z5844 u48 48) u112 112) u124 124)⟩,⟨Z499,(R u107 Z2238 107),Z3735,Z7776⟩,⟨Z1091,Z2574,(R (R (R Z4697 u48 48) u112 112) u124 124),Z1091⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),Z2956,(R (R Z5426 u48 48) u112 112),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩⟩,⟨⟨Z87,Z1866,(R u32 Z3273 32),Z6348⟩,⟨Z618,(R u109 Z2315 109),Z3862,Z618⟩,⟨(R Z1172 u24 24),Z2651,(R (R (R Z4854 u8 8) u48 48) u112 112),(R Z1172 u24 24)⟩,⟨Z1516,Z2999,(R (R Z5554 u48 48) u112 112),Z1516⟩⟩,⟨⟨(R u14 Z265 14),Z2022,Z3512,Z7239⟩,⟨(R Z775 u80 80),(R u109 Z2360 109),(R (R (R Z4030 u8 8) u48 48) u112 112),(R Z775 u80 80)⟩,⟨Z1301,Z2777,(R (R (R (R Z5047 u12 12) u48 48) u112 112) u120 120),Z1301⟩,⟨Z1552,(R u45 Z3108 45),(R (R (R Z5643 u48 48) u112 112) u120 120),Z1552⟩⟩,⟨⟨Z343,(R u109 (R u107 Z2139 107) 109),Z3596,Z7537⟩,⟨Z954,(R u113 Z2515 113),(R (R Z4452 u48 48) u112 112),Z954⟩,⟨(R Z1330 u28 28),(R Z2838 u120 120),(R (R (R (R Z5303 u15 15) u48 48) u112 112) u120 120),(R Z1330 u28 28)⟩,⟨Z1590,Z3181,(R (R Z5720 u48 48) u112 112),Z1590⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1768,Z3252,(R (R (R Z5854 u48 48) u112 112) u124 124)⟩,⟨(R u43 Z528 43),Z2242,Z3771,Z7787⟩,⟨(R u88 Z1122 88),(R u113 Z2604 113),(R (R Z4702 u48 48) u112 112),(R u88 Z1122 88)⟩,⟨Z1466,Z2962,(R (R Z5476 u48 48) u112 112),Z1466⟩⟩,⟨⟨Z172,(R u45 Z1892 45),(R u32 Z3282 32),Z6869⟩,⟨(R u109 Z660 109),(R u109 Z2323 109),Z3874,(R u109 Z660 109)⟩,⟨(R u88 Z1184 88),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R (R Z4895 u8 8) u48 48) u112 112) u124 124),(R u88 Z1184 88)⟩,⟨(R u32 (R u14 Z1522 14) 32),(R u43 Z3019 43),(R Z5573 u120 120),(R u32 (R u14 Z1522 14) 32)⟩⟩,⟨⟨Z285,Z2048,Z3553,Z7402⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u43 Z2394 43) 45),(R (R (R Z4104 u12 12) u48 48) u112 112),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1307,Z2795,(R (R (R Z5217 u15 15) u48 48) u112 112),Z1307⟩,⟨(R (R Z1568 u78 78) u96 96),(R u45 Z3121 45),(R (R Z5647 u120 120) u124 124),(R (R Z1568 u78 78) u96 96)⟩⟩,⟨⟨(R u88 Z389 88),Z2176,Z3617,Z7552⟩,⟨(R Z986 u84 84),(R u113 Z2520 113),(R (R Z4534 u48 48) u112 112),(R Z986 u84 84)⟩,⟨(R u92 Z1347 92),Z2851,(R (R Z5310 u15 15) u124 124),(R u92 Z1347 92)⟩,⟨Z1613,Z3205,(R (R (R Z5744 u48 48) u112 112) u124 124),Z1613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u43 Z1789 43),Z3261,(R Z5859 u120 120)⟩,⟨(R u107 Z547 107),(R u107 Z2272 107),Z3828,Z7795⟩,⟨Z1146,(R u113 Z2616 113),(R (R (R (R Z4746 u8 8) u12 12) u48 48) u112 112),Z1146⟩,⟨Z1487,Z2979,(R (R (R Z5500 u48 48) u112 112) u124 124),Z1487⟩⟩,⟨⟨(R u65 Z225 65),Z1939,Z3324,Z7007⟩,⟨(R u16 (R u14 Z682 14) 16),(R u109 Z2327 109),Z3879,(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R u113 Z2726 113),(R (R (R (R Z4947 u12 12) u48 48) u84 84) u112 112),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z1528,(R Z3047 u124 124),(R (R Z5579 u48 48) u112 112),Z1528⟩⟩,⟨⟨Z328,Z2061,Z3569,Z7474⟩,⟨Z908,(R u49 Z2505 49),(R (R (R Z4236 u15 15) u48 48) u112 112),Z908⟩,⟨Z1315,Z2807,(R (R (R Z5253 u15 15) u48 48) u112 112),Z1315⟩,⟨(R u32 Z1574 32),(R u109 Z3141 109),(R (R Z5675 u48 48) u112 112),(R u32 Z1574 32)⟩⟩,⟨⟨Z429,Z2203,Z3680,Z7600⟩,⟨(R (R Z1011 u24 24) u28 28),(R u113 Z2549 113),(R (R Z4632 u48 48) u112 112),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1382 u28 28),(R Z2866 u24 24),(R (R (R Z5368 u48 48) u84 84) u112 112),(R Z1382 u28 28)⟩,⟨Z1617,Z3209,(R (R (R Z5807 u48 48) u112 112) u120 120),Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1833,Z3265,(R (R (R Z5866 u48 48) u112 112) u124 124)⟩,⟨(R u107 Z557 107),(R u45 Z2309 45),Z3858,Z7847⟩,⟨Z1161,Z2645,(R Z4815 u8 8),Z1161⟩,⟨Z1498,(R Z2993 u124 124),(R (R Z5527 u48 48) u112 112),Z1498⟩⟩,⟨⟨(R u65 Z239 65),Z1993,Z3451,Z7119⟩,⟨(R u14 Z696 14),(R u45 (R u14 Z2336 14) 45),Z3883,(R u14 Z696 14)⟩,⟨Z1279,Z2750,(R (R (R Z5007 u12 12) u48 48) u112 112),Z1279⟩,⟨(R u32 (R u14 Z1533 14) 32),(R Z3075 u28 28),(R (R Z5603 u48 48) u112 112),(R u32 (R u14 Z1533 14) 32)⟩⟩,⟨⟨Z334,(R (R Z2096 u112 112) u120 120),Z3577,Z7531⟩,⟨(R Z933 u84 84),(R u113 Z2509 113),(R (R Z4350 u48 48) u112 112),(R Z933 u84 84)⟩,⟨Z1325,(R Z2834 u120 120),(R (R (R Z5293 u15 15) u48 48) u112 112),Z1325⟩,⟨(R u32 Z1581 32),(R u109 Z3150 109),(R (R (R Z5698 u48 48) u112 112) u120 120),(R u32 Z1581 32)⟩⟩,⟨⟨Z459,(R u43 Z2222 43),Z3686,Z7702⟩,⟨Z1056,(R u113 Z2554 113),(R (R Z4676 u48 48) u112 112),Z1056⟩,⟨(R u92 Z1394 92),(R u113 Z2937 113),(R (R (R (R Z5408 u48 48) u84 84) u112 112) u120 120),(R u92 Z1394 92)⟩,⟨Z1624,Z3234,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1624⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 (R u65 Z1723 65) 113),Z3244,(R (R Z5845 u48 48) u112 112)⟩,⟨Z500,(R u107 Z2239 107),Z3756,Z7782⟩,⟨Z1094,(R u49 Z2579 49),(R (R (R Z4698 u48 48) u112 112) u124 124),Z1094⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z2958,(R (R Z5438 u48 48) u112 112),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z1877,Z3275,Z6626⟩,⟨(R u45 (R u14 Z628 14) 45),(R u109 Z2316 109),Z3866,(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1173 u24 24),(R (R Z2675 u120 120) u124 124),(R (R (R Z4878 u8 8) u48 48) u112 112),(R Z1173 u24 24)⟩,⟨Z1517,(R u43 Z3005 43),Z5566,Z1517⟩⟩,⟨⟨(R u14 Z267 14),Z2034,Z3528,Z7246⟩,⟨Z776,(R u109 Z2361 109),(R (R (R Z4031 u8 8) u48 48) u112 112),Z776⟩,⟨Z1302,Z2778,(R (R (R (R Z5048 u12 12) u48 48) u112 112) u124 124),Z1302⟩,⟨Z1554,(R u45 Z3111 45),(R (R (R Z5644 u48 48) u112 112) u124 124),Z1554⟩⟩,⟨⟨Z346,(R u109 (R u107 Z2140 107) 109),Z3614,Z7538⟩,⟨(R Z983 u84 84),(R u113 Z2516 113),(R (R Z4494 u48 48) u112 112),(R Z983 u84 84)⟩,⟨(R u92 Z1334 92),Z2841,(R (R (R (R Z5304 u15 15) u48 48) u112 112) u124 124),(R u92 Z1334 92)⟩,⟨Z1610,Z3182,(R (R Z5733 u48 48) u112 112),Z1610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1771,Z3255,(R (R Z5856 u48 48) u112 112)⟩,⟨(R u43 Z532 43),(R u43 Z2245 43),Z3773,Z7788⟩,⟨(R u88 Z1125 88),(R u113 Z2605 113),(R (R Z4704 u48 48) u112 112),(R u88 Z1125 88)⟩,⟨Z1471,Z2965,(R (R Z5489 u48 48) u112 112),Z1471⟩⟩,⟨⟨Z178,(R u109 Z1918 109),(R (R (R Z3313 u96 96) u112 112) u124 124),Z6912⟩,⟨(R u109 Z663 109),(R u109 Z2324 109),Z3875,(R u109 Z663 109)⟩,⟨Z1190,(R u113 Z2718 113),(R (R (R Z4896 u8 8) u48 48) u112 112),Z1190⟩,⟨(R u32 Z1523 32),(R u107 Z3037 107),Z5576,(R u32 Z1523 32)⟩⟩,⟨⟨Z289,Z2050,Z3559,Z7435⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u107 Z2419 107) 109),(R (R (R Z4233 u15 15) u48 48) u112 112),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1312,Z2796,(R Z5229 u15 15),Z1312⟩,⟨(R (R Z1571 u78 78) u96 96),(R u45 Z3124 45),(R Z5648 u120 120),(R (R Z1571 u78 78) u96 96)⟩⟩,⟨⟨(R u88 Z395 88),Z2177,Z3619,Z7560⟩,⟨Z988,(R u113 Z2521 113),(R (R Z4536 u48 48) u112 112),Z988⟩,⟨(R u92 Z1348 92),Z2852,(R (R (R Z5322 u48 48) u84 84) u112 112),(R u92 Z1348 92)⟩,⟨Z1614,Z3206,(R (R Z5745 u48 48) u112 112),Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z1815 107),Z3262,(R (R (R (R Z5863 u48 48) u112 112) u120 120) u124 124)⟩,⟨(R u107 Z548 107),(R u107 Z2277 107),Z3829,Z7796⟩,⟨Z1148,(R u113 Z2617 113),(R (R (R (R Z4779 u8 8) u15 15) u48 48) u112 112),Z1148⟩,⟨Z1488,Z2989,(R (R Z5501 u48 48) u112 112),Z1488⟩⟩,⟨⟨(R u65 Z227 65),Z1956,Z3325,Z7030⟩,⟨(R u16 (R u14 Z683 14) 16),(R u109 Z2328 109),Z3880,(R u16 (R u14 Z683 14) 16)⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),Z2734,(R (R (R Z4961 u12 12) u48 48) u112 112),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨(R u14 Z1529 14),Z3063,(R (R Z5580 u48 48) u112 112),(R u14 Z1529 14)⟩⟩,⟨⟨Z329,Z2079,Z3572,Z7482⟩,⟨Z926,(R u113 Z2506 113),(R (R (R Z4294 u48 48) u84 84) u112 112),Z926⟩,⟨Z1316,Z2828,(R (R (R Z5263 u15 15) u48 48) u112 112),Z1316⟩,⟨(R u32 Z1576 32),(R u109 Z3143 109),(R (R Z5682 u48 48) u112 112),(R u32 Z1576 32)⟩⟩,⟨⟨(R u65 Z440 65),Z2204,Z3682,Z7603⟩,⟨(R (R Z1014 u24 24) u28 28),(R u113 Z2550 113),(R Z4636 u120 120),(R (R Z1014 u24 24) u28 28)⟩,⟨(R Z1383 u28 28),(R u49 Z2902 49),(R (R (R Z5385 u48 48) u84 84) u112 112),(R Z1383 u28 28)⟩,⟨Z1618,Z3210,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1837,(R u32 Z3268 32),(R (R (R Z5867 u48 48) u112 112) u124 124)⟩,⟨(R u92 Z605 92),(R u45 Z2311 45),Z3859,Z7848⟩,⟨Z1164,Z2646,(R (R (R Z4821 u8 8) u48 48) u112 112),Z1164⟩,⟨Z1513,(R Z2994 u124 124),(R Z5529 u124 124),Z1513⟩⟩,⟨⟨Z244,Z1994,Z3452,Z7191⟩,⟨(R Z772 u80 80),(R u45 Z2337 45),Z3884,(R Z772 u80 80)⟩,⟨Z1281,Z2754,(R (R (R Z5031 u12 12) u48 48) u112 112),Z1281⟩,⟨(R u32 (R u14 Z1535 14) 32),(R Z3077 u28 28),(R Z5605 u124 124),(R u32 (R u14 Z1535 14) 32)⟩⟩,⟨⟨Z335,(R u45 (R u43 Z2103 43) 45),Z3589,Z7534⟩,⟨Z934,(R u113 Z2511 113),(R (R Z4352 u48 48) u112 112),Z934⟩,⟨Z1326,(R Z2835 u120 120),(R (R (R Z5298 u15 15) u48 48) u112 112),Z1326⟩,⟨Z1583,(R u109 Z3151 109),(R (R (R Z5699 u48 48) u112 112) u124 124),Z1583⟩⟩,⟨⟨(R u14 Z478 14),(R u43 Z2224 43),Z3688,Z7703⟩,⟨Z1070,(R u113 Z2556 113),(R Z4680 u120 120),Z1070⟩,⟨(R u92 Z1395 92),Z2942,(R (R (R (R Z5409 u48 48) u84 84) u112 112) u124 124),(R u92 Z1395 92)⟩,⟨(R u32 (R u16 Z1635 16) 32),Z3235,(R (R Z5838 u48 48) u112 112),(R u32 (R u16 Z1635 16) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1731,Z3246,(R (R Z5846 u48 48) u112 112)⟩,⟨Z501,(R u107 Z2240 107),Z3763,Z7783⟩,⟨Z1095,(R u113 Z2602 113),(R (R (R Z4699 u48 48) u112 112) u124 124),Z1095⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),Z2959,(R (R Z5449 u48 48) u112 112),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1885,(R u32 Z3277 32),Z6628⟩,⟨(R u109 Z657 109),(R u109 Z2317 109),Z3868,(R u109 Z657 109)⟩,⟨(R u88 Z1175 88),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z4889 u8 8) u48 48) u112 112),(R u88 Z1175 88)⟩,⟨Z1518,(R u43 Z3009 43),(R (R Z5567 u48 48) u112 112),Z1518⟩⟩,⟨⟨Z276,Z2041,Z3536,Z7263⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2363 109),(R (R (R Z4032 u8 8) u48 48) u112 112),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1304,Z2780,(R (R (R Z5050 u12 12) u48 48) u112 112),Z1304⟩,⟨Z1563,(R u45 Z3113 45),(R (R Z5645 u48 48) u112 112),Z1563⟩⟩,⟨⟨(R u88 Z382 88),(R u109 (R u107 Z2141 107) 109),Z3615,Z7543⟩,⟨(R Z984 u84 84),(R u113 Z2517 113),(R (R Z4496 u48 48) u112 112),(R Z984 u84 84)⟩,⟨(R u92 Z1337 92),Z2843,(R (R (R Z5305 u15 15) u48 48) u112 112),(R u92 Z1337 92)⟩,⟨Z1611,Z3184,(R (R Z5738 u48 48) u112 112),Z1611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1772,Z3258,(R (R Z5857 u120 120) u124 124)⟩,⟨(R u107 Z542 107),(R u43 Z2250 43),Z3794,Z7790⟩,⟨(R u88 Z1134 88),(R u113 Z2613 113),(R (R Z4706 u48 48) u112 112),(R u88 Z1134 88)⟩,⟨Z1477,Z2966,(R (R Z5494 u48 48) u112 112),Z1477⟩⟩,⟨⟨Z182,(R u109 Z1924 109),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z6958⟩,⟨(R u109 Z664 109),(R u109 Z2325 109),Z3876,(R u109 Z664 109)⟩,⟨Z1193,(R u113 Z2719 113),(R (R (R Z4897 u8 8) u48 48) u112 112),Z1193⟩,⟨(R u14 Z1525 14),(R u107 Z3042 107),(R (R (R Z5577 u48 48) u112 112) u120 120),(R u14 Z1525 14)⟩⟩,⟨⟨(R Z294 u78 78),Z2052,Z3563,Z7442⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2420 107) 109),(R (R (R Z4234 u15 15) u48 48) u112 112),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1313,Z2797,(R (R (R Z5230 u15 15) u48 48) u112 112),Z1313⟩,⟨Z1572,(R u45 Z3125 45),(R (R Z5658 u48 48) u112 112),Z1572⟩⟩,⟨⟨(R Z401 u80 80),Z2178,Z3620,Z7579⟩,⟨Z992,(R u49 Z2523 49),(R (R Z4604 u48 48) u112 112),Z992⟩,⟨(R u92 Z1349 92),(R Z2864 u24 24),(R (R (R Z5335 u48 48) u84 84) u112 112),(R u92 Z1349 92)⟩,⟨Z1615,Z3207,(R (R Z5746 u48 48) u112 112),Z1615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u107 Z1819 107),Z3263,(R (R (R Z5864 u48 48) u112 112) u120 120)⟩,⟨(R u107 Z551 107),(R u45 Z2300 45),Z3830,Z7818⟩,⟨Z1159,Z2628,(R (R (R (R Z4794 u8 8) u48 48) u84 84) u112 112),Z1159⟩,⟨Z1489,Z2990,(R (R Z5502 u48 48) u112 112),Z1489⟩⟩,⟨⟨(R u65 Z232 65),Z1962,Z3337,Z7035⟩,⟨(R u16 (R u14 Z685 14) 16),(R u45 Z2334 45),Z3881,(R u16 (R u14 Z685 14) 16)⟩,⟨Z1254,Z2748,(R (R (R Z4974 u12 12) u48 48) u112 112),Z1254⟩,⟨(R u32 (R u14 Z1531 14) 32),Z3073,Z5587,(R u32 (R u14 Z1531 14) 32)⟩⟩,⟨⟨Z331,Z2082,Z3574,Z7492⟩,⟨Z927,(R u113 Z2507 113),(R (R (R Z4296 u48 48) u84 84) u112 112),Z927⟩,⟨Z1317,Z2831,(R (R (R Z5280 u15 15) u48 48) u112 112),Z1317⟩,⟨(R u32 Z1577 32),(R u109 Z3145 109),(R (R Z5688 u48 48) u112 112),(R u32 Z1577 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u43 Z2213 43),Z3683,Z7604⟩,⟨Z1042,(R u113 Z2551 113),(R (R Z4654 u48 48) u112 112),Z1042⟩,⟨(R Z1385 u28 28),(R u113 Z2928 113),(R (R (R Z5398 u48 48) u84 84) u112 112),(R Z1385 u28 28)⟩,⟨(R Z1620 u96 96),Z3211,(R (R Z5810 u48 48) u112 112),(R Z1620 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1858,Z3269,(R (R Z5868 u48 48) u112 112)⟩,⟨(R u92 Z607 92),(R u45 Z2312 45),Z3860,(R u92 Z607 92)⟩,⟨Z1167,Z2647,(R (R (R Z4833 u8 8) u48 48) u112 112),Z1167⟩,⟨Z1514,(R Z2995 u124 124),(R (R Z5537 u48 48) u112 112),Z1514⟩⟩,⟨⟨Z247,Z2017,Z3456,Z7193⟩,⟨(R Z773 u80 80),(R u45 (R u14 Z2338 14) 45),Z3886,(R Z773 u80 80)⟩,⟨Z1286,Z2768,(R (R (R Z5037 u12 12) u48 48) u112 112),Z1286⟩,⟨(R u14 Z1536 14),(R Z3078 u28 28),(R (R Z5633 u48 48) u112 112),(R u14 Z1536 14)⟩⟩,⟨⟨Z336,(R u45 (R u43 Z2115 43) 45),Z3591,Z7535⟩,⟨Z941,(R u113 Z2512 113),(R (R Z4402 u48 48) u112 112),Z941⟩,⟨Z1327,(R Z2836 u120 120),(R (R Z5300 u15 15) u124 124),Z1327⟩,⟨Z1585,Z3158,(R (R Z5700 u48 48) u112 112),Z1585⟩⟩,⟨⟨Z488,(R u107 Z2229 107),Z3708,Z7771⟩,⟨Z1082,(R u113 Z2557 113),(R (R (R Z4694 u48 48) u112 112) u120 120),Z1082⟩,⟨Z1412,Z2946,(R (R (R Z5410 u48 48) u84 84) u112 112),Z1412⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),Z3236,(R Z5839 u120 120),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11676 ok11676)
