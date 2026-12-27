import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s21902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 11879669927) (lf 8855392002071987912728) (lf 11879669927) (lf 11879669927)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (lf 140203907735759)) (node (node (lf 13624500363) (lf 1597564) (lf 13624500363) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 12214829110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 936845484885409804) (lf 1777875) (lf 1777875)) (lf 16443654372)) (node (node (lf 1269787) (lf 900806796556959774) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 1080963974449463350) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 8707655926492527198244) (lf 1040479) (lf 1040479)) (lf 3195139)) (node (node (lf 22542605918217) (lf 1008918476381487180) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 1080987064193646688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 8707908134668730171440) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 1597584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040386703) (lf 105563719991326) (lf 16040386703) (lf 16040386703)) (node (lf 114912858316945) (lf 8560081958509419560968) (lf 114912858316945) (lf 114912858316945)) (lf 62129722499121)) (node (node (lf 10671480967) (lf 1080971125838446656) (lf 10671480967) (lf 10671480967)) (node (lf 106115288604825) (lf 131954281152576) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 936853181466918924) (lf 6510288969) (lf 6510288969)) (lf 17114783927)) (node (node (lf 120958896783508) (lf 1080956279210246184) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738222010417) (lf 1008908579166224442) (lf 35738222010417) (lf 35738222010417)) (node (lf 9445746397716005191888) (lf 8707800041680603316260) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244303)) (node (node (lf 57728185999369) (lf 9664692344) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 950352989393338382) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 1153035866164822072) (lf 132506789388457) (lf 132506789388457)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (node (lf 16174686377) (lf 8265006123018195828766) (lf 16174686377) (lf 16174686377)) (node (lf 8265082710607389065360) (lf 9002947931467330224136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419347153)) (node (node (lf 1220629) (lf 112163273277516) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 123159530176596) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 8707601871202370748430) (lf 680011) (lf 680011)) (lf 16846315707)) (node (node (lf 1843393) (lf 837769595913191478) (lf 1843393) (lf 1843393)) (node (lf 9445602264933595545776) (lf 927847084408291392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 1153049059096592422) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 101716705222793) (lf 102264782405656) (lf 101716705222793) (lf 101716705222793)) (node (lf 8634004080183119200394) (lf 1071972721200316458) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 8707908141265799938108) (lf 16846250155) (lf 16846250155)) (lf 3539297))) (node (node (node (lf 9740205152082650513412) (lf 13087801408) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089971177395601554) (lf 11275305000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 1062939679260966924) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 12282159251) (lf 756688309945958424) (lf 12282159251) (lf 12282159251)) (node (lf 12886450362) (lf 7527109351664846848054) (lf 12886450362) (lf 12886450362)) (node (lf 2056347) (lf 1153012775078117412) (lf 2056347) (lf 2056347)) (lf 9445881521099734106334)) (node (node (lf 1026913085091496068) (lf 900825488254632000) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 927851482723237960) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 7674728333653995716650) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 4093992997) (lf 8264979098121896673304) (lf 4093992997) (lf 4093992997)) (node (lf 1062963875027697860) (lf 792708304429219848) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131957302051020) (lf 1153052359644790852) (lf 131957302051020) (lf 131957302051020)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 12819243175) (lf 8855446045267516456984) (lf 12819243175) (lf 12819243175)) (node (lf 53331750412361) (lf 7674593206973476683784) (lf 53331750412361) (lf 53331750412361)) (lf 17114718439)) (node (node (lf 43432789794827) (lf 100066497888310) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737953558569) (lf 112162668904506) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 846777889042399244) (lf 1728711) (lf 1728711)) (lf 16443539668)) (node (node (lf 1302683) (lf 1080950781652107294) (lf 1302683) (lf 1302683)) (node (lf 12819325087) (lf 864793391090106426) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 8560118002699601379364) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 57727649128487) (lf 1008919575893114958) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 1144046255204139120) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 8707709977384637136946) (lf 66527500755017) (lf 66527500755017)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 112163273441356) (lf 2483101701) (lf 2483101701)) (node (lf 1071953479747289230) (lf 116558836432926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353743) (lf 8560117987306438590472) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488242360368)) (node (node (lf 97316511015049) (lf 1144021520621748288) (lf 97316511015049) (lf 97316511015049)) (node (lf 864792845495894168) (lf 123158724870216) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 1062963868517138444) (lf 5973286937) (lf 5973286937)) (lf 13872496543863466164280)) (node (node (lf 10551960982613777399822) (lf 12214992950) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 9372026955618059157562) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 1153049058962374692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925)) (node (node (lf 128104447402149) (lf 6715326495137909162008) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 950352991003951142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 1153055657374416952) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607913) (lf 918821193724297246) (lf 132504104607913) (lf 132504104607913)) (node (lf 696403) (lf 1153049057083326472) (lf 696403) (lf 696403)) (lf 141303419314353)) (node (node (lf 10268876947) (lf 116561319755860) (lf 10268876947) (lf 10268876947)) (node (lf 7010609527555859234970) (lf 131956428636256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007643) (lf 8707691943194918322190) (lf 1007643) (lf 1007643)) (lf 14020088513050675347516)) (node (node (lf 319523) (lf 1008906381753581622) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1008911877701107776) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8560081977201117233194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1004406082808283184) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 8781713131959281877052) (lf 68726792478797) (lf 68726792478797)) (lf 3309923))) (node (node (node (lf 110510650499207) (lf 14228676692) (lf 110510650499207) (lf 110510650499207)) (node (lf 34638441930803) (lf 864783495485456424) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 792726996127137804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007157)) (node (node (lf 1253401) (lf 918817896531591192) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 7600923349557583544374) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 7674611236765148987428) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 10847144912192706764834) (lf 105562780926016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7822338331541218279556) (lf 8855365009061525962828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 8560118009296671146032) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 7315365931) (lf 7379562404179991855128) (lf 7315365931) (lf 7315365931)) (node (lf 1695823) (lf 1062924286097981448) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1153049061915164752) (lf 69826572574827) (lf 69826572574827)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 107212585435160) (lf 1204357) (lf 1204357)) (node (lf 16040583345) (lf 1080947481775046680) (lf 16040583345) (lf 16040583345)) (node (lf 62127843418185) (lf 1153012773199069192) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281)) (node (node (lf 1216014782356905990) (lf 954870335869190202) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 66524279136281) (lf 12483231802) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 140749836845068) (lf 2023623) (lf 2023623)) (lf 8121147495)) (node (node (lf 12550660251) (lf 11275468840) (lf 12550660251) (lf 12550660251)) (node (lf 17114325175) (lf 9371846811632964010042) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 7674692301558441803812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 26940786647049) (lf 1144027564714475598) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 116009482878988) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 9002857885863061717048) (lf 66527500509225) (lf 66527500509225)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 139651064135806) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 10604216350) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 8560136001704948105224) (lf 114912724066449) (lf 114912724066449)) (lf 132507192107217)) (node (node (lf 11879456905) (lf 1008916280780783688) (lf 11879456905) (lf 11879456905)) (node (lf 34638710399019) (lf 116561923440716) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 140753058463756) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 1302673) (lf 13691387980) (lf 1302673) (lf 1302673)) (node (lf 17248559295) (lf 900825486912454720) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 6936804525309719674918) (lf 1876163) (lf 1876163)) (lf 3424537)) (node (node (lf 101716168335497) (lf 92369177608216) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 950360687853895722) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 7674728343549600366652) (lf 7449976939) (lf 7449976939)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 11289668611578869858322) (lf 1080950780041494558) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728707) (lf 765702099425329164) (lf 1728707) (lf 1728707)) (lf 9445818464107210014896)) (node (node (lf 954846693886673028) (lf 123158389522528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224218816401005428890) (lf 16107110512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056413) (lf 8707908115977032499214) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 1368227) (lf 900822189719748666) (lf 1368227) (lf 1368227)) (node (lf 55530505183301) (lf 105561438748736) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 8707691958588081111082) (lf 7047258181) (lf 7047258181)) (lf 3260711)) (node (node (lf 10994736881380117200906) (lf 10201563160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344237589254090412032012) (lf 140750105501756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194637) (lf 1153055657642852412) (lf 7584194637) (lf 7584194637)) (lf 3309929))) (node (node (node (lf 7379382255801213173892) (lf 16107724912) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93696104730989123407855638) (lf 927833890537193512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 936842186350477324) (lf 680007) (lf 680007)) (lf 68727597867109)) (node (node (lf 10330573028832560988180) (lf 83572548370456) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576148511) (lf 9371810780636921724982) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 1153014974101405732) (lf 15101305045) (lf 15101305045)) (lf 141304291786976)) (node (node (lf 12282306727) (lf 927851484065415240) (lf 12282306727) (lf 12282306727)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8707709976285125509168) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 7315267621) (lf 9371810764144247308312) (lf 7315267621) (lf 7315267621)) (node (lf 100948774286038799349235726) (lf 1152999579059339272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332567834702) (lf 8781713156148537688168) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 107212988088350) (lf 1597575) (lf 1597575)) (node (lf 16040419495) (lf 7084306415907579953182) (lf 16040419495) (lf 16040419495)) (node (lf 12396716473473078771784) (lf 8560054936911655288840) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 62129856913457)) (node (node (lf 10671497359) (lf 900827140743299136) (lf 10671497359) (lf 10671497359)) (node (lf 66524279021593) (lf 112163071557696) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 1044938474622779404) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 1548443) (lf 918826692624613416) (lf 1548443) (lf 1548443)) (node (lf 1581121) (lf 9371864826031473524794) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 1153024869706203172) (lf 17248821469) (lf 17248821469)) (lf 3195149)) (node (node (lf 57727112224777) (lf 123154967003232) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 122607358050316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 8560172056890246201400) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 89620399226904) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 819742001921966110) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 7674728314962298044424) (lf 132506252353737) (lf 132506252353737)) (lf 132507191877809)) (node (node (lf 936845489248256136) (lf 1144024269602144328) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 94905178124558541550600218) (lf 13691224140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761939) (lf 6125057700878335901710) (lf 761939) (lf 761939)) (lf 8523833403)) (node (node (lf 1581209) (lf 16107307120) (lf 1581209) (lf 1581209)) (node (lf 17248559293) (lf 8855355995265201438784) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 8707709970787567370278) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 128104984289445) (lf 7527028270378879615000) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 950367284923760682) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 8560226102284798001212) (lf 16846266603) (lf 16846266603)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 105564391079976) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 855774093314916364) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 2080563219) (lf 13087244408) (lf 2080563219) (lf 2080563219)) (node (lf 68723839311931) (lf 17046683768) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102)) (node (node (lf 10773348921001831055364) (lf 1080966174814896186) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747322053) (lf 8855355999663247949896) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 8707709972986590625834) (lf 7315693605) (lf 7315693605)) (lf 3244331)) (node (node (lf 3288686629) (lf 8264961083723387158552) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323589) (lf 1062965524495695952) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 8560226106682844512324) (lf 132507057823949) (lf 132507057823949)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 1597560) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 974919) (lf 140748897206284) (lf 974919) (lf 974919)) (lf 13724918087124272316500)) (node (node (lf 12416393365) (lf 10604380190) (lf 12416393365) (lf 12416393365)) (node (lf 106115691405495) (lf 927841587118587958) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 7010555471708161441828) (lf 1810645) (lf 1810645)) (lf 1157564758318907584)) (node (node (lf 8486322021408760414342) (lf 109960827437128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 1144027563506499662) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 8560226095687728234544) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 4093943821) (lf 918817895189413912) (lf 4093943821) (lf 4093943821)) (node (lf 8191291231262545068174) (lf 6789140484234552836104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 1153055660864077932) (lf 16175194347) (lf 16175194347)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 12819243179) (lf 954846691940007960) (lf 12819243179) (lf 12819243179)) (node (lf 44535523156041) (lf 8781388844198808289288) (lf 44535523156041) (lf 44535523156041)) (lf 17114734831)) (node (node (lf 909820593553129611) (lf 17046986878) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 1044931877552914444) (lf 1777863) (lf 1777863)) (lf 16443654356)) (node (node (lf 2080595987) (lf 918821195066474526) (lf 2080595987) (lf 2080595987)) (node (lf 12819325111) (lf 7527136375461634375738) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 1153018272636338212) (lf 778271) (lf 778271)) (lf 3219847)) (node (node (lf 57727112241189) (lf 1080976070419546188) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 123153624793184) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8781695110963702595632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522881))) (node (node (node (lf 1089541) (lf 107214598701110) (lf 1089541) (lf 1089541)) (node (lf 16040583311) (lf 109961766567966) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573321) (lf 8707655911099364409352) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 13892837519) (lf 107215269593152) (lf 13892837519) (lf 13892837519)) (node (lf 864792845495894168) (lf 12885884992) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120967257) (lf 1062957271447273484) (lf 8120967257) (lf 8120967257)) (lf 16577781943)) (node (node (lf 1302559) (lf 92368641392680) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 1008908579434659898) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 1153035864822644772) (lf 843877) (lf 843877)) (lf 3293455)) (node (node (lf 97318121824421) (lf 139647641436280) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 950352989795991572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 8707908139066776682552) (lf 132506789159081) (lf 132506789159081)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 900827138461597726) (lf 1006706695) (lf 1006706695)) (node (lf 16174817457) (lf 8855301933377975222302) (lf 16174817457) (lf 16174817457)) (node (lf 8855378520966094717072) (lf 1153035862943596552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141303419347121)) (node (node (lf 46730922074131) (lf 1144026468625399884) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001394393259) (lf 14228062292) (lf 138001394393259) (lf 138001394393259)) (node (lf 679963) (lf 8560036925811680657422) (lf 679963) (lf 679963)) (lf 16846250171)) (node (node (lf 15100747921) (lf 864791193677463606) (lf 15100747921) (lf 15100747921)) (node (lf 565315) (lf 927847084676726848) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 6936768498711723900970) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 128105521225897) (lf 105563317338136) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679437) (lf 1098994318964588586) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8781695117560772362300) (lf 15772246187) (lf 15772246187)) (lf 3162467))) (node (node (node (lf 79791760605869319544422404) (lf 13423370312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1089973376418857106) (lf 7084369471799921393704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 1071946878649925644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577880243)) (node (node (lf 12282224791) (lf 10201727000) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 6494019616045590200356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099733975230)) (node (node (lf 125355399856260) (lf 918839886764146752) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 8560172049193664806954) (lf 16443580645) (lf 16443580645)) (lf 3195187)) (node (node (lf 2885984269) (lf 837753101628162072) (lf 2885984269) (lf 2885984269)) (node (lf 1062970472298815690) (lf 828737101985054728) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307833233612) (lf 1153055658179723332) (lf 130307833233612) (lf 130307833233612)) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637135) (lf 1008889887468552216) (lf 11879637135) (lf 11879637135)) (node (lf 62127843434569) (lf 8560036922513145774088) (lf 62127843434569) (lf 62127843434569)) (lf 17114718415)) (node (node (lf 43432789794823) (lf 107214598537270) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737953558553) (lf 116560715481146) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 882806686598234124) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 1269907) (lf 86871083253790) (lf 1269907) (lf 1269907)) (node (lf 17114325179) (lf 864793391358541882) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 8707691955289546227748) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 31338833174537) (lf 1080977169931173966) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 1144046255204171888) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8707718984583891894322) (lf 66528037642313) (lf 66528037642313)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 123158389719136) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731369614) (lf 123155906297886) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573265) (lf 8707691939896383438856) (lf 123709085573265) (lf 123709085573265)) (lf 13577312604388730732592)) (node (node (lf 11879456911) (lf 918844280247222307) (lf 11879456911) (lf 11879456911)) (node (lf 105565532782744) (lf 13422755912) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120901657) (lf 140751447654412) (lf 8120901657) (lf 8120901657)) (lf 13872496543863466033208)) (node (node (lf 10551960982613777367054) (lf 12483428410) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187618913452080) (lf 1144016568390221882) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 8781713118765142343716) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 101716705222823) (lf 8264852997332330070040) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769480) (lf 950356289807319082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110232232) (lf 7674701321951836094524) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 4765048839) (lf 4765048839)) (node (lf 132503030800529) (lf 927828392979054622) (lf 132503030800529) (lf 132503030800529)) (node (lf 942163) (lf 1153052355618258952) (lf 942163) (lf 942163)) (lf 132506789224625)) (node (node (lf 14295408787) (lf 116561319788628) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 15033368672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608356753915930) (lf 8707709957593427836942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 352291) (lf 100065222787126) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1080969471739166784) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8707655929791062081578) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162573) (lf 1062965522348212272) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501035) (lf 9003074060844199149628) (lf 8389501035) (lf 8389501035)) (lf 3178857))) (node (node (node (lf 110511187435657) (lf 15033172003) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772796967) (lf 7822320299542938452008) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 828755793682972684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867123)) (node (node (lf 31337759285257) (lf 927825095786348568) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356211743) (lf 7822284278442500816950) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 8560054952304818077732) (lf 6241820749) (lf 6241820749)) (lf 141304358904033)) (node (node (lf 10847144904496058220550) (lf 105562780958784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 8855446073854818779212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7231970450385677025328) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 7315218445) (lf 7527136356769936703512) (lf 7315218445) (lf 7315218445)) (node (lf 44535523106831) (lf 140746615259144) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856929871) (lf 8781713142954398154832) (lf 62129856929871) (lf 62129856929871)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 86871082557470) (lf 1597573) (lf 1597573)) (node (lf 16040468623) (lf 9372026936926361485336) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192781) (lf 6494019600652427411464) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946257)) (node (node (lf 9731956875) (lf 1080971125435793466) (lf 9731956875) (lf 9731956875)) (node (lf 35737953443865) (lf 12483264570) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 855787287454646284) (lf 1630359) (lf 1630359)) (lf 8121147447)) (node (node (lf 12550627475) (lf 837761899331797032) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 8265060181606887161914) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 8560136017098110894116) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449)) (node (node (lf 57727649128485) (lf 1144030863249358932) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 116009885581324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 1153024871048380472) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 878288798956634136) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 139648580960286) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353741) (lf 8707709954294892953608) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107185)) (node (node (lf 14026940553) (lf 1080973874818842696) (lf 14026940553) (lf 14026940553)) (node (lf 33539064487979) (lf 123158993305676) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 1071986461069115404) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 1581215) (lf 13825605710) (lf 1581215) (lf 1581215)) (node (lf 106115557171377) (lf 9371846814931498893376) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 8560118003799113007142) (lf 1876131) (lf 1876131)) (lf 3473689)) (node (node (lf 128104447402121) (lf 6715371531134182948888) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181262859) (lf 950362886877184042) (lf 7181262859) (lf 7181262859)) (node (lf 7315742763) (lf 8707746011679214305340) (lf 7315742763) (lf 7315742763)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (node (lf 11289920815357227327522) (lf 1080950780309930014) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1990867) (lf 792723697592205324) (lf 1990867) (lf 1990867)) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 123158389555296) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 16107143280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 1153049057485979662) (lf 1810587) (lf 1810587)) (lf 69827243663423)) (node (node (lf 1400995) (lf 918836588229263418) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1144019866925105216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 7231970447087142141994) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 12550758539) (lf 139648178307096) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 140751649865788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 7674728344649111994430) (lf 8389501005) (lf 8389501005)) (lf 3342697))) (node (node (node (lf 7379454313395251101828) (lf 983075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93696104703966975552176150) (lf 102266795671606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974931) (lf 1044928579017981964) (lf 974931) (lf 974931)) (lf 68727597867093)) (node (node (lf 10330573028832560988168) (lf 83572548403224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 900819989354315830) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 6567833613938326896676) (lf 15101305037) (lf 15101305037)) (lf 141304291786944)) (node (node (lf 100616656707719) (lf 954873081829687368) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 1144026463994871884) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1153024870511509552) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 4094042125) (lf 900803496679899160) (lf 4094042125) (lf 4094042125)) (node (lf 100949364644900102929465358) (lf 7674512142180183867400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 1153051262549065832) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 1179683) (lf 1204363) (lf 1204363)) (node (lf 12819193999) (lf 7379454321087469649950) (lf 12819193999) (lf 12819193999)) (node (lf 114912858317001) (lf 6789194527430081380360) (lf 114912858317001) (lf 114912858317001)) (lf 62129856716849)) (node (node (lf 113810124972175) (lf 918841539252813888) (lf 113810124972175) (lf 113810124972175)) (node (lf 11511308765289750265880) (lf 113262583201856) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288981) (lf 1062952873400696844) (lf 6510288981) (lf 6510288981)) (lf 17114783987)) (node (node (lf 1548437) (lf 927833891879370792) (lf 1548437) (lf 1548437)) (node (lf 35738356260921) (lf 9371873833230728282170) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101272273) (lf 7674728330355460833316) (lf 15101272273) (lf 15101272273)) (lf 3244301)) (node (node (lf 31339370061833) (lf 1144037460319125600) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 116011093688332) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 8707746009480191049784) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 10603487262) (lf 13221568645) (lf 13221568645)) (node (lf 1369155863667154984) (lf 8855274911780210950174) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085524113) (lf 8560226073697495678984) (lf 123709085524113) (lf 123709085524113)) (lf 141303419347177)) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 94905178115550791936065562) (lf 139651667968076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761931) (lf 6272631653468280750094) (lf 761931) (lf 761931)) (lf 17114816755)) (node (node (lf 1843353) (lf 1179768) (lf 1843353) (lf 1843353)) (node (lf 12953526449) (lf 918839885153534016) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 1153024869840420902) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 101716168319113) (lf 7822176175558769311768) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 950373881993625642) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 8707800054874742849596) (lf 15906726091) (lf 15906726091)) (lf 3473761))) (node (node (node (lf 1122313) (lf 12483584058) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 116559507521576) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 882795691481792524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219)) (node (node (lf 3691241495) (lf 139648916504700) (lf 3691241495) (lf 3691241495)) (node (lf 8389107771) (lf 17046683772) (lf 8389107771) (lf 8389107771)) (node (lf 1728667) (lf 6936723459416915230756) (lf 1728667) (lf 1728667)) (lf 14093884494345342271550)) (node (node (lf 92370051022980) (lf 102264246042682) (lf 92370051022980) (lf 92370051022980)) (node (lf 125907840344261) (lf 918844283200045128) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8781496949281563050026) (lf 7852564549) (lf 7852564549)) (lf 3260715)) (node (node (lf 4094042155) (lf 819738703118647320) (lf 4094042155) (lf 4094042155)) (node (lf 130306960629957) (lf 140752455336016) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 1153035866970128452) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342703))) (node (node (node (lf 2885787659) (lf 1015843) (lf 2885787659) (lf 2885787659)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 846773490995822604) (lf 581655) (lf 581655)) (lf 13724936101522781798484)) (node (node (lf 101715094446217) (lf 819742003264143390) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117051) (lf 954863184882860086) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 7231916400593078714404) (lf 1810637) (lf 1810637)) (lf 141303352131776)) (node (node (lf 1384489) (lf 109960827469896) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 1008922872817385556) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 8707800048277673082928) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 7315365925) (lf 7822347312344609701912) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092566125297806) (lf 6936714436824497684488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735783) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 11879669903) (lf 954846692208443416) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 1153011673687425032) (lf 53331750412365) (lf 53331750412365)) (lf 16175194319)) (node (node (lf 1207006482449645572) (lf 900827140072210486) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 1062946276330831884) (lf 2023641) (lf 2023641)) (lf 134706416615636)) (node (node (lf 2080595979) (lf 927828394321231902) (lf 2080595979) (lf 2080595979)) (node (lf 105015911309471) (lf 7600923351756606799930) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 6936804524210208047140) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 31339370061863) (lf 112159850692684) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259987013) (lf 1144037459111116896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8781713125362212110384) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 872488965) (lf 107215269789760) (lf 872488965) (lf 872488965)) (node (lf 855780697633505422) (lf 112160789856286) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595529) (lf 7674647250169005228040) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992464)) (node (node (lf 7600770206283894702214) (lf 105564056027200) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105565532897432) (lf 12885917760) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288921) (lf 140750642249740) (lf 6510288921) (lf 6510288921)) (lf 66528306077753)) (node (node (lf 10551960965571011592206) (lf 92368641425448) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 1080966173204283450) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 8707908128071660404772) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 101716168335525) (lf 139647641436284) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 950352990869733412) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 8781695115361749106744) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473749))) (node (node (node (lf 2617319431) (lf 918841536971112478) (lf 2617319431) (lf 2617319431)) (node (lf 16174686353) (lf 9371810767442782191646) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 8707908112678497615880) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507057660081)) (node (node (lf 46730922074117) (lf 1008922877850550356) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015911211163) (lf 14228095060) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 8560054940210190172174) (lf 1007691) (lf 1007691)) (lf 1144052310303654074)) (node (node (lf 1008911880251703440) (lf 918834389206007862) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 581699) (lf 9371873836529263165504) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 7231916403891613597738) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 128104984289417) (lf 109961363914776) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 140751649718314) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 9003056046445689634876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235))) (node (node (node (lf 9740205152083657170950) (lf 13691805772) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8929061901273685835922) (lf 819747499211669544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 140748494503948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315699)) (node (node (lf 12282159239) (lf 819738704729260056) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 837769594571014198) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 6789167521225479897124) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 1008911879311720512) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 9372026963314640552008) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 8560226092389193351210) (lf 15638241477) (lf 15638241477)) (lf 3227955)) (node (node (lf 7315218469) (lf 837753101896597528) (lf 7315218469) (lf 7315218469)) (node (lf 1062970472097464516) (lf 936823494652559368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957302001868) (lf 8707908152260916215888) (lf 131957302001868) (lf 131957302001868)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 16040468647) (lf 1008889887736987672) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192783) (lf 8707610875103090622472) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017742)) (node (node (lf 1215988393071165446) (lf 900827140340645946) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 66524816023607) (lf 123157785346106) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 936849882931986444) (lf 1728663) (lf 1728663)) (lf 8121147507)) (node (node (lf 1269899) (lf 86871083286558) (lf 1269899) (lf 1269899)) (node (lf 140200551866527) (lf 9371810782835944980538) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1153022670682914852) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 57728185999399) (lf 113259362320462) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 950352988990685192) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 7010609525898806263864) (lf 66528037642281) (lf 66528037642281)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 13087408248) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731336846) (lf 131951999451166) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595473) (lf 9002839845076273135624) (lf 132505178595473) (lf 132505178595473)) (lf 132507192107241)) (node (node (lf 14026940559) (lf 918844288233209928) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 13422788680) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1062977062656868364) (lf 15101272277) (lf 15101272277)) (lf 13872496543862660726840)) (node (node (lf 8191210140077751713934) (lf 12886081600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 7822320312737077985344) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925349) (lf 1153051257985663012) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 97318121824393) (lf 8855148807692109463576) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 1004399485335765034) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992018976014504) (lf 8707718990081450033212) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 107212987891742) (lf 9597689991) (lf 9597689991)) (node (lf 1080969475564830864) (lf 1008893186003435550) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 679955) (lf 1153055654153191432) (lf 679955) (lf 679955)) (lf 141303419117745)) (node (node (lf 14295441557) (lf 1144030866671910996) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029082) (lf 15033401440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810643) (lf 1153024868229808142) (lf 1810643) (lf 1810643)) (lf 14020088513050138345532)) (node (node (lf 417827) (lf 1144014370574942262) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1080969472007602240) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1153018273038991402) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 936849883133509688) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1153051259596275772) (lf 68727060930637) (lf 68727060930637)) (lf 3211625))) (node (node (node (lf 110512261177481) (lf 15033720928) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638441930791) (lf 900812292504485928) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 846770192460890124) (lf 974937) (lf 974937)) (lf 66528306159701)) (node (node (lf 10330428896601853558792) (lf 954846693550620696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956087) (lf 864791192066850870) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 8707628904894762926116) (lf 8389369941) (lf 8389369941)) (lf 141304358904001)) (node (node (lf 88859811120682653817520134) (lf 1144019868133081152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1008918475039309900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 7674692308155511570480) (lf 15906676901) (lf 15906676901)) (lf 3506487)) (node (node (lf 4094042149) (lf 7600923333064909127704) (lf 4094042149) (lf 4094042149)) (node (lf 61028331806735) (lf 7674485120582419595272) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856897103) (lf 1153051260938453072) (lf 62129856897103) (lf 62129856897103)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 89620802043934) (lf 1138823) (lf 1138823)) (node (lf 12819194023) (lf 1143997876692549656) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192777) (lf 7231889363602151653384) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946225)) (node (node (lf 9731956871) (lf 107214866939962) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023593) (lf 139650460008506) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 882808885621522444) (lf 2023575) (lf 2023575)) (lf 8523800691)) (node (node (lf 12550627467) (lf 864783497096069160) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 8855355991966666555450) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 8707709969688055742500) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 31338833158153) (lf 1080987065535823968) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 122606955347980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 8707718987882426777656) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 8264961087021922041886) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556881) (lf 1153024867827154952) (lf 123709085556881) (lf 123709085556881)) (lf 132507192074417)) (node (node (lf 114910844559497) (lf 109964249989192) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638576115755) (lf 131955086458956) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 140753326931980) (lf 15101272217) (lf 15101272217)) (lf 8389615723)) (node (node (lf 1843359) (lf 14228258900) (lf 1843359) (lf 1843359)) (node (lf 12953559217) (lf 7600977398250670227520) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 8707691956389057855526) (lf 1925351) (lf 1925351)) (lf 3490073)) (node (node (lf 101716705222821) (lf 7084306412609045069848) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 1004406082405629994) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 9002893916859104002108) (lf 7449960491) (lf 7449960491)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 11289920813158002606098) (lf 9372026940224896368670) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728659) (lf 828752495148040204) (lf 1728659) (lf 1728659)) (lf 9445818464107209818288)) (node (node (lf 2080579607) (lf 131954482544752) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8707709960891962720276) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118)) (node (node (lf 1466531) (lf 927843787484020794) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7600977402648716738632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 7674692304856976687146) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 15772115115) (lf 6863008534118911098904) (lf 15772115115) (lf 15772115115)) (node (lf 114912724082885) (lf 140750105600060) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 8707800055974254477374) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309933))) (node (node (node (lf 7379454317793767399558) (lf 1335416) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 1062942977795899404) (lf 679959) (lf 679959)) (lf 66528306045013)) (node (node (lf 10330573028832560971784) (lf 1143997877900525592) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216672799) (lf 8265060179407863906358) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843421) (lf 6789194542823244169252) (lf 1843421) (lf 1843421)) (lf 141304291655872)) (node (node (lf 15503646887) (lf 1008916277358231624) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 1008919574282502222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 7674728336952530599984) (lf 7449944167) (lf 7449944167)) (lf 3277119)) (node (node (lf 7315365937) (lf 8265060162915189489688) (lf 7315365937) (lf 7315365937)) (node (lf 100949364644900102929432590) (lf 6125057697579801018376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1153052362060709992) (lf 140203907735787) (lf 140203907735787)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 1335440) (lf 1335435) (lf 1335435)) (node (lf 16040583339) (lf 100066161770526) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573325) (lf 6936768480020026228744) (lf 123709085573325) (lf 123709085573325)) (lf 62129722695761)) (node (node (lf 13892722831) (lf 954870336271843392) (lf 13892722831) (lf 13892722831)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 1071960072789655564) (lf 8120901717) (lf 8120901717)) (lf 16577880247)) (node (node (lf 1810581) (lf 954855489643642920) (lf 1810581) (lf 1810581)) (node (lf 35738356260913) (lf 954865383906115642) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248821465) (lf 8560172045895129923620) (lf 17248821465) (lf 17248821465)) (lf 3162383)) (node (node (lf 57728186064937) (lf 131951059992688) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 122608163454988) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 8560226100085774745656) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 12953460905) (lf 837756400431480862) (lf 12953460905) (lf 12953460905)) (node (lf 132505178546321) (lf 8707800026287440527368) (lf 132505178546321) (lf 132505178546321)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 1080976073842098252) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 13825409102) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 6789140487533087719438) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 1581201) (lf 1179772) (lf 1581201) (lf 1581201)) (node (lf 17248559289) (lf 918839885421969472) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1153029267886997542) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 128105521160357) (lf 756688308335345688) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 1044951123436044330) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 8781587031169715273788) (lf 15906726059) (lf 15906726059)) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 13087752250) (lf 40134926082057) (lf 40134926082057)) (node (lf 837769598262853778) (lf 123156577386536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762089264516544363790356) (lf 936838887815544844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 10268893331) (lf 139651063988348) (lf 10268893331) (lf 10268893331)) (node (lf 8389140541) (lf 7084387493895012302902) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395)) (lf 141304358985975)) (node (node (lf 125355601207458) (lf 102264246075450) (lf 125355601207458) (lf 125355601207458)) (node (lf 112713432342661) (lf 918844283468480584) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1153024870108856362) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 3288686605) (lf 819738703387082776) (lf 3288686605) (lf 3288686605)) (node (lf 8707854109071898132676) (lf 738665108095467528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957302051044) (lf 1153049061109858372) (lf 131957302051044) (lf 131957302051044)) (lf 3457393))) (node (node (node (lf 2885804043) (lf 1335420) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 855780690384781324) (lf 974871) (lf 974871)) (lf 13724936103172250566740)) (node (node (lf 12416393353) (lf 837756401773658142) (lf 12416393353) (lf 12416393353)) (node (lf 12953575607) (lf 1008906380142968886) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 7674638258362913259556) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 26940786663461) (lf 1144024266179592264) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 116556555026516) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 8781587024572645507120) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 7315169293) (lf 927825094444171288) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125265038) (lf 7231862342004387381256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058063) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 16040468651) (lf 9371900836136794882072) (lf 16040468651) (lf 16040468651)) (node (lf 62127843434573) (lf 6494001586253917896712) (lf 62127843434573) (lf 62127843434573)) (lf 17114718443)) (node (node (lf 1171471) (lf 954870335600754742) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 140749299908620) (lf 1777815) (lf 1777815)) (lf 134706416615636)) (node (node (lf 3959676955) (lf 1008893187614048286) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866551) (lf 8855301948771138011194) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 7674674287159932289060) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 26940786663433) (lf 1144026465202847820) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874311) (lf 1144037459111149664) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 1153051258790969392) (lf 66528037642343) (lf 66528037642343)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 109964250185800) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731369638) (lf 113260301500446) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858284177) (lf 7674674271766769500168) (lf 114912858284177) (lf 114912858284177)) (lf 13577312605488510795824)) (node (node (lf 9731956873) (lf 107215269625920) (lf 9731956873) (lf 9731956873)) (node (lf 101717040758936) (lf 139650862661696) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901705) (lf 1044949469739221004) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164312)) (node (node (lf 10551960982613777399830) (lf 1144006673993547816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702576) (lf 1080966173472718906) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 8781695104366632828964) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 92919941079177) (lf 86871619387416) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 950362886474530852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461608) (lf 1153051259327840312) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490133))) (node (node (node (lf 4764803079) (lf 954870333990141982) (lf 4764803079) (lf 4764803079)) (node (lf 106114751733905) (lf 7527172388865490616350) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609772716176) (lf 8781695088973470040072) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419314385)) (node (node (lf 1243039678052057092) (lf 1080980471888609364) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001528610987) (lf 139652204838996) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 8560117990604973473806) (lf 614427) (lf 614427)) (lf 14020088513050675347548)) (node (node (lf 303139) (lf 954863186225037366) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 954868682440998976) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 7674638261661448142890) (lf 1597603) (lf 1597603)) (lf 3309861)) (node (node (lf 6789194545579406164104) (lf 112160387203096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162629) (lf 950362887279837232) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1153049060572987452) (lf 1941613) (lf 1941613)) (lf 3228003))) (node (node (node (lf 9740205152083657170948) (lf 13826023502) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 7379562412976084877352) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 140748628738060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9224480056519836713138)) (node (node (lf 6715326495144419672198) (lf 864774701003046936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 7379562420672666271798) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 6936741473815424745508) (lf 6510321741) (lf 6510321741)) (lf 9445881518900173848766)) (node (node (lf 10846928731713944436742) (lf 1080969473349779520) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172896167502018) (lf 1144024264971616328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 8781695107665167712298) (lf 15638241445) (lf 15638241445)) (lf 3277107)) (node (node (lf 4093992973) (lf 9371783742546483036184) (lf 4093992973) (lf 4093992973)) (node (lf 1062970472298815684) (lf 1044909887320064008) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 8781695128555888640080) (lf 1957999) (lf 1957999)) (lf 3309941)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 12819243151) (lf 9371954879332323426328) (lf 12819243151) (lf 12819243151)) (node (lf 53331750395977) (lf 8781397851398063046664) (lf 53331750395977) (lf 53331750395977)) (lf 1974385)) (node (node (lf 1216014781350232070) (lf 918841538850160698) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 66524279136297) (lf 131953878499386) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827015) (lf 1062950674377408524) (lf 1827015) (lf 1827015)) (lf 8523817079)) (node (node (lf 1532059) (lf 1144001176435408926) (lf 1532059) (lf 1532059)) (node (lf 12819292319) (lf 900822188377571386) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 7231970443788607258660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 57727112241161) (lf 113259362353230) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 950373879711924232) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8707709980683172020280) (lf 62129453998121) (lf 62129453998121)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 13087408252) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176328683662) (lf 10604183582) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085556937) (lf 7674692286165279014920) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363565)) (node (node (lf 114910844559503) (lf 954873085252239432) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638710399027) (lf 139651399532616) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 1071984262045827084) (lf 14564368585) (lf 14564368585)) (lf 13872496542763149099064)) (node (node (lf 1302681) (lf 13422952520) (lf 1302681) (lf 1302681)) (node (lf 12953575609) (lf 900825486644019264) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 8560081975002093977638) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 128104984289447) (lf 711652312061558808) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 950357389318963242) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1153025970828460092) (lf 1925227) (lf 1925227)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 107212987924510) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1008893186271871006) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 738668406630367244) (lf 1745107) (lf 1745107)) (lf 9445818464107210014928)) (node (node (lf 14295408773) (lf 1080987068958376032) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 139653010145376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810635) (lf 1153029266276384782) (lf 1810635) (lf 1810635)) (lf 14020088509751603462204)) (node (node (lf 1351843) (lf 864793392700719162) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 9372026958916594040896) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 8707664936990316838954) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 1400875) (lf 10201530392) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1062965523153518652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 1153052359107919932) (lf 8389533805) (lf 8389533805)) (lf 3228009))) (node (node (node (lf 6198790635083801870468) (lf 15033983072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34638307680295) (lf 9371846801737359360040) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 882798990016725004) (lf 729111) (lf 729111)) (lf 68727329415253)) (node (node (lf 10330573011789929414664) (lf 1008889889079164952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 864791192335286326) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 8781415881189735350308) (lf 8389369933) (lf 8389369933)) (lf 141303419248833)) (node (node (lf 10847144912192639614982) (lf 918844284810657864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 9371954907919625748556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 8560136023695180660784) (lf 16443547845) (lf 16443547845)) (lf 3178809)) (node (node (lf 3288637453) (lf 864774699392434200) (lf 3288637453) (lf 3288637453)) (node (lf 100949364644900102929465414) (lf 8559928836122088685576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 1153055658985029712) (lf 69826572574799) (lf 69826572574799)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 86871082819614) (lf 1204359) (lf 1204359)) (node (lf 11476983951) (lf 92369580261406) (lf 11476983951) (lf 11476983951)) (node (lf 12396716465226540220488) (lf 7674611221371986198536) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 62129856913489)) (node (node (lf 113809185431687) (lf 102265521143866) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524816023577) (lf 109964048269376) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 936852081955274764) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800679)) (node (node (lf 1269909) (lf 900812294115098664) (lf 1269909) (lf 1269909)) (node (lf 9371810785588751548574) (lf 918836586887086138) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457315920) (lf 8781496945983028166692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765)) (node (node (lf 57728185999397) (lf 123154966970464) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 116010288283660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 7674728341350577111096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490121))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 819742001653530654) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579089) (lf 7674701293364533772296) (lf 132505178579089) (lf 132505178579089)) (lf 141303419363505)) (node (node (lf 14027202705) (lf 109964250021960) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 13691191372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 140753863868428) (lf 14564270233) (lf 14564270233)) (lf 8389615675)) (node (node (lf 1253521) (lf 15033565280) (lf 1253521) (lf 1253521)) (node (lf 141300197728433) (lf 8265060184905422045248) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 8560136018197622521894) (lf 1990887) (lf 1990887)) (lf 3522841)) (node (node (lf 97318121808009) (lf 7379454317788934766616) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 950363986388828202) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1153029269363392572) (lf 16040960235) (lf 16040960235)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 1144001175227432990) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 846766893925957644) (lf 1744981) (lf 1744981)) (lf 9445818464106941382832)) (node (node (lf 3691192343) (lf 131954482577520) (lf 3691192343) (lf 3691192343)) (node (lf 4362575931) (lf 1015928) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 6494001601647080685604) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014)) (node (node (lf 1351717) (lf 1008908580776837178) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7822338331533634011208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8560136020396645777450) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 1053944578863022218) (lf 7084369463003828371480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 140752455172156) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1153035866567475262) (lf 132507057873101) (lf 132507057873101)) (lf 3162479))) (node (node (node (lf 7379454317793767399556) (lf 983107) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 778263) (lf 1071950177184858124) (lf 778263) (lf 778263)) (lf 68727329300565)) (node (node (lf 10268876937) (lf 756691608480841758) (lf 10268876937) (lf 10268876937)) (node (lf 11732696719070832541726) (lf 918834387863830582) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 14832804045) (lf 6936768495413189017636) (lf 14832804045) (lf 14832804045)) (lf 1157564758318907584)) (node (node (lf 127005875298439) (lf 1080973871396290632) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181639) (lf 1008919574550937678) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 8707746005082144538672) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 7315267597) (lf 8855355973274968883224) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 1153055660595642472) (lf 132507192090831) (lf 132507192090831)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 1179715) (lf 1597579) (lf 1597579)) (node (lf 16040419471) (lf 102265185058846) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 7674638242969750470664) (lf 132505178595533) (lf 132505178595533)) (lf 62129722695729)) (node (node (lf 10671480971) (lf 1008913531800387648) (lf 10671480971) (lf 10671480971)) (node (lf 101717107875993) (lf 123158187999296) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385241) (lf 140750105313292) (lf 5973385241) (lf 5973385241)) (lf 17114783975)) (node (node (lf 1810621) (lf 1008898685172187176) (lf 1810621) (lf 1810621)) (node (lf 35738356228145) (lf 9371900854828492554298) (lf 35738356228145) (lf 35738356228145)) (node (lf 17248821457) (lf 8560226089090658467876) (lf 17248821457) (lf 17248821457)) (lf 3211535)) (node (node (lf 57727649128457) (lf 131951060025456) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 129756532932620) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 8707800052675719594040) (lf 132506789404841) (lf 132506789404841)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 10603749406) (lf 13221666949) (lf 13221666949)) (node (lf 11879653521) (lf 7600923336363444011038) (lf 11879653521) (lf 11879653521)) (node (lf 8855446076609906966728) (lf 8781587002582412951560) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 112163273244748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 139651802185806) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 8560027918612425900046) (lf 761883) (lf 761883)) (lf 17114816699)) (node (node (lf 1843345) (lf 17046831230) (lf 1843345) (lf 1843345)) (node (lf 17248559281) (lf 9371864829330008408128) (lf 17248559281) (lf 17248559281)) (node (lf 1925315) (lf 8781695105466144456742) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 128104447385737) (lf 100065759117336) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 1062965521945559082) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1153035866433257532) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 9740061028098481635332) (lf 12886237248) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089973376620322978) (lf 11275272232) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 1044925280483049484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846332147)) (node (node (lf 12282175639) (lf 711652313672171544) (lf 12282175639) (lf 12282175639)) (node (lf 12953559227) (lf 7379535399074901999670) (lf 12953559227) (lf 12953559227)) (node (lf 1663131) (lf 8781397866791225835556) (lf 1663131) (lf 1663131)) (lf 141304358985967)) (node (node (lf 1026913085091496068) (lf 1144016569598197818) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377215173) (lf 8855365006862502707272) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 8707718980185845383210) (lf 6778560549) (lf 6778560549)) (lf 3244337)) (node (node (lf 7315267627) (lf 7527109335172172431384) (lf 7315267627) (lf 7315267627)) (node (lf 990906280989769924) (lf 765686706262343688) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218402152652) (lf 1153051260133146692) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 1015875) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 12214796342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038938879508502) (lf 882802288551657484) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134706416615636)) (node (node (lf 7969822186296669536392) (lf 864777999537930270) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117047) (lf 1008906380411404342) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 8560081973902582349860) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 31338833174565) (lf 927853683088670796) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165191) (lf 1144030862041382996) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 1153035865627951152) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 7315365901) (lf 8265096191712208519192) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194343) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p21902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e363d9878c9c9f1c0c3a14e4d82aa14bc1304e4b82b62ffc5f98c2f058230e2724c5690d0130e660b81e317c90cce5f98c2f06660b825f9c15b17fe07e45f247e586f600823e7c34308b20d523b0c2e705ca2872394cc1f02b62ffc38cc1ef17c91c0625784968dff1d7c3f487ce822b16dc2ee4113822a044c01046fd8ff21c62343c5b5187d196637e800a8b5f16f42ee454b8e02002a0b1c56d0bb9056e0ad8c1f0a96056c60f8163185e07cc5f2425d8c3216520b1c14f04ba008c0b1425d82b6307c726825d17c90cb63f287f90f990afe196823a84bb37f45f9815b183e053c0ee8c170b7a30e462081630b5e178c12e81d70786309415682bf017630dc3438dfd0cb22fca343c14d000a01e45f6821f042e30fc604857b04de39240b746598176053404287290e2e115c37f86870ec2196412b4dfd829e37f261cc15b183e077460b814f0b7a30e40b14729818e021439487e90e350f6e1ed83d709c530e60ad8c1f03ba305c0a7800f008209740eb8c39184a0ab422c814d0cb602ec7254e4d987a07dc5f24e4b818e095c3928e458fee1d8239bc0f30e171c2c39b47e78cf6031c38487e682c3053c2b381609c731a9452f4e378ada1d5e0a7816080af015c24b436f868e0dba3a7c57f0b511c162b8815d829e0572381c7f70e9516ce382874e8b5f056c60f814f001e058c2a5cbe50ada07dc61e43e78bb60eb62dc85bb09c50cb63a587f70eb905de2a4802102ee152401086a304bf0394141425d97ca003c0ad8c1f029e07cc0fb8c2f187a0b041d64251829e15c43308163002209820b4c74d0ff21d5a0adc1690346057c61c814f02ba152c0ad416987ce2fcc71b8c27029e30240a4825d188215c41968c3704da3914617815d02c605ec0dc800f0022010461d8be50af238e40b4874d0e061d5c3b185af182e094412f8c2484a302ec12845af80f607442d785b50b6630fc61e86330bb938e661c8be5055a38e461282b5182e075c2de85bf048230f41f08c3f079a184455a4e459c8a305c12e8c410ae22f940ff8c3d188616f432185dc9c93390c1284b8f829e058a196c25d188215c4604814907ce2fcc71b8c27029e2e3c617832d02ba0b840bd81b9055a0af461d8c250af202ec13582510ec61c0c3a681689c8b079c5f2476f8c86310a1abc7610fee1dba12ecc091c6e309c7228c2506ae099c1368c3704ba30bc5c7cbe50406079c60b425d829e0972393c347008215cc1b5467d8a7a17722adc347008215cc1b643ad8b7a075a1abcc0902920f9c5f98e37184e156c0bd81b91876153c352857906ae115c22c8c39068e01042b9836d0706166472487ca86af30242ad81b9187615e471b8c270d4a153c0bd866907ce2fcc5c7835718720d1c0208573075a16542cc860f07060db41b584f708ce12b4621833f0df50eb60a487cb0f9a1bfc381874b0e4e0eb4000867c86af156c0dc8c3b0af238dc61386a50a9e05ec0a483e717e600cc1ab860f0b2a1f2c3e686ff0e061d2c39383ad0cfb001c063435787ce2fcc019855b037230ec2bc8e37184e1a940bd81491c920d0c2a787870f961f8c1ab85950cfa0f0c727455b87ce2fcc71b8c2702be30e41a1855b006611647238c3b0d4a15e40c68e4b0cfa39343a586ff0f0e1f2c1ab85950786183c727c5cd0bc230f2726cc27031a15e4395c14902d11c26384872a9c9706342bc81490fc6392637f874b02d1391e0a7856702b939160a483e717e638dc61380bb0cb609ac12a87610dfe1e1c3f18e4502be30e41a1855b0066116433c83550d4a0e0c61d8c430c9216aa722ce37184e09ac0a4865b07ce2fcc05d82550ec61c0c3a6817b037230ec2bc816887cf053c01e83e7187a15b40b14e438e9a1fe43b143e797ca171c01e8e37029e058c2b385730ae230e41f083cd1882309c61d86a5156d0f861f384cf07c1390671281209c7f12bc71ec4f908cd38ee38d878b8fd21e2a71cc66104c538de0da814f02be30e471b815d0a9700f45f98be5004600441a1814f0a5e152c2b3856d0ae230ec61e8c41079a11641ab87870dfe1d2c3e18e3903d6305a71cc207040a080461f8bed181216c42ba8049029214a40b7865b04ce09846124e37836a38d60a7815a82bf053c020857302bd17962e1808103ad097e33082c104c5097615e825d04be004429781628bc3178429685e49c67052c024816a9c63202439c497f9c6225fc2088403131538c64bf8977080e25c24d9c295051a0a5c4d9497f92fe260c205896e9c5f01142bc816a821b0434716c08109c51e563f787f10ef9146e282851d0a361b8426e83f68b5b1f7c3ca45ab8b5a14ac2d54e2b8a0a113c256849682fb06240be8c009c3b141c70e4e298d861b042a443ad8af205b21d3c3ad09060e9a713c14f0ae6058a712c10b021a0082711c7b70b3b1ffc3d1459b8b3a148c2cd4e218ffe1eda23bc47d08ee1b5a70fc505084638761bb83fc9c370ddc282842307f1386635f86e49c2f141421784f30a4138561da83dc9c27142435086bf0dd2087c1674e118d7e19941314e0f8e722024396479f8dae1cfc3df880e85971e243fc879e85930b2c27082c89c1b21e443a85489c1712ac14886aa9c130bac7004e078c2e184c6e04e0589fa126c27285129c07273c551828b14fd380606d81269bff12942874dfd807a058a6fdc0bd04c1) (ReplayFast.packedGroup 6 0x1486282852088d7113c2354465889e1192234c44f08d10f061a583c086d30d1c1b4436b868e0daa1fcc50707f10e061a4838083af054c0eb43fb8a0e0fea1fbc50707ed0ff628383fc87ff141c1ff46e98a121ba2370c5090dc11b9628486e484c70554131426582aa0992130c15504c137ee0aa8dfa8dc7142437146e78a121b9a182c3051d6517960a985e49c2f12cc70b4edf81c60c3c096c50b025901d628482e300e9131e09284c707e137fe25284fd01e63a0c6ff4737894a1cdc7024edd876a0f8a39bc7370f813b6e74c86aa9da713a4359868f1da53b662838377092d3a162828e848ecf142435f87668e7312ac14c805d0b221ce2289c4fd0a253b4e2518ed29daf09f43654ebb81aa3aea0b7c4ab053201742c880f302de1ab276ac4f3083a0f72769c7fd0d953b4628180d5024d0c8e3ca83229d9f03042334ecd8ef20c9a3c9c7f10f2503b674180ec85470a8c6c94ecb895203ca764c5e7044d1ce639c80f29d43140435c8ea0900f202428088070dad3af628486031d79397e2848e5e9d8f1d2c356476f8ede11bc236879e9cdb171c7364ec589461ae4179876e9cef142c1bb84271ced3b0e34986ac9d7b0c54372445d88921172751cec306553a7e2818e9e8e7311f4356470785de1a3c14a850301aa12ac75e87388017002c3d98706987f140c61f4e0181aa03c2607c50305ea3802601c5091d451e9e3df87a68f37311c6018183181d03d6404879a81db03d423780ec9d8703c4760c7310ef9118e22784628667113c19947df8f060caa3eec7df0fb93afe2c686ac9d7b20243bc87eb0e5a0ca4356819f01e53aee35b868f1d691cd628187348ffb1aac13ec27d0ff91ca617380d5064a1ca45f64eb997fe1dea75bc3070222384c7594eb585e61e7e280879e9d5312ac7544c3d8a0230f2759c50b01c60444096415b8d4214240ad4eb1876a138a0adc30702b61afc75586e89d5f162c1c94ead84420aac1414eab8c061bea748c4fd09d21acc74847398e72201c09384c90dad3aa6078816f0d5509f63ff87ec84f709ec24a827c8f3f1e7c0934ea7889219cc22f4ea585b20c92751c30702b53a8634782e918793a7e093872906511c6638c832697cb1a3c5f2476589fa128c27487649c7f113c71f47738ffe1dca3b4c8090ed13a763f686aa9d37181c74b4e999ca61faa3d4c8090f5211fa74bc69b0d3e152272bce57065138f62278e3c9d2b132471047c78cd21aaa3c2c505087212cc29047838f0a1e0a3dec7bd05b21f1a749c43707c53a4636b8e550a253a3e2c585cd1b813a362538e8b8b161ab2620ce291881143e25084150a1d3a2622984e298830c0c16682cf04b63102743c42d07f93a1627984330a41398e3bc878110121efc39c87bd1cc6049a61fcc3f01aa1f0409387418f0a1d023b5c7f10ed53a0e3dc87318fe21cc2740c4f508cd1cd639a81268f8f1f1c1924e7f8ffe1ff43664e7d8ef21e0440487bf0e721ef409384bf0a2539ee1768c3b9876392a38cc719100d39e635e86bb0a911cfe39f87c7064d39de04d83f888cf113c2334e7589f60482231c35908c539ce27d8421076a0f7a738c4e909fa1de43da87fb064e145431086cc9cdf15842ee4e6d875e0f92735c44f08c539a63df87bc9ccf383c0784e6581aa2fb203bc509062a01d630186e6801b01d400680769cc711bc2894e618c0e18242a44e5f8c061b8272ec6b705b21b2a72dc5f50bf615223b7c5010a261ed44048739100e1dba613c501184d1cbe24f84490e5d396670283251caf1ef43e3c7bf0f011e8e3e387a29cab1ed4729c809100d392e280869905da1b5a710c5010d320bd436b4c4183aa152261fc4a50a2530f636b8c3b900e202461bc7790649309e274852517ca1ff423687ff0f6e144a612c377075530263b186ca97ff1ffc3fe4bed8a060b9c083812697cb140435985250dae1ff43e3c7ff10151cbe22f80f10f461ffc397476f824e11f436b476786161b8a3b2c6cb0a261d8e71087fc8eb719a436547598f7e1cfa3a5c7bd0f7e1fca39ac3250e531ce438cc8090ef11a1e06f86a104fd149635986ca877f0efc2714337895e13e4232433389ee0d64232426f852e12ac079425380c21d2c3fb870c82b71afc35086e28007056c5ff80030e3105be3f981598f7e1cd2004c56f08c21a22002c5610bbd000e3948c37066e30940ad8bff028e1dbc620855d0cb6001415682b5182e0814100820717da302461f804904de15ec0b7874b0e9a1fdc3fc87430ec60954001815902fe0ccc6134005866e30943b78c410cb6056c5ff855d028e2f9460b8005181208341058687187e2fb403e81d10eb21fa43b287c704ae002429481e50aea30f47288c3a800b2f9460b8337184a1dbc620865b02b62ffc3948c37028e09bc12987670fb21d443ad852517da084c61f85b50af60012292c07d009214940e84be5866e30943b78c410cb6056c5ff8729186e051c1028201040e2fb46048c3f04de01242bd82531c8605ba343c201041a1a1c60b476f8ede30f40ad8bff03fa2f9261cc5370d0130be09d82aa8edf15a43b785dd183f14f43404bf3828e0562002c16f000a0742394c15b17fe30e40ad8bff04061c6638c8c1e866f1ca4725833717e630ba19bc3371885394631f85610b0206bc2d34337866e0b8228dc483090a146a292c52502dd)) (q (ReplayFast.packedGroup 6 0x31422c893d00c2030c123870d0a520dd41d985eb081a0fcc04380791eea0f4455c48538b923d5414e86731f421fbe09e89288e131294289437186e2172609e89348983103c27484a509fa37fc078802707120e3c3d484c1089a0f3c2e487af0e12031a1b8cf55094a0a74143817b09ca38143db87b90b3a2ffc3e183710ce639f4355845b08be1abc429885708fa1a3434880c50fde0e2c1c78dfe8fdf15442cb87cb0f9a14a43c486b506a6172436343719c0a1ee43e187b51ca638c42248f55094a13f414e828715022b4c34980d71d861ea47d38371090a04cc5188f170fde2a4c56d8fa38d7e0bec37686e286e30dc42c284e51f462ab41c38fa49f4f2b4c2728fa7155a10f449e4fa788023e961c48dfe9f470eac02d87369eab0504150829d050e273c4e589c9137e27444ff86930ce63d54355409786fe025c1fc4fa19eaa382a7c6c06d1f193e7e34c8e909f3b165c0308f9b8e261f427ccc6691d513e5e26e86e48f231e443564f958b9a1adc366410b82160f0427144cb8996200a759c10705e2399e06d8e671d653e4e0eb821f1f231af43744f8f8ba61b327c6c5a3087a0e9a671c6731581076667181d91f1a350c0fc8c6883b307640f781ed18d93e360f081e318f5338e7c68cf718a6079c6714f8d9f1a31440f98ce69f1b07740ed8c569f1700f47c4c571171d27fe25189fe9f0f03547338ed09f0b12f428949ff893a12ac4ff4b7b89ca117a501ca03094a2dea4a6c68f0d2625327c1c0d701e13b6e3598edb0a013e06355874b0a213dfe25587c30e621ab423e80f08cc71afc7b986e30cc637ea7bec4bf097a1e7a7bdc0d71d513de653f867315013dde17580db0fb20c927bac43101713dce0878f4086c30d84067833686df0dbc1d14f718ce61aaa1a0c29d06813dbe5ff873a9edb2ffc3654e87847a3a1a7b5c0a307fd3da62de81629ecf1a847af4f658c061b92607cc0f0f693d8e20f83fa86df00ec1b74f618696138a7afc6030dcd3d2e7a585129ebb1bb47adc2fb1eb3180c70c4f579cfa3d563a58e049ea713942884f518c020fda7a7c3010c161b9a7a6c49502593d2e17881070f6a38c47594f49820e0bcc35c876e9e8f1a3c3554f45821e04827a1c7af0f1a0d4a720c00f1c813d0635f82cc82b305640794e4189f6390279fc2990b1a1aba79ec10102413cee0ea82ce868308f41a04f3985fe39e43714f11820e3c4279bc3b709f60f7a79ac56b06d53cce35b87aa8f231e443f947418e821fd2798ce690a253cbe32f86809e5b1f0c3554f2b8d7e1ba2794c37707ed3c9e4018e690a293c9626f83e29e4715bc1b64f2186e60fba78fc36d0ad60f8a70ac41f1c293c7618386e88f7f18143df466784b6199a241c483092603fa78dc40507dd3c66043823101713c5e17881071d653c562db85de9e2712441ff4f1185e63b42781c60507ed1f1e1e984c50d8d0e66254866908d60d341cc8f030729119e3e384669e171acc3478f0a9e1f1acc36a4f0d88fa1aaa785c5ef0da93c2626286d49d2b13242804c0f9c62394c3f7ce95181d17de25687ee87770eec2fb83f69e0f1acc34786d49e0b0c0c6eb4f0388f61a940794f018d723bfe34785009d9f19a47674ec385223b0a77ec37707f13bee1a78ee89df30ee41ef4ef781ae0a440794ef58d1e3a42779c03b06d13bc62b485dc9ddf0edc27147db81ca1f6a776c09d07f53bae35986c69dd313943398e051c47388c22d4e559caa144a22ec45d0b3a1edc2884ee78d1e1acc2804ee5894a145a74ec56f06d51a261da83f68d071a2429786828e5f127c33984ed08be1cbc2ce847d1d39097e0b8828282e705cc12f4e2f9c5e1a9a3ffc7c30ffe384c1a68ec58cd211aa75dc6fb18053a1e0b881cc8e4b19643924e7d8ce6382a713c0411c4d398e3a585169c5f11e41c94e138b161aba404ce310f6a145a3ffc7930f86162c1c984790d590fbe1d883ee8ff300fc1b547f781320c122a5c17104f5030e01380c300c2152c38747f1806e00ec23247ef89e214823f4c5c70d8d1f6e0708020898f13fc26347d989fa39f23ebc4fd1cc51f4e0838eba8f93041c76247c58606384a3dfc5071d0d05f60c3817c8daf063c71741298a0604a20b3c14902cd145e27e851684ab053412a4257829a095a0b5c14902d507460a581d086a70d0c1a9435586860d521f8c4ff07e1117e224845e88b7112422d451589fa1452280c5010dad049628181248257140c09546d98a021b6236ac5010da90fd627f83f487df13fc1f743f389fe0fca265c7bf09951e463df87908f2f1efc3cb47118fd21c423d6c7f90f59152e3fc854a8f131fe43c447458ff21d1223fc7f108fd1f0e3f887ee8f331ffc3cc47ab90121eaa3b8c8090ee11dde3bb87da8f671ddc3e9478f8eee1e3a391c7b30e451c4e3d987128eeb1f643ba45298fee14a21bac7f706e919663fb86588f631fdc3eb471d8fee1c72294c7c30a511ebe3e485288f5b1f1429444cb8f62132a3d5c7af099511fe3d5847e8f231eb423f43758f220dd2771c68f1d6b1ae40838eb49dc315e40b6c14902d9143e27e850e9d67036c093c503024d144627e851088c712bc27b84628db7140436d4e0b8d26382a704c5031c110cde22783369c33142470c4e1182aa38421b3c34706cd0db61a3836c8ccf114c33340bf88aa02fa0bcc15102f1) (q (ReplayFast.packedGroup 6 0x41c799425f86221a8406f829f04bd3fde17382eb12813fd60668e3c9dfb02742138efc851f1a4c1474f9589de3e527c9c07f1f253bee2508efa9e7f12ac79f4e138942384a7e8c5bd0bbd2d5605a8fd08bfb2d542fe4f7b806e3dea7f9c5bd16d1280e4ff8a029dd3126c7744ec389563b0a749c4fb1d253bde2558ef688c315bc2304f6580723d9277cc4fb1df1117624d84e508b93f762568fdc8edf1ae41748efe8b0f1acc177876e86ff0ff41fd837f0b0d1c06227870088eb38c428186b717da041c23a87aa8ffb1a3c3fe85249fe3014c1cd83809f1b0d1c2a1853109f23e327f7c3b107e1220616c8f9480db0d1c1a485390a6212bc036486990d219cc4404fed868e0d2c27d843707bd3fae2e985cf11793fa627d8e0c896f13e425b4ed5868e0d2c76a4fe7895a13c47354fe586960d24215809d07f1337e1a383490a7214c4259843b00db0e8c1d2806d0b4d302e3398df68f37302c3cd818f0332337a7f1c3470a8614c42588f8d8d0239aa7bec6c509c538361a3834b07c9379e6f28d790c2a379a69fc5310a8614fc29c8e0c99bb10c41ef4c21836e1d5a605cc471a7e06046934c079efa233a035c43d00d505f66038c2102fa33740c88c0a99d33e346744fe185e63d462808cd788fa049a0abc157054e07ec67642c5858a138a25bc4b119ad01ae1a3834900d612dc1d24d2f885a0d2c1a48f509843301c6108cff030234ba232c4f908c9233607182829187226c1a7889c9173230c45c834f11993f7e14b88569fbb13c423246cf82e20c0c141446188c20db2364c6c9097a1b3a233c2f10522119a2ffc4bd099230fa2fcc5ff0bf21522168c15502a60b4236bc5c50a9105260a486d69fb71f641944fd9820e3b427ebc5090a0a1bd20dfc567037e3f2601c8756836706cc7e44fd58e8e1c4c02f4fd38a6a177a7e8c1c50c9609327e7c5090a0a190c37b4fcd8c7e09327e5c2e712bd3f262c0805102f13f1e02180609f8b393c7de4fb9808a3ee27e1c26d0e553f06022816c9f7f18642ba85969f7b01247dc4fbb8092059a7dcc57b02d53ede3078f149f6b01242bc816a9ea7126c7a9475f8e221d7a7d9c16b1f63165c3d987549f5f01340524e3b805e0d4c71d808496d315b42f143f186e610241f84b5f81460c122fec5fd16b210245b44b558826103420a8b548bfb10142078b5e86fb17f41be83f69f5b13dc1da841f0bb20d8c1ee4fab873e159401d836c955b12845564fa98942145a7d3cc7b19ee07f46b84fa5807615941cf836a9a6716f42b685de8b931a3c2e44cd7819a1192614cc291a1233740c58c00985330a40bf8195181530a661481811a65301e60381930312067c5fa4c0799ae06640c18c069a073e946818d7299af335c5fb4d039a0607e46434fa59f4a34640f78c9e9f4b07b40f98c649f433e846898c9903de35ba7d0cfa1190607b462f4fa183f207cc67f4cf19f4233c463c81f91ab93e867d081e703c231927d0cf751a313e367c68d1103c6325a7c6c1e703c23172674cd5518e207e467442a79f1a0a9c63681e518ad0a9e0f582a69f1b326c68a81e31ab133b67c681e703f233b27c6cc7503c231827bec8d10b1622c27bdc0f700dd0a3e1478ec69eeb327c0f18d5c99cf344464b81ef1ad90a9e0fe8ce680eb01d41534cd7831e335a763c4a30b1a3b1c2894f65836e38d27aac56d02b93d2e06083d09d9f139c288407580ea04cc745c13d11f1303e517869314390a8601e804108c901d60a083b306e23a2c03a8345027a24fa124c34513a501d603a82a1049227340a083b3098613a41b88e8b0d260cf42518047050e144c39b87b50f72271471887c31e2e1ab44e0858505f6303a74dc4f91cd5303e78b89c10d7e1b8c2488e19095e20dc41a88e30c0e01b474b835f0751092619e804708ae05041d984fd06e2128c745869301b60a1c26184e90a261ee439880f30f6a38c43b4814d10ae031c17180751e2e303c1248852981f121425786e30d7e2a3c39b8a86849313e4023407582820ecc26184e906e23a2c06d8693067a128c27e804708ae0a1c1248c0f0a221ed43dc8e310ed21cc40a68e9b00ea215c07984d1018e0b8c7b24e9b850e0dc40a083b30986128c74584e905420cf41248c0f0a221ed47188f171eb62702607c4010d26128c28987b90f861ab42c286030cad1c961ac8f8c80eb1a4c06d87b50ed205343dc87311c62128c27e845710a6215c079848500ea031a261c13d12790d1606d869309460bd47be8105981e144a063c0271da204ac26181050206010c23f80c7068a1c9274ccf4b13813a2e14e87ee9cc713a42738ab890a71f0c39888528e6f128c20a8e631d150cce2578463066619a40608736829b05240a682729bff173c2e88ab8955b13a4288487f82aa054c164885a90f7182c70c4857895603c2429c4ab1c163b3c07847378d263dea33ac6611c9119b6340856f08c9119e34984ab1e2e041c39e8e670f86030423345c98d563a6436a4587877a00821e8c4af0665025674b86e68127024c04a8020808f050402383b3827a24da1bac6b70d95011e0238371827a24ea123ce7901871b8c74d86e4808f214c1438f550b920a7454080d70d2621ec43f84e508920dc425284fd02f63e8470287370cda19d43da87b70f72016c07a87a90f321f0c39880471d863a2c0788587155a) (ReplayFast.packedGroup 6 0x390c0a44eab89a24032365c6730d9539fe27782dd1e2121ae3bd84c91cfd1b8e26f8120890f1b8c75586e881e3272c078848707660a947758a7b10d60ecc54f82eb01aa2b34799830b05ba3632799c4ef05aa3c4619287350ef613242e98e7e90d721ac1d98a9f159e031c56640f193963bac1d98a9f10d62b34063815b159d031e14b80d50956140c34782ef0d6614043d5880d101e1fac39687590d5609bc0788673018d383e181822c8f5738c47298e0e88e30b5419243ef876203d43d5847107dd3bae1d98eea8fcf18043f34efb8d42180c0b886e90d76038261cc52b18713bb63ed837a9dd72a7c56689cb151a3b3e14b8ffe9d6b150c29f834b1ef93ace29885390b493aa63398ac68a7714cc29d85a69d3b394c36d4e9985222a02745c6ab0fd638c47298e951da10e861d085aa9d0f00f42d04e49817a098a710c9d10532298260fc4ad1d023a747ee437b86f61c025c3c5bd03ad05de0aa825902ed2d8e70587418e823c5a543c5731bf9296e08786bf059d14b62968c1e8d8b167c724465f8cbe1b142968f2e8a7b14b429e867e890f121c4e540e184f60a0c0708262876705041d949938d6e1acc59448578d421b9a3f7cf1713b11a060b882248b3f14bc29e85da890f0a4453d429f8a060a7a124c49d094e2d8a0a6d023029a121c124859e8cc7101476742498fde030434082670cc609223f7c0c10d02128c2738e988d03036c80182911d06215a2cfc9cb20460534243859f018212ac14887ef1eba1a045c3466385be1bb417d86628fdf121c811814d0b3e030414880db10ae1cb47188f17164516862b68b8e8b3f272c06083c30b3e168408782df052212ac671844f09f240a4567868185ea38822d0c6930522036c754459f81820a442558eb31519121e811814d07661a0422541c9839216842cf8c40839305c42438eeb03911a0626187ef0946030480187b90e62380409e87b70b3a139c75380d501de016c14c86810486264a340ca5b1e221a024c9c4a30182400c3dc87311c0204f414c8911019e128c06090030f721cc4700828701aa03bc02d81711d0e071c2d08b8e890f121c0b88e6b04f6072412d8573201217e411345718ae21d5a3f3c42d07f51f2671f901086030c046d7466d89f2138a0a6c14d076516263478eb489fb10b43028eec898313e419bc66d1c790536745833720460534225c13d11c505364c9813d09460a4480187b90e62380477b80270f86382c761854f0d26036c3da8e3109ce041427e814d09820e243d48449089611343f344c196ce3c5c3768f5b161d053680187b90f86382c761854f05221a4c06d87b50ed205347188f170e621edc3cc84e70946041473e866b0f9213e44298485150e162440f84c0950f2a1c7d18aae9327400c3dc87c31c1619a471f813d09460a4480187b90d26036c3da8769029a38c42738105127a1f2625182910e62380477b8f170f86036c34984fd1cfa2a2c0638ac705c61bb47ac43379d16408c19b89930f913bae2b890128f93139c4df8eeb09f240944e987c9205a2702775c9c9138a3bec4e84993827a408c3f783370d02409406a901912563b8c49f4681927a40943408f3312691a065638efb155d0cde19b8e8a8a6f1f0c7a34337827a0cda1e2c2f320090cde2738929078a13e471f8337068e0d7c81689930d0214dc4e98f491381264e49e86690d0214dc49f8eeb200514de34e85450a6e1bb479c43c59252264c4e88f6713820f144e44f67a05e274c79989c89e23168c7434993925224f480187b51c6240cc81a867315163c447ec899305c63d9a81ad003204a3bac4c9c993078a2a52819d03120063bac817893ea06319cc49a4eeb8f6e2ffc2738eeaa05f1bb4601502d85be3d12815c67314f1409e35b9026a053142437682fb0d7e386471684e30bea18041e04f3389ce128c28987b717fe3cca802c68f1dfe3b9c80286b913c93c061798f00a04f0b6c7c7502585fe3d9e3768f669e6719cc775c5d31dd510962128f32a047406c5504e23881e0d3c7118510a0430b2413b8226a03f182c37484dd07f60ffc1bb84469f2315a478a8f910bb538b628486bf1c5a0b3a80ec5d30d91406e09e8938878b13bc251851308923ba433987b717fe1ed428184ef020e1adc3d583c50d8d406616f810f202f13e4090501585223802809cf2f0d02096c16650118e4e11aa807c40f12ed3fd62588ff49d0f0a74743500d89c20482805c34514f940260a9900783aa074c0bb50058bfe1402801c4e70e11400670086cf9d061c22243c485090e1b3a13ec27d0d513ad606a8eb49fff0b643944eb99d721b22612c4b3084630927fec23911c13fe67188e531ff1399e1778735099230f2710c0d701e2399c39684c91ca638827fdc2d70e513a7e06580cf0041201e34782ef06523a7c3bc84c9100d3fe61778e0f9dfe13247684da79b9a147c6dd4d8b85ce03547ec8e0f04dd35d66d3851f1b3d04a67188e530252132477f4d5f89560a5c3564d4f879a35d2578c59f0b4239e215ac603062208b2159c6930d1e2bc2158caa50ce62a72085c10b1abe362c1598dac8217042c6ac82af1a9d042e15a82b11b11006e00d84550215037610682090dd102fe06e80be8ecf0bbc1748a1e8d5f0c2c3b38eab1e55019e209840713110196032800100cd1aa6354846d0d5d3cce3028f28853f)))) (q (q (ReplayFast.packedGroup 6 0x1b2435886e90bce07cc31341cfa036128c82590670f6a38c478b813d1252128c82587b51c6203548338107024a021c7ec82e30ee204f484781cf0ce619a4251904b0f720a7639887c3122224d439c8463125d073e35b829d047a05c413d8225049e073c16d82baa11f128c82584e90f6e2ffc35b85cf0d8d419e09e892a9e530ed420d8f289f5b3e4c113434185fa0d0270ac60b10ad181e7d686068777107c1da837d0a0e0ddc1dd8e890bb20d6c70a4e898a9238a474446e389f6419a22fc4fb08b6117c1a680c10dc60f7a79ec0c11e79423618880dd0505422e7f688a0a113270c14c8a58a10f00a42ac8bf29c1f05c470749d9851a0a5c4ec4f1d8d423c72230c03f08c141de80180f093cf41dc4f3508585ae420e11b8326a1031f5c193507f882a145a367cf871c0212fc36747778eee1d52798cf310f0141f601e8e34a0f70a5414b89b0a0f3061c7dc50778f6a394c3b789d2859305540a982c8a0eb00f42b850399c1240e439e47bf813a1efa089c6b709da16745ff845b0d8e0d342e383e0812f141c1da8fad06fa38a427180970225169e2b285a6872b0dcc2018394a0e715ac2b48e6aa0e315ac2ee479189560a443498790a0df3dbc36645358a6a17723e3c4e90946048c0a685cd082614443e387b6a0db15042ee506b86ca0f7a834c43120cf0d641ef4c3f89d230fa800c6490df53dc627490009e3f2c0c7718b3e89d712747b841d18ce613aa0b4c16903a11f8e1f689fc8cf73c7c1ef45298a521f8a196c67b065a165a4eec2e7020e38247ec89dca0cb05c415a506389da41863398e5c9c87416c251904b0f821e0c3dc87c30f6a1da47188693051a0bac06d876d0fe6382413a86ad065204ac3358103009215e40c4825784ae390c0b544878d420c44243503981aa40e282fc4851c79416e251904b0f821e0c3db8bff0f6a1dc4274810705ce0b6482d4ae38d7e412256fcae307a22b7c82ec4150ffd3dfe0608f7ea0b71adc15c832703be1b32827c233046e2482760cec106551cfe39f8126877b0ef43008429099e13441fb84910dc13ff635886cc9e43100c7904fa39cc23e8a472cffd11ca05c4350831105053fe625182ef0d1e03547fc85ff0f6a413c3cf50598946412a82bc10f1ce941561ac84b6a0a71224271406986b212bc3f28069074941461ac83d11df2222a7bcc4ed1cb93bb65628e050f6a38c47bc82d506163dca72dc9d1052e3e1a580c2970e51222e1b08eed1d3d1db634980db0ed91cde35f831905d62bdc444888b15f61abc27b84850d161a6c34f8e6b0e6e0d8c5808e5b0a92175c2e2c3b703aa17123b6c2710eda39a43ac90508fe73ce43f587f31c6239a4828ce09209f12fc289504d89ba134479783630ad20f72825c4e90a253e062518f80a093180c7d150478efa1f0c3545045838616aa3efc7df0fe93c362378f0ca08713bc36684c5079d410611c832a89d71044275503f93a23994549503d851a40ee14b89bea0731a4c1758eeaa06f0a3414b89dc9ef32a4c78b8f789d5309e475450358ce624f2819c4a3051a3dda708c2e705d629ca343ce110d0d3df61a7903281e33df409d80f08f4b0b6449544eb89d60d3c2c587a4a0671274275845aa05b36542714f8f8d420c1c7954f7d9efa24da1b3c56b06cd1e9625387a49efb04dc0784db5869e36d2796c2ef0d1e399c192846f1e5a1df27b3c4ef05ba3e3a1d9c4ef1cb9074e09b893681e30ecc0e980f09d7316cc38d45218966108c2904e2f8d420c447be47a588b61e942ce85ad0fda38ba2c6c58d0d51365635f8e2d059e0f062e183c08c0f38a427143819c623822005c7af005e002a13cc2ef1dcd074e06380e5827e238a063cf671e92031c13c902d09ea3d7409f829707860394152830b070217846ca82eb12510396816813f0d7e0f0c35083070dd2181c3058eb903a6039275cc297127a08dc8188eb883a712cc08784f50a0a113c7c684e30782007408d81d2a05b13d47ae902c9aeb162c76142799e9240cc13c82a50c1e0a5c1e185e1070235d42088bd9827e24ba1c0c3c31bfd09e68198f67018e3d2435f83070d421ba4601860f052e043c27a85050786178409f86070c161824221897f0ba235d45ec851d09c60f0400a808107020b4c13c8496a0673d9c063902d205f1bac7acc30b1eb13a062568e80a05b04fc49c4eb985ba174c75c832a8fcb0d243f25029923a19cc49241d3889e043c27a85051c7e3f742968c3906be1524797866109c60b4c0e983c0818f031c7a4501d85ba4072063c13f127a24fc40d80c6a033171c36447c78f322ffc3e35011852229d2072c4f5021e1afc282844f09c60d2c1b082d109661a8418380e50dd238b416785bf07813c2e7858a9a984b1a3c733436f88460ddc259836f1849403637e870e9ecf3d9c8045005852e03548025009827e24f2802c69305d63bac3be83289f471a8418886e88c57162c3154f5f8d420c447af4e8b852e12ac34782ef1d153df63758f5e9ecf3d2409f8ed9852e3ffc495451b848210a43028652877b1bac30084290a361482072c6a109ea141476c8377084603943ed85211c4a0ef427186df07ed3d7637587849e9304fc4964f4785b62a1279cc693051a1aaa799c4ef204d3bae14b87c30e621dac7618e0b1fbe09bc13882750cb602ec7754f11829201141294eeb84ae) (q (ReplayFast.packedGroup 6 0x1ed43dc8e310ed21f0c78b8e09025609d43568103009208cc2bc825682df002c494813702de03044df82f9150105be0058929026e022453a903b054a143453e816f0df61a0c1598da882df128c1e883e508ae13ec3dc87c1078a1e0c1d783eb021e05ba1f5c9bf052e08dc19543e5a09641fc57943d381aa3f7a1e2c7c10f060b9c84243af8946275414b8ade87331adc274904b06671d8c36642b3a0562a02044c00b01120acc09b89d11386390c4df42b38016128c2868123028a0acc5528a81051a0d1417590330fe61db4334824f15b63fd477642b382260a3e7218928829b29d478b8a848227002c49640898016143409180e9028a02243498a8101121a4c0a682f90182044c7678a728227128c82587b70d2610dc15981128113053421b860f09f6128c0448e99154a2a0417590330d9e0b54060828f0242381426f83d320d22b12044c0d50786128c281904b01121ed43dc87c30e620ccc76783899c8629ca199d01114ea2a7419983c482272bac56e867302250ace1e884a320961ee439887930f861edc5ff87b51c6213a43498473086e035427d82b315ce2b7439c81070d6e0a7c5318125075e092c0438e9301721f9c2e3805b15d21b1c2048398851f03a43da87b91c621cc41c48f3d051d0f4e074903701aa128c08083890e7a38c43e187310f6a1ab4079851707223fec58743899c12277457242bb818205be16a8120829b10dc7f6816f0d261a2c0a6850d0d5e2a0a0b7c60f021e0ab427d84a3071205bc15d8e991502030409082d51eee2a920b7c0d509f60f0c281816f0112030409082d5153a40cc53c4389829a043c06a84fb09460e2474c827307a6144c28b84bf09720f9416a83eb20662224579829d08122be21f5c8a516620a742048b4287cb0354139810f09f6140c09080c11c023e1c396870b05c638c43d487f505920494356829d07d60e1c5b043d381aa043c1c48e9904e6115c27d83c30946143428187b50f721f043e187310f061aac14786690182048416a83c520662b6c192873715e50e2607482a501aa13ec251850320961ed43dc87c30e620be4060812107a20b541e29033052e357c137838914ed0f1607482a520222a5c35680f307130e441c48bcd0f510be6251904b0f721cc406a8f711fbe404215dc4a3051e1cc43dc85131c0a12fc5a3903915f50a3e06a8fdf1c020a44577416f81aa128c28180891ee20a5c1488aea829b3fe41a28a74811705d4113400b827a04e44718139001604f4045850d0632048c307814d1261022e045813d02de0aea12cc5a30745072616481710392096413d416f827a04e4005808b051e0be416f810f09f60354771868f0a1a0c64091860f029a128c28184c320961acc04487b51c6203d472986d50bce24d443f882104860a7449983c507a224bc0b783730812244426380871c1d0f16410810f0946030406580cf1ee20a1c14c81c912210e161da8f628113128c82587b90f861edc2ce87b50ce61a9c355829901110a762278507076a107c1be860681170a7409c808b13a50d062838eb08117002c09c86ed01163d6c25189d120961ed471889c11e2e26fa17fc1f70d910a7609e893f0116002c09e86ed1eb624f44958107187e0bc4494408ba04a002e09c808b139a022c005829d20162b5214ec50d02720c64091808b029a002c09e82ff0de22b5434787d30946412c3dc87c312b2260c16f834112420a6435586690ce60a7217fc08b027a267a17dc3b508361b8a045c08b0272112a045c00b027a143426186f105f613a449f868f0fa624ac16f83410116244217dc93f05770d14494428f81aa3b8c495427387a2118c0608f98847b128c2c5907f082a1ee47bf87fe839f28541e289e482e713ec26f83e4811313a425184491d4e3ba43d480330aa215dc1c2859706a6011e3c487cc801704f409c88e30986002c09c813d063214340918173039e022409e84c302e6128c82587b90f8608f409e800b098605cc06a84a320961ee439887c30f6a1da427482df05f63dcc1278673008e13e449486930522214c74684af125d073e49c84a320961ee43e182df05f63dcc12781cf047b382c49441cf8946412c3dc87310f861ed43b484e90cd219cc0238463125e35d44944047928e073c14780471239073e06a89470d260a4414782731d863bdc48e81650b0a016c11e81cc82e7128c261904b0f6e16743dc84e900160bec16f8139027a0c64286812318060cf40b9808909460b7c17d84e920961ee43db859d02e61eec3ee81cf057624c20e7c6bf1e3a179c350810f05a214243348673126a2084498844f09f2104c2e68e2d0c4a162c497888b1c7d05ce3e181cf12723cfc27d86bf0d42043c1688821122205cc82b80c11d4e24d42278e2d1d3d073e27d86a10d7e043c16886690ce624d4410829d089e05cc7168e9f0241002e09c813d11c6002c261408b85323b1a005c139027a0c642868123039e002c044c14d1305002e0e784a320961ed4718813d12563c5c49484a320961ed471880d5020e04947ec82e309d21edc5ff86b70f3204f435082ff0cd619c404384e90a1a24c440f881b0826002c80f89328017173435b81070a06022404583b107de0a7c1e983cf0bda17ac226800a85ff04f436385cd12610aee17f86a10b9a104c251904b0f761f743db8bff09d20c6428687c70d8e) (ReplayFast.packedGroup 6 0x190c045412988a23d82093c1e71a99022e0458e78822713a436640e1852a163206fc0df127d02fe02c80bf026e037c09b893e81bf128c34782ef1d2224f205fc05900161434091814501be1be4070812713a6044c3e087830f721cc43e187b51c62049c27d80d5052e02fc5f683d3018204a40e78b1f165219cc7094129852e043c09082d5065608dc56a41138946412c7028128817f035409387b50f6e38c45f680bf022610c458840bf8f721cc41e980c10f821e0c3da8e530f6e0a5c09384fb021e048416a832b050210c405f8ada824f128c7fc868f05de3a440948a111c0a049c74e87b481c307244e981c901be016427d84a3052e09cc82585171716103411e8b7905f60382139c0590392037c27d87b90e620f4c06083d104e50a0611b8b6484e71cc41e980c1052e128c557905d15a9072606f81230a1a002c0a2805909463fe434782ef1d22284409386db101e39a428b907f081a038417d89fc824f179c2f782b313f9037e02c84a301be412c7028127025328147fc8b7e824f128c06f904b00b2049c17f8a1516560a5c7fd41278946037c28b904b0246143400581451fda10dc02c808909f6043c09388db142a0a7406a829716f21024070835907a20d8437182731df23a7c3ed84d50d160dea093c4fb024614340058145021e1bd425180df0a2e412c7f680591ff20a7c204828101c1037e06f87c10f061ee439887b51ca61edc091850d0016051421b805901121bd408980bf024e2b6c7298ff90d1e0bbc09486db010e179c1c289fd08123c12089ce53039e09e408981c91d9e2c7a093c00b09f60164091850d028a10dc09386f501be1f043c187b90e621ed472987b71fda043c16880bf15b6394c7fc868f05de04a441c86db07761f8a05fc10f17fe13ec0e4829707a6030409086831d520b5405f8cb685a3143400586f51ca601643418def1d520bfc56d41c984f2044c50340df8f6a048c286800b028a3fb402c84fb0dea072406f81cf021e0a040708409053e3fe446d829d16f10a7e41c829d13f90a0639283d108c60d8471082ab0ae2046c6c98c9103f2343206fc1c90f6a394c091850d001605147f680590112128c27482790502037c204829f13ce3b3c54a429f89f6043c441829d157d0a063dc87310f861edc5ff8fed086e1c941e884630dc6030408d81170cd2413426a83d320f6397435589c105a21a2c82841c98a1a002c37a87c10f061ee439887b501ea38c409181451fda10dc02c84fb0392049c14081cf021e0a7c16a82ff11b6285414e80d5052e09bc5bc832b00b60dcc78c84c685ff3fe44e8429f8e62048406083d313a1073e7298e31039e03547fc8bed16550a06091850d0016051421b8cab17b6113c3db8bff00b213ec274828105aa046c08c829f09ba0bfc1f08ded06c60d945c781fd1a450bfe22785c707b63b14364429f89f63a4c27185c71ff90a0621b82dd1b7d072621b8725055641ec6d0412781be03865b38ff913e5037e3da8e5304f22aba05fc2ff0655016600584a300b2412c55240598392038409b87b90f861ed4718808909f6002c1968059150a2a9414f8a9c80b31a8428480df09f6113c7fa84b1096e03347f1836306ca19a461c84c1092e3cbc2a28661017e04047128059024e0a0205fc6a10a12037c27180bf07720ed4010894f1fe201640838483024f0a1414382e31e1a049a196c00b065a0726044800b0a1a056c005810f01c204dc3db8bff0b3a13ec0e482b1070e002c15884a301822dec54e438782420b545538aa509d214920e4c10f09f63fd4066866902420b540e48aa4865b1ed472982c88653114c34242c9954e3c0454241c989d214944b640e181c204960058aa481c3048c286800b028a1ee439887c30f6a38c404484fb03920b241568107053e2a9c4e18a9d0d4203547ec812505c6021c24384dd0d7641a454b873914b208fc832817115420384143823c85930724286800b01122a9c164860f0df60cb2164c00b024614340a281c9154e1edc04483af086e0ca4091850d0016051404481c9154e0ebc21b908b070e046c08b8a8518061afc18382c91e3a18bc16685fb0bea0f8412d83630a910ebe75d8b06870f13a43db8bff0a1a121c35884dd070e3a4a0e4c4e90246143400581450f6a394c04484a30da21a3c74886b30dea0b8c36a85e705663c2c3db8bff1542072421b824505621fa432a41c989f6422c55083af0236045c06784370f721f0c3db8bff048a195432b85c70b0a1b343568f47050e072484443af8f721f0c3db8bff086e0e1c32786550b0a092c84486ac870f13ec2e386cd05aa3d147a3432d98062a12194c11315390a7e35b84e90f6e2ffc3da84490ce63ba414f86c7069a39b2159c09d084205be1da83fa822713945ff859d094619cc774845f069a0b5480c83e0811302240b781131c86095c569411382de002c1598113026e0ca47028a9d0566128c005816f022604dc1948517081a41fc8258b3105f62a6a194c7b90f861cc4194832d0562382c4e1432d89460cb4060901513850cb61e88a968653162c76189c2856702240058aa084af0a3425180db05d61f6411b83288207128c3f9828d05d61db432d80db0fb20ca472186930a06040c2898e050a2e12fc25c8e090e7a1f0c3b5847f0d5a09d41c3854f0aee06241964103851a0bac194869301b6))) (q (ReplayFast.packedGroup 6 0x161e7a686e88aef0a5c750427b85de09ec76645458bb21522292c4f10fe2307a287c3431e851426228845309ae136436b450791da247402e897286db15941b64503878e0e341a944d58c260fb420b44c79f8a2fca007c015001e01ba153c2a719da07fc0f48c508987196c12a44b98aa62fca225c26b089512c60bf8bf28713038c1c4849789c204b2241c28b06c90d661458f8280d310c41b083d106b23be406580691d3d11fe07180a308f704240964473986a0e3c6db445f8ebe0192226c75b1d01112e3818e451f82149c12a44498946162c287874b0d4d1086021841b804a0182112c55102920d4c3c4874c83e307c4112439788de11ec1cb43f5830a3f0a1f9c5c103ad0fbe285810902510fae2518516870f03d4729838687cb19cc74543c589560a5c35541f183e20f140f681ef19350f160f88c8503f23e9a0f8c1fb03fa07c463d4225878a089462981ff1f4d08960fa8224878b340463081f31a290eee18c903d1c050ca62278328875f01d415243898d421ba21c3c3f507e611e478443858f6a394c3b787b90d1e035c1768eea86fb00942a683cd06f70e3c1a9436585ca3a921a2c34505e60b9c5a24345960a0bbc58d432d961a17bc583430790123f6217fc69d0ccd0926251824885f70a4442942f989d2161a17ac4ef11010b4683883de8593002c54842bb9e261b9a15ac1071ca638c435c8fe081f3036c07c40bf817e002c159c13712750a7e09b8934853b191c31d83e0851f0c2c79542818e6a0c942648f6d0ef509ee7188e530db21b6c2648cd684af0bbc3bc87810fb2394c7348f8508ed08960fb8c56838f0af4141417784b605da06fc6b30d99032622a845304c102fe05f80df0016273c27d810f0192002c0e341cf85ba420a0e3c6bf063214342438a7e817f02fc0a6c00b15ad02fe28680bf01be0c6409181450016071c4e740c981920aec0a641c7801613a438487b51ca62b6456882ef0d661b642f385ef05662af20a6c4a505160bac36740bf81be002c05f86bf0632412456b89cf1c0629fc25282dd1eed0496734904a817f002c4e781230a1a037c18c8145048a10dc08784fb001602fa064c4a505163dda05fc4a501aa0c64286887515b2032437a8ad7017e0bbc359830320962af46eb87b51c62394c09583ed0db1047673487590e1212fc768410580162a8a081c4a501aa0bd434c81050bfe12fc3cf40f98d321e7a06fc0df001604f455140c995b22b5c4e780c914fd03be33786770f5d037e005893a819b035409540bf8c0a033405f40cf894a412a066c4dd083e1a241be83491c5217641ee85650ca5032627484a5020902fe28383b5083e414c3444093a022270a045c4e51561022614b89c680b30a5c4e9400b80b202240608093001602fc06484a30116398c289408b81160a0205fc0930249002e0498089018201640058aa5017e032609b893c817f040c4e8850d01aa3fe47ef87310f72400c57b815b16e5024e04480c1094613a482587b70b3a3a9c04980bf20b60a040668a8a817f024c02c800b1532128c82587b717fe13a48138a84812713a425180890182412c3db859d1d4e1ee439887b51ca6045c08d811d00b2002c28680931c8609e41e980bf137e27244e9844f019d02fe04480931c8613a425180c120961edc2ce8ea70f6a394c005850d019a29e40648279158d024e044800b012602fc09b89c2819f142435f8c03060e3c7427186fb0c02365205fc00b011213a425180c120961edc2ce8ea70a1a048c0a280cd1539024e27484a30182412c3db859d1d4e1ee4398800b0a1a048c07480d51ee20514077828700b60be4844885f10c22a7406580cf060608fc0b88093038e09ec0e6822504b6159c803408980b2128c06f8137017e03e40a6808913f22794273808b0a25022655c808920ed053606f80f9026e274405f810301f2002c286814d0d7e121c540414d817e3fe456d80f9817e016400580f90946412c82d814d0946412c3db8bff20b614340e784870d623d9c54441cfa0b60e220a6c7b51ca609e454a40f98946412c3dc87c3017e390c06f813700b2002c28680f90d7e1abc24384850d161a6c81d86ab098240aa07cc4a320961ed472982791576128c82587b51ca609e43db8bff01f23aa480e40f98946412c3db8bff0f3213e480e866908d638fc1a68aaf05ba174c2079042817f002c552800b00b2128c05f80df026e1ed471887b90f8603e40a68e530592143424384e109a2073a0a6c50d02b6043c27484a3017e1edc5ff8a99029a405c1588256829b0b542e9814d0d99095e2e986c7029b1acc55340f9894614344e1814d202203e435784850d161a6c26082b10d5503e607c8a748207095c08141c98cd23fd415840df801624f406f892d0a1a416c14786a10d5e24aa06fc0df125903e61a28aa6817f412c28984e71679022e15680898f6a38c481f405981f204dc04480bf00b2002c0e480c10d42128c28686af090e022c08382e720b6396a045c4dd09f6128c140904b13ca225c14b8e05163a022c593823d20d22c3a045c4dd06221a847f682451d26176473c808b02ea3e4c15a42818f721cc41e989c084e70a5c11e41cf85c2048207cc089024614340058145017e0724064c0c901f20c443438486839314340058089017e1a8435782e10a1a121c2708e748117180c7af83110bb2) (q (ReplayFast.packedGroup 6 0x1dbe6428d4b03ce35c23b2c72720ea39aa194c56906511d8e1498a5e8cdb113c33646dd89c22cda36bc4fb0cf51ac63588ca51bb60f2c6ef46cd871a1d8a358c6b11bda0f2465a46b1878e0f3465546638f861cc439c4587945614962708aca89ab323464783c719150b1e4e389a701e2273a162c2c7058912ee25d838d0f161e8426a450382223d0227fc6731ef90d561c7835484af0bbc12b422580560892234cae308d1132e25685248977155c2814069907201a200fc4e710a5007600f801c849304ec12443c19fca01aa040c0810781124e697806a88eb3b54035446986223bea21cc3032041007600e8e40885f128483f43efa0f642221d8c10709d20b6484042ff82ea0a0a15dc6c105fd018e075806282531c1423440a3862a182c05182bb09261b742c3406b80d604f4410406b885e01ac44f813f104901ae217886f027604fc03581290d7e215c1d88d3f105e204414b83ef10620b74796442f8762002c69f43ef926a19cc41743b1908204c441042a787de22ba0b9c4a11e4203d4153406b90ba34fc0b9800b076201ac09e882a87e3231c33988d687df19cc45b43b1828201aa0b9c841026601ae1d8806b1a7e05cc43083ef07e22124098882a87e3337c09a881887df0d1c1a480f107de12cc66f8829085e04ec1d287cf10210fbe415883911750ec61f783b1105d0fbe69f800b026221021d8cd3f10c205cc00582d90d6e0d1c3b286690ce609644238131126901ae433886102e634fc03583b1068e20bc35b82d90eca19a4339825912690ec67f681310016211425184e70cc61edc5ff884f20c221fc423406b82e60ec40b9813b00d620aa1d8c86f049304fc1244259895e3a6a124c34700260d2400c84b304b210e44404179909203c445d417390f2150c298817910c205cc37d83b10cfe3acc1248c0711a6302c46242498a8614c40bc886710c205cc37d83b107de19fc7598249116e162c33c8df68493219c430817302f20ec41f7840d049213a428887b717fe19e472e43ef9166235446788d7118e10247a98673100e1eda1d8c87110ce0ec446888b511b2103455686b705b213a43db8bff05ea1b3445f85c709ee38321d8c4f907623f8c41b43b189f20a5c437823d10c50e2606b8790845f1adc27f83b1099505e60bc886082e721840b98179827e04d409d8811105a20bc767881882e7218c437817310ce128433187b509ce0ec4430882102f208bc098884c845f11d446c41798262128433187b51ca61dbc07a8f210bce3fbc04387c10f061384428884f0eb221641c4884082e72194433886110de2224204817902e508ae18886a104821b5a0bcc2d7055a14fc00f81d710ce102425085170f821e0c1f78179046208bc1938f5f05ca208a0bcc8670c06007c00c822b02f202921f7c2d705c60c44192882d051a208a117c64d0c86207a0bcc6030a72006418a83ef071208ac117824102f10fbe27d83ef0d62102425085170f6e2ffc3da80f5010e0fc425d882f0d9a171c7064173855a1bd416b82e10a7e007c0eb84fb068e11445eb8d5d1b7e3ad40b98c9f0c8a07746b948899fda2192440c06f074921fe2578f8c90d319cc44e438986260e2242bc4ad1f1909661a38349096610e412c48538936388a41cc347069613ec66e42a78f6a198a0abc157054d207e1a3834b09f60f72407c2932081202e35f81298a0a13d4087812890130a5c34784ea8fdb13ac33987ed100f2ffc7bc47ff85da3e7a3f9cc5518d6079464747e985ce2ca23e3c54f071e1f1a3afc75f0ef91f9e06083d2877b1bac1de47e38d4242323edc2b51d99132e2658f948293393c0a447d98626215a1bdc02b06f5034602e8eca806f00dc06847cf80b6362a1acce8306b118ce0248e33011a1c8c3a945df8b6e18cc2ef465981d6009c031414b829601f402186588f9b063c2bc838f0056155c11281490ba23ec23e3c0330f9d112e05d844a8f7700e471a47af830615e40248fb2800b18fc00247a9807230823cfc03b1e691e5601283c906f51e262cc8f9b00c51db638181488ed71a944e74763879225ba2f1c52d0bc51d7e3498eea88d3057c2344365893a19cc1b287951e710bee06b82fa8eb7202c39d86b908ee2fb236dc2ef0db51d6614683648e7b1274339868f1db50aee7cb82ba8e6f13cc20e83de8e6b035414b88068e4b041c61f437b8aa20dea384c1110d7e0c3416746ed989637d41c78de08dd335841c78c1689c3002c0784493862a028c37484dd09c20ffc249812c8dc713b43398be48db71acc16e87191dfd1b5e0b890650c063eb2076c0ed0a251b561468e7a8d9f28c416c8a1e846b413c48a823512cd1a9e3338a308d0f23fc342c0f112c519e643488788cef230c44c4671871e38ea29ac52b0a6914f629e8ef08cdf24ec81a893485630ac455146678ce628a232dc65b1c0e36e43088dba8cb736f46e1861d1b91130e6c98d1902fe34ea1abc1b91c8d0a6e14d83570985011e013854f071e11641aa80470b31193e0da815c88931a3c2244627894a3a42312c4130a29181e09288028c03128c77a45fb9e620c9a294c5290cf117d6777854882df10740b745ed8d721702241c4e9094a3cc4241422184420c122f5cf170d6e0b647188e7088db128c72a876e84af1de412b87d71ca611b474a447f861e11fa2e0c28b1cf5163634782971879) (ReplayFast.packedGroup 6 0x3ce76080f283670c3428141af8aae00bc1a941ab835626d44d989bc835706ac531829114d106ae14589b314c906763bb870e8317078c0f38ba682db14ac7e94161831e05260128f10828f13dc1a041438ace06e42d4412d80d6091c30640ff89320cdc50189ff0936127c50540958d761af4730809481fb05440a9822681f715942b18e6a81df004403940dd8ec2384450f40c9895a0cda04cc2d10bc1020e07180990259011e0fb8bce806f06247da40278aea153c0ce86a504b9001e2bd872a8003009c0008ba5000e2eac5c9856d008d009e0008ba5004e00e45c7402780022e940138bb1006e018e0de8e46806f2ef40008ba50912120471383a900c60ca47438bc3006e2e8a031cb93000e2eac023c1f7177d00de5c68001174a009c5d88e2717720e3c0038bab033e113c22c87c714d61e1c0d280c8804f00045d28e27171a00dc5de8027050e046c5d180eb0902123407f848917720ea41c789c4806f2e340008ba5004e046c5d18b93006e06a40008e47174900de5d48045004a001c5d5819b050e009c075805f0e1a00dc2258bae806f114c22a848b091a098c0e38260804f009c5c94035837a0582013c007175607cc5d9400780022e940038705006a2e340008ba5000e3e2c5d1802702f6068c0da81b917522ec45de80450af200dc5dc838f00c61c34381816d04ce09ac1288bae806f00047138ba4800f00d40008ba51786001c01b81b503722ec45de86a5150e2ef45c6848909022ee41d4838f155500de000907d1749001e0008ba5000e2ec401b8bbd0ace193a01bcba300022e940038bb1036a057c5dc8459006e113c14f40378912120401a858507522e345dc838f09ae113c2668507016e2e4c5dd83df07922d5a003c035171a2e8c0138001174a113c2468481050e03ac07f800702f6068c0dc8ba9177a01142bc854f0d4a011c5dc855b07061e22003c035171a03ac0008ba5029e136426b844f0912122c0af8bb908b226ec0c581a117522ef42b3820b0b02083406e800717820ffc5038a010bde27ea01ac0011eca2e92018c553030615e42cb40078c7e18d428440018912120412a81b3178a0994018817b00022e340cc8181177a2ea432485ab0b02093421d85a707490006003803102f62f140d981af0aba09540008bb1028e02c412686430c9219345de8225030603f40778ba90076020a018c001176200d40148031171a00dc5d1403584ca2f140d9825500022ec407d8bbd028600d412681c103562e340a48ba8806b2f1412a86430069050e09f826481f713642298451091212040e186490b5614ec379824d0876050c15480b11f4615941d2408388a211540a880510042136c26b806f0152020a01bc44f08aa03ec01b426584ca00d2077cbb906862efc5de84d7089e1224266848117760e8c1ee838b078e2d741a98b570b961e34077426584aa06cc5e286430df508962bc8575175208345e04223871e08920d9c25500020cec5d841af806a09540d78bc3006a113c29e4149829212e2064c76d175100060008bab019207b45d94001900e03245d98001175208245db831b09b61364167848d041604b45d0848909ae08341ff8bc1091603742298455036609940b8822304d2286451f8a45032e17bc5de8bc50c92290a134c34505e60fb45dd80b712d9088e582832d048a253a0d9cbb706360a1c245848d175e09fc157826915b906be3218bc4819309540648b8d02362e8c0008ba9050e113c0d680b1066a06bc5de81970d062ef471c8bc2835f06b4106815109b61364227848d0b023eac0d9820b1f9a1f8c5dc85090412158c5db812d1786116454e8a2905de2b1a064c11b174600045d48287091a120402d819501d603fc4d880c9044606bc12acbab03de2e4a111cbc30ed62ef2064c329006b2e4c0fe8bbe800305fc22780c90e8e1c4c000855f0aba154c5dc8bc3177a3eac5c98b8d005a0114030805f070603ac2308ba28003000401a820f044609ac5d7800108a6099c22a8265057a09545d940358002088c1358baf08a6099c22a8265057a2ecc01a825583da2eaa01ac17f019209545dc80351742131c5e082110001088e06487430e0600040bf872b02ce15ec0248bc104462e8212acb9304aa07e45d9425585061d243d9800102fe113c12a8369171a3eac1ce8ef3177a3c8c1ec857917862efc35285950c22187c5e0821117550da6022841702362e8a12acb93005a05fc12a8283807600fc5c68ba3008a105a12acbbb0e921ecc3a3871309ae113c2668255177a15e414183830cf60da2141c5970b32183c30e86170d4a2efc5e08bc30ad2045212ac44f1f560db45c68383008a0182064c0c9089e0952000c44f000209562ac855d0aa62efc5e18bbd172607bc5d5863f0a790006000874d0e8a03262588007805a2e4a000cbb704da05fc22780071c8a1d0c0008ee102da2ef429184b1006a00a45dc8fab171900060bf844f0002011425884b9171a157c5de8fab1771001e5db826d02fe1cac5db826d02fe149c0648baf04aa001c0b340c989160a1c246816505060322403c33f1789105e0c0802901d63f5425842cb86a60b2c20b47778dfa021225dc3c7097517ce2bd8fbd0eee17ca3e7c04907da1e867de87530e46023a3c8c38d079224642d1896e8edf076c64d41e98ede1e4463481e918f51e460ff81eb1a85))))) (q (q (q (ReplayFast.packedGroup 6 0xc443f742b995920ae459182e70e5236bc145831115fd0ae607882b916410b9658989f505ce1ca46d7828b06222bd215cc2f51ede399215ac095056a04fc52042b5812a04fc069cb3701e22d2204ac007056a034c5168145144a0ae451882e30b9a373440c88fd102a0b9447d86a1012a3e442b58dd11fce19ba15cca25121a0ae43bd8bff05ea23f215cc32512160a5c46f40d3857203c4069831705ce2a3a18bca8f1b5e2734394828b062d034e15c893d01a60b9c4ad40d392b6041c17a87fb100a38c43c18e091fb22fb4192832701a60a1c4724317862229f215cc2b905ce254a15ccdaf12a623a4394828b0622251215ac8ff028a2a640788b4b09ea0ad45a882e317a20ae418b8b0905e23854576431792fe110c6df42b98a422c242778107045e2d0215acb511b5e2c247ca87fb1c623f6478b831113ad001e2c3813f000d037e6e683671b6d001e3048587000e037c327867a83bf0ba447e40df800e23fc30680f112da0bcc584400783be001c18b82b901be2dc45098b8b16523f644c984ef20dd037e55a80f1164a0ad43fd80df15a50c5e59c8b4f160e290c25c8b4c800f36bc18b826703be37342938d730b3e23fc11c83e71206243448788171026240446f88f701be1acc20884a902e21fec4018d3b1ca61e5c28086d908f21a5434b86190bd2001c1c9874d06a21eb22cfc5f90b3e261c4d2895f11ea0bd47b78fd88b3f24c4078893d01be1fec15a895a87cf13d4259859f17ae1b146e883e70cdd17e630a8b3f161a27c45a985f91fb1185630a80f10c561fec5a880df89de037a315c2b5129d185659e8b0313d61f4c59d43e787ce045c19b41df83be18ac31941df8a4e35cc6d7861503be290c15cca5514a626b44c9858d14a1077e6b9896703be2dc40788b8883bf077c58a85d3164d077e08386b90aaa1dcc0ef82b88c2b18546e7821d03be3572293c5270bc2373233dc8fd05d2243a327c2ef1f95149e29386331b5e080c31acd5d03d6327a319c6350c661fa45a74527846214dc2e885cf0a4d18ae31589030b9a2432315c60d0b9a18ac56d460d8c1a2cfc1738b188c6b290c52a82e9147518ce17782f3160d149e55d8b170a4e2922315c2f305de2c2a306c2ef05e62c0a304c1410b0d17e67b78f94897313bc15a84b88b9317245c085d116d9161e2c38ab28beb03c450545e38a5e19f22e5cc891a0a07f46c745c98b9e174c5b542ff8d460bfa2a5c54b1422174c4fb454b8b9e17444fc45378a6e173c2e88b3c8a6f2d342e98b38889b345c64e81e31ab50cf6160854a86631acc740844d0cd214dc400432f86620cbc19e43319b260cc46c645c5922a01744b0433d867a36ba2e0c0d7052e1d7c19243878bde0e1a2d5c40b0c55038611c80e08b53411c19540e1852a1f7c07045a78fbe1aaa2cac8fd20c624321d8c2e7076116063538a2e86ff0ca41bf44bb86320e9221dc14f087506ae18c81aa86ab00ac25d41af8aa20d52094d07d0251030e1a480c282231afc0884083879a06ba00ec30f0105005600a801c8ae33b3c80240c781d2031a2b4c07d0c65158e2a987ae8abb15a42f1455585e61d6a2a7c297134d151614682971351129e3f283aa8927129c35541cb82e208fc0e542bd862a0252132c6b903ba0ae207dc2450c060c2c07e869b04ca124c35f84f7086e12342e2865301f63a5a061c5310a860af204ac095018514f6173873e89431284289453b8f06203a295ce290be90f9e227907307cd14a610d8dac8a4f0bbc3ed42bd857a0d2c7b5806a80cb166c7cd806481231c74048445585161152291c2051ab914263758e848a0f2bf41728b208a0736bc18f8d92892f1a8418988cc892b0a7c6b9430d8dce1b9424a849682230c3408882d289b7302482544d98c1601ac73044d781aa399a266c6fb0fb112e63fd80de859b137426f82cc89631a847a7430185e20c0224cc2e905b21142246c5d70a8912063a58f3888c30ffc0354387881a0e1a22ac2ed094a0c942e084bd1e61114e2f385c888a31acc2c684e9094a309c8258e910f6a1edc34a86971ca62ffc36c80df0aaa16c4294426384c626da225c44b08a2344c0ff8c5e88a307ec0fe8c98889732b469281f91b81020604084e285430a843b285710f9110ee0a981d8882f060c698440f881e3ea21fbcc351a3206646e343dd87961352076c4a501d909461288d510fe6078c68543c787de380a1d2c3ef139e1d8c551436d808a15e47ce4369857e3ed21a9c0ad0cad049e14f8d73024e321a141c34b05050d166a48c8303ce35ba1a0cd6b18fe079c6a243358dfe08ea196c1dd03e6355a0b0c38f02c10a7e14f8d5d03e631e2194c34906960fdc035431b86920d2c035842d1e050b466498c7d03da3162141c349050601aa167c2bf000d0af6302806b0bf10a7e0ee81db193d0a261448bc91732079c5d6428985122ed40f98b94851307740ed8b9c83d307a4144829f03ba1dba14fc2891ab207cc63a428983ea07dc0ef8c6c850710b41fc427f80721682135c1a91c8d09a608782ce84cb182434f828e84c726e41a789ba8337098c0ca819b19fd098e6b481911a11098627482f508263c9a12ec6bf05a5095627686b3052e1a3c3398ed709d5091e38c8ee6835706ac4d9824684a31fcc0f581fd19c9091e149828913b5089637d8e18838f041c17387d70649) (ReplayFast.packedGroup 6 0x340a003c04d00f6001c6df8c35009a35cc64f81f71b9a028c30780af8c7a18c46e380a91b9d028e64f804d1ae607dc6e68d031a660a7a003c0a3193e30d40268007026201ec1c683c9148e002c5ad40a3809a35cc64f8c35000e143403380a31b7e111c31e86310c1e371c6e7807b0153067c0ee8d5d004a0e3c2a88fbf06da1f4469d87130842085c66640a3993e1b3403dcdb70e4e340a039c1390826403a033cc9f009a35cc0fb8dcc809b327c033807b009a18fc32280771b8e36fc3cf81691b6d013603d8067193e001c2868dcd014636fc05a8639088201640db8039001a01cc029804d07fe133c26f80f70241028e6e680a30152333403c80af1b8e06ac0b4c38b02d1028e0518dcd015e371c4b7838b035502be0fe81bf1a3101ee0338c9f000e14340578dbf014601ea057c0b5088d01ee058813880cf327c033807b1b9a091405741698792050e2a88e3a815f30d43228dbf0c7e371c1c8896f079236dc39383f70482245a03dc60f186a001c286807b1b7e192c31c8dc71b9e050c1f48441015e333403c81ab0a9a0f3433841439b8e30d400381ab0b6215d42a68025079a0e3c1be88ab0f0e1e3428787b10faa1f442f885d50b2e164c34784e9034219ac7c0407b879606c4122896e80cf001c28680671b7e02dc2234067993e05a403b81431b8e30d400384010bfa0e4403d84130792019c4bb8db709f215ac3fc812109be02ac78a83fa80f70e440128b59010a185c38d8dcf0f161e546db856b1e2901de03d807900ed050e2b08fd11aba078c0b681431a3105a661a8c9f000e37340b4816b016e36fa0b5cdcd079605ac0d8c38d035736dc0fe87271a3105ae5ac85cf16b905a628684471b7e0f2c09cc983082a25ba051c3cb079237343cf8db680ef148c666405983fa3462018c26d1f75001e018813f0062001c087805900ee028c03a84f502423a1c68140759b9a01d46b940a3a05e04ec27a8785001a30d40878bd317ae08c412180a30c8a18fc1d685f71b7e04d46e38367072236dc09c8b6907ed04e61318a6d143629bc39a8a66814704ec27a8785001a30d40878dcd014604e469d82010c6904e60c08d1920fa0482051cc350c6a183c1008205040e34ec6668dcf0b623ef42f9874d07da1d146df864b1b8e1f346db815f014501de0a0824d046a35ca02cc00700b209046b9829f048235cc0ea80751b9a2da4681407583ee327a02cc031000e050402c85e10a6e373202cc135027601646b98075180617846e682370a962674132890880b304d40bd813b09ea043c1568bd317ae17846e680771b5e04e402c86bf205904e66d785e11b9a04d409d887b00b304e402c8d92827306d407ecd1901bf07f464f405981a60bbc02c8ad881a7153c5174075827601d2051d0871a3101de10782110412080c6668dcf1a7635742da8fbd00fa05a203ac319054a0eec6c940318b0e04c41788587000e01dc097813312ca028c5af82670c1e05ec0b88d3b00ea0e0c2d18dc70af21cac3aa87b30062165c68c85511c4e36da03ac44100ea36fa051c4bb0556364a03bc2f10b0e001c0998a9f061236bc7ac8a7b05da2b3a025c57d009605aa033c3cb0792037a003c007026a001c098800700ce01dc1878daf0266259456782e9151901de033800700ee028c4ab8949133617b447740a382662a7a03bc12f000d019e0338f5f000e042403380770c0604bc18a8ebd014612142488daf061a01ac099809f153e034c283824113b203f46c982bd15e2194432b856b08820fcc1d481b1044d01d64c08989080625d2033c007026a01d40338131000d01d603a8006812b10444c04075826601d454f812f08fe025409c8b2115fa17b45c2413993b20cba04ac9e11416283c4ec8ea080eb04240514067932a11146df80671301001e0038075012903e606a82971849025604a8139035608bc09f813b0c9e11e4258895b1346035408385010aaa1dcc07c426581aa03c414b8c25157508be09f813b0952035425c8968835704fc47f813f0276237c48588fd0aee243a09cc1391c5e025209cc095027e04ec09c81ab045e09944ad80f115c20bac2e0426593c603c44ef422f88f22c04394828b129506ae3428968827304fc47f81390356364c14b828b146d06ae09d82a4827304ec09f88ff135e151419740d383560a8a04ac095026e28ac15c80d306a2041c1c983e705ce035473285010e761dcc7af8b8501f3099464f4095812a28aa03ac14100ea28ac15c810702720bd45c282f30d7203e411740758282001c09c807506a20ae481282b506022bf215ac0f1056901d609c89ab149a409451a829100ea364a280c1070a7912e60788f1e89632c042708952895327ac07889ee88f323c407888e887cf0e4c5a48afd05161ca21c9cb010db90d462fa89f4865f0a946c94317934603c44c342fd841a34ea17ac4e116de2c4c2c489f4845f36bc17e8afc800f001c117813b145508be003813b026e02564c080f1132d001e0038095028204f44834007812a08bc00342f18bc217246e6422f828208bc172cb6d01e22e0a117c319204608bc15ccb1301e22c82117c13d17a2041c4c080f109de3e5411787fb1c623c5c5ba84b115f90ad657a82f105220cba13ec67304f9025615a8095027e28aa15ac2b5012a001c09f82e5057227845068a0905ce0bd46d787fb1c62)) (q (ReplayFast.packedGroup 6 0xbbc12388f280eb193432486430c6e08c437586ef00ee091403a81350356091409d813504620b540a1814902d205bc47889a11346242c4c2829301aa0bbc73f4149826a091411882d5052a0cac3be87310f8604ec0a489010e72237a0a4c29506561df439887791ca605220a1c1350276091416a8e1f028608c40b4c0031216268c177827b064e1de4718898d11e20fb40664143874e04ec0af8142829f16041e24149829223d406a826e82931c1c13c88f28123243c12a890c80eb1bbc52c864d0dde1bac31b86430c9201dc12281690a3a25a400182d5026a04ec0a4816f00ea31145f383cb12c501d627a809100ea050a0a4c13b05aa053c0af812907c202440a48c4707da2fba0b4c245074e057c4b4814f8276050a0a4c9ed147e031c59a414385560fbc5fc8c2b03fa2f8a048c59103260a644f440778c9a1924321863704621bac377818b00ee09140d7815f074e04ec0a18149052a0aac04841498276050c2c8813512f625f436d8900828725e402e88f0812336746d28cc71b460d546cc40778316193432486430c6e08c43758143048a06bc03b81691a3d01de09a813b0462183c286816d029e052403b809102de017423c88de8293387c0ce407782da01dc1f6879b1be2349c10081488287062c11886eb028609140d7c1350357249449189270db623da0a1c6490c8618dc0cc81af03561e6c100814319dd06be3778199034219346178d0683571bbc12281990342063c0c586430c6e08c4375860f0a1a0e440d58091185e32f2048c04307da25ec4bc897d08321b6c048879c835708c470f819d198232e41008cbb03d6313a0cec3ed131a263c4c881350db624120c9cb2d16662cbc598819189da19cc24e87fc831709140b5416d997e33440c081e519860804662416b8dde24b20b4cde503fa329a0a7cdf11a4e07f46574143828607940f18cb2829307946b341439a5607ac6314139805606ba096c1dd192d02962b080a481fb2e9c5e381ef1735029674b80a481ef00040c58b9a816b344c64c81e31aad019e0338cf7183a06646b740af857e41e2052caf10dc1028e2698f248107159c3a7404b8a860d2c26c804a80ff36ec68881fd192d01d625682a080af01e403a405580fe029402a805680ef246c475805d12e1015602a80a480cf019c5fd819f1a25019e0c98191186101362ba857b1a6d012e1a4846080530e0c1b54005809600a4033804d014630d41ab8dc7000a063c17e4005809600a4033804d06ae371c0518c35000a0f0c64f8077004a083469d804501060f646df8391010a40340304083800a0f0c025802900ce01340518c3506ae371c10680831a75013668c804d1ee9020e1118db680cf373464f804b0052081c0f58d5c809b012c1038029809600141e18dcf0052019c0518c350106371c0578d3b031e327c03b8025009a3ee203ac02500e902be0418dc7009600a403380a3000a0f0c0d1815f193e36dc23980770285020e025835700cf012c68c8067199a08147ba40679a32019c6e380831a76060c2a98dcf193e00b426340839a32020c7ba40679a323dd4002804b005234647288d3b1b9e0f0c1028ccd0092327c03b802d010a1c6c38b85b30e3a3ef404784c303020fb461a8dbf06762d52014c04b00523d9403340299b9e37340148635186a012c00283c3040234ec0578dc7031e327c01280b5199a01e403a40af86ae012a014cc351a3202bc69d8dcf030237340f28d5d0052156405a84c7199902d6102804a815f373468c81e501063572054c1c50c960e82041c201009501d67de804d9d720212025c04b1a0609fc03a404b9ae600141e18c351a0601d40268dbf193e0a7c0258dc7033e0e4402c8ccd042e052469d4059804a01e40ce8420809730d40028d731a0601d40268dbf193e009414f83c317a22f542c2826b1a7601140c380591b9e18b410f8ccd017201e4042871b0e2e16cc388871d0096059c20d805f011e0e24205899c80b3061c0228005193e00941e1861b20f21d343a987030dfa1c4c3ae8085083608ec03c838d199a36dc10d815f037a140a026c56d029e00141e183d91b6e327c14f802b0b7a01346e78631043e33340218079010a1c6c38b878b0e3a0dec6e3857f011e0fa410e812c809b16f40028c9f07b236dc0268dc70c7a39ba026c6190151001e3118368800b01346db8059000a00ec2d0804d1b6e00147d28dc7000e0e746df80590ad60e0c64f8d191a06078c2ef8d5d1b9e081430b8ccd0402158c69d4005809a36dc713804d1b6e01640038d03193e15ac1c18d19186a078c2ef8d5d1b9e16f41028fd1000a33343078dc707ee154c2ba84211f36165a033c0fd1b9901666e6804d1b6e327c7138058809b327c02680670072020c6b981f70b423732051c56d0f51020e0338f65009901ee03c816880cf340c64f80591b9a346403b81e31aba16f40028dc702d2020c6df404d869a001c64f8c35009a35cc68181f71b9a1254699860f015e0e9c2d18f54809b001c026807b00ce020e32285e080f7013461a8c9f000e0e0c6e6855701061e343c787d10e2a07ac6ae82011a760d5c6e3818f0af210842cb8ccd0c22087c6e74067869a0d5c1d3404d986a327c00383831a32157c02c8dcd00ee01346df864503c635747e882010ac234ec6e383f7029101361e48e3a800f001c033827f009a) (q (ReplayFast.packedGroup 6 0x19fc1a38de303ca19da025c249003f01ac1a581e5012a097402588a71146227444d8673003e22642128278809719e404a825d009609e4061828100d61814194840101161edc5ff87990696109404d827b0d8e131435983cf04fe22e2140c8bf0016211213dc279012a079403586050696109402585430a6219fc13d86f504ff09fc464801f116909ee1a38de3079a32da0b5c16b117d09e60f286fb0a62097429f85db0096150c33f8feb04f5012e04a828111ae236404d806b0696151c417804b1dfa09e446e428184ba2304465809500d60d2c21288b70cf2007a13fc0950136128c19484010a221ee43e187b717fe0ecc79c827f003e22447c7888684ff22347c7888484bb097429f85310bba3fa204dc4e509d2232a04ac8c511a620ac468806b069602540bc88bb013639dc14188b103a2233a13ec3f111a909ee33c8df884f322dc33c844884eb147c6ee425780d610a412b417982f22342137c21f03d1099623f814484c701ac1a3834b0e6d022e045851484bb01ac20f82578c0a0ca212ac2eb0501094627c82df0d5e046c0a342478946120482c42438f7a412a048c6030d5e0c2c048822c82b30564192423586060bfc62041c789d20b640e3422f86e6102c757422b84f23a2c40686690e621f9c740420f8462083c1104227989206046a041c5838a35e46c086131b0507160e2861d0c2e36120e2c1c51af508866f3861b0c4237c2107c6190c4637aa104c1ff1b0d02561a38e7300d501b6213806c80e701cc4ba809513290526255814883fb125c1108f8e8117139c04541eb942e002c49141af835e24ea0f2c13306e204f40a081de83c72664005890c83bf24dc00588f8839f0b94527404b80d6027402540ef83ee35b200bc01701dd012e298804a838b18446be4147890a1a6c19b4119889e051a062c4e9023101d603a80c48363006c6d340938776024a0d5cae30455030e2a380c28323063c1b640c989e203220b4c6c31e7505960ec8b8703e10566177877904ae38c472984bf097a3d420a4c2991d7d036615b846f01b20a6c094412b89d2136a094c4e90c0e0dd207dc48501f50466199905881e706ac49d409182ca1a2c13a40558306304200dc13f127604d400d850d027e06ba00dc13b027e050449688e3026a024400d8e1705aa03cc08c812b126a24ec24f80550ce60a5c276890111fa165435b8159100605243d3838f08b504660b489a081e7006c60181910d0619bc0794091826a0b5409481b102320b540948935012224ec580825512bd0246048890a83630b540c889351276095449f41298252268208cc1190236197c740419189e6046408d86c1019104ae279811902361aec0644119803614142fb84ad0232046c33683d508c903ce15283bb1b51039e26e8e5e803704fc00d8339125902067648f06803704fc09d88e3003624ea02acb011255006e16a805500b604d400d88f9046e03ca00dc01b127101be55d8a3301e22b6200dc13f0dd624fc09f893b027604fc00d833905c1006e19c86d10de604d427a80550a3a046c0958191089e1fc47408465098214b436086610cba0714038806f07a20e7c0d8855d021e13d4282851b0102006c169830301cd071602780531c55064616a8191052e034c4e482ef0dc5064616a819112690566255829720c61fb4401847d02b106c61e885051fba132c1cd8700835f24c40d5c0f111f1024e0498e0280ab04fc19c80551259052613e8148833b1a1c4b4419392da031606288fe83170bec3be875882df173c11b81cf0e7e12fc435416b8ce62ac204cc30f14f901d617781de80ab04fc09d88e3201204d402a893b12563b3c47c405580aa40240b5816f023604d416a80991276206c47c8933052e08dc2e7832b00ea1dfc49a87dd07a216ac497416f826a24ec47c84e1126105ae02a893881030b0c0404099821e13d4282841d076a3b741ef8099068e15040b5416d861609720b5c3b51dba0f7c2f18535013215ac29585b709121a220b4c9d112ba2c0448641438c5e0ca202ac13f00a90316179894e80ab05ac02a813f1275015609d813500a901d614b872f018a13b433984ab065603cc2d3877b0efa1a44346859d17fe1f0c22d8149203a1aa42a8838f0d6a143a02ac075027e1bac471893f0dd6147409f811b02860a5c25581190a320b5435982551d42163436a82e305de141416a88fd102a23ec49a8819089e119474084c1066214b461c856f1e5e197412d84ef1d120b4c48183b500a9050e16a812880eb05a409f86eb01ca24fc14b84ab023604fc28e807505aa1acc0a182551d42163436a82ef11f624d447e82331d0223dc33484531c1d05a6375816882871cd40a14169827e04ae16a88f302530a5c48689a500ef0354612407580ee1bbc55180750156193409d807700ea192432186ef040a0904095851d05560fbc128870502be04a41d382b10b8a30b2095c13b00ee1bbc473407780ea1bac03b81350276021c1188241048a268c4d086b309760b54095832b0ef238c40b482ef121505a6066890a825726bc17783270ef238c47298477025501de37786eb0462193403a8241026a190c10282450276143403b8927121e0c5c14a83e102be0aac128407785aa01dc47c4075848201d20a4c4ed0d95050e34782d509560a5c2d386691c7a1a9a079c4ab052e035407940778e6a) (ReplayFast.packedGroup 6 0x2b2c08d8a2b03ca2a7c175828d08e1047e00e801b03ca2a7c146811b14560bac16a8769186d046e00d801d026224da062c01d0036079454f82d518762b3a00ec01d018a24b4062801d0262041409240c585be07940628125003a04c409540c5803a2a1455181230946007416a8aa5023e0724094408b894a0c1a00ec0c5024a007418c801b0236022c17582ef14fe056c56c408b8236007456b84e9018a049418c82d501162b0c24d8e051cb217ec3da8231046624ec7188a5f026e0a1c4e78093019a0c0c043833d0d01022e18c801d15ae031409282d50116012c274887710e6115c0a785fb0a2608cc49d87c114be04dc3c189cf064a114404981ab15b1053e25281338566273a08dc31905c10316098801d1275020649e88e3090624a200ec14f0262007404084a305aa24ac49e8129026619ba00ec081003a0b540058125025e04c4471893d127e033c3dc87c10f861e0c195823700962b8c09989291cfa24d2040c00b024a04c40ac800b024a04bc285810f003a01ac16a88e3127a115476986b3018a24a4334866f0ba6020408d82bb089e13e4235893102ea0d8c0e84159803a0b540e5816f025e04943b381588397007416a8ff91d420494098892a82df007416a8ea11381007618c8297029e04240978093003a238a0a7c00b024904ce098893f0266006c12882e0825704cc496412583ca006c5158a2f023e04dc47c411f823e04ac251801b05aa2a945188adb13a20a5c7bb8b011502056c549411f823e002c4d3411f824a04ac12d90590f821e0c3dc87930f86128c00d82d5052e0c94005811f023605140a780dd143e0e6409484870b8e19a42c0846b1c7e288c0b7823d009505be511834d09ba01ac00d8e9309fa1c9c5128a27072a017402d824302de072a0a7c01b02b61abc6078147029d096e0058a328257128c00d82d50da21a3c0f286f5024a03fc359904b0c0203143da87b90f820bbc2e38e530f861e0c4d380d31e1e357c19585e70b0a18641188651009504960058a2081ff28c456d89d11ff22b5a040c7f7127a046c08f87f700360b7c0ad830305aa0494160825b01fe412c3da87c11ca61e0c1958231127e020449d41258236047c071801b05aa04ac142832b0d3a1e0407f812482571fdc49e80e3025e046c16a8233127e238c48886b302e2129409582850cd2417c33741d78b7e075a110c56d0229083e1f083df0ada0edc2ee41c5838a083c30f822084af159c32941918aa20e3c0c8409789ee10b41da906b012d09260fa8cac8487297452f800b142d08d611a81f303b62f7a111cbeb194a319c1118cb0846b2f840f38c1283f7363c3528dc08027004c11a40a5802602920e8c0130a550656009848c82f3004c7444177802605da0b7c01315e105b60098e9e82d7004c74b4155802638a20a8c0130a9100860098020812f004c21b84f7089e025a0a1c53320d904460fd8111185605fc6064111832a060469a407f80fe065c20b407f99b60634682407180fe01c40fd81ff18b9037e6c08d6f03fe320a061c1fb03fe315204dc157040e07c204accef03f231da039c0731a3231940ff8d2c80e701cc06f8dcc80e707ec0fc8cb480e334840fc8ca880d70794035885e80db043c039406b80da025442d8071110601ac41e810705f221f2035c09510b601c444182e900da04bc41a84a500d6090c43e406b825e01aa038c09510b601b404d80711079026e04d806c80e301c40978855106a120c43e409580da025441e809b801621d204ac87d00da054c0aa8111025e220c41a86b3094a412c3da8e531c9621543fb881c811713a40b7823708de17ea039c15302aa05b2038c6a102a2055418980e3050901b6436813f103901ae43a82971069012e49c804b027e2b22025c93915a2002c0988a2c803f07e467540199fea415433484931551004e00980c303ca007c1a384b70032215c0a240198636004e12e81e510f201ac29f85390a62176c00980190b4a01b444c88a711362284208858b0b9a37940258df280db004c00c825d10f2007c1a384b709f2215c0988179001620cc42182731095012e21586fa8033007c036806a8027007c1a384b7003e215c12e81e5003e1bec7c6801f068e004c29c8531003212bc03880730b4a111c6f48ddb0116310a00fc67900d6007c025813f0276004c00c84f50a4201c42988539013616942a1867f068e37dc6268de301170e3c413404b803e01ac025808b0852050a045c04b0a6214fc04585da8097007c23a809b00960254759404b80960c6404d86f3003e11d400d85430a6219fc035836f02d6074445988b5116e1734153880b1b960b6444641d1803e11d404d804b06321bcc0b583471016074446c88cb11ae162c1a7841104ea37620e8c04b003e006c1a381d105b209242e68e8f1b660d3c4644249803e006c2a185310cfe0d1c463827d1b690746449889503a222420b5c531003e01ac1b7804b0036150c33f88c102d622fc45e88ad0b16371416c880b111d012e00f804b078220ba025c1e5009621a4451409b84ae007a025c04b003e0f04414808b84c6007a025c3c3009602540f2808a812b14c429f85db003e006c035834b0846386c194821304dd022e451889d11320744450404b803e01ac1de84290652179c025808b0dde228c44e88a911323c1c3d184fe8117012c1e185430a62)))) (q (q (ReplayFast.packedGroup 6 0x1ee41c28e530f86198c50e86ad142e16141258a310dea3c1c2f383531c1d025e03583eb081e10245128097144d01be09b81310016269c0298a331c0a1ee43e188091461019e09b813100a6019c0528acf001a01ba052c06700a604c4044ca3300162b62033c1310026019c04489cb14561624565408980ce04c405289a7017a28a42728088817b04c441d883f08ae126451840a580ce04c4029810705f203fa051c9a70016273a049ca33002628aa044c46d145d020614980d080cf04c450f8053152a004c1648a8c80a7024c09880930102014c0338acd021e2b2c04489cb052e0c6400c858709f60484060872f158203ec357406780a60204565808913960a5c56680670262024e0298081126d0226040805303a5020602980758276003409a82c7027e04d447c813f001a0c6449d80c71261019e4e58a2b1ffe2a32029c053025e019c03a83ae80ff0b7416b8a9280eb014c00c8eb70632019c029812f05560c4c0718109003241240b884d10d760224048406780ce01d4495809305c6014c04080e308f6125c03f812f0146006416c83990b8e082c10b81e88103019c029812f00ea0204495409380fe019c03a87a500fe014c09780a320961f043c183250632014c097809308d20e92051c4a50946273a044ce49024101fe033893c80ef0a2c72b407580a604bc033893d0a1a0c6400c8053036601d427c81fd0d5e1a6c6fd814680eb019c28683190d5e1a0c00c83190d42024c16e866f1b21014e286805280cf1434098805380a6019c005807500fe01dc18c8abd0d5e12443df893a80ff002c03b80bf00fe006455b8f590616174c20282dd1b5a19046d5407f85d629fa03bc0dd00162a4449d8725026e273a03ac05300ce002c03a80d5019e1ed47188bed15c62a4203ac067001604ca033ca2f00a6019c00c860306162b8c1478f73143a121434d8dfb048e1304333406780a641643e0878309460c6450f86cf0eb20e6450e85c7090e13740338e9311f1019e82c87b717fe3ccc5124053829a28c2028c4e70c49001e0c48006805700ac0c8404f863a35fa009c50d002604d409f80f2807f05541df8150802704ec09a800d144a00340098ab105de2adc044873d1571004e00681350276289455b89c704562ae2006c1411e9204fc49d800d00260a5c3478135007e135c47c403f85ba24f2006c00d127d004e09d80e4801b142424284330dd617dc2798f5d0036004c006804f0dae00fc7558e5e809f13741eb809b0dc1003621986eb0a1212d40068f3700d6180c1208655014a195a009c43309e63d7437585f70a1212142ad80e707bd00360a081350026003409f84ad02b500861f185e502ad004e09f814100361bac8178f5f05520e940094015927a238c47c892d1db224ea009c1591b25003e1c58391182a07845fe400d826a3a142848433027e0504279860f003605bc00a811700ce003c1f183e102ae07c41dc85e5007e054c32482050402080c22582cd017a0aac0108051001a013c1c1835b00260f1c0618cc91a6a158c6854051803601fa007c067003610cc2798e8502de005408b8135027e0504321863b001e00341d282ab025605b403b82dd14c1003e00d8e850c86076421d863b0c5e175c2ec84f308661414794805307ae01d40078f7b073601447d78165045a05e4162848b0b0501d61eb8e850036190c0ec843b0c76175c2ec850909e610cc28283ab09120de41ed819502f21994094817d042a028c168807503260b744d240a383f207cc67c8cf3055e01d44af4067803610cc2798e8502de005408b81350a1204fc0a080a302ea17642eb862f0c8618ec794843b03b203f402983d702ee0594007806682ef14140bc837907563dec02882c5001e3ebc1164053874e0e8c0298f7a82eb13cc00d83e307c2055c0f883b9076e17941ae835b04060b341558177078e172a051c01b086605bc74281350a1204fc0a0800d0146055c0f8864904020aac03fc07f0251028e219813f001a006c742816f026a14240a086430c76019e0338128802b0054090810f0146190c0b2416f82be3d541f0416d8b8a239a0adc93d126a238c47c892d12760f9449f415982b225ac16b895c82b30b7416d894e802f387400b837e829f243c06389a2822305b4090407f985201fc0a78111031e068466c414f822230a45fc818d17e904ae5fc81ed183504a6492891511c223dc4918927045640a47454125995207d4640411f8ada095a08dc04504a641e202cc38d00b1033606686c90c3a18842d440cd900220143e187830d52188c19540c580921e82017c38b005e15441e482ca80ef066c03b819919e90246350828480ef067c0cd401d82d60a3a00cc01d0036046c51581e5153e0b545658019009602444e58b01151a2b3437d82370db615c45678c0314f5006600e801b1596046c51581e5153e0b5404889cb052e006403b8ace8033007400d81e5153e2b2c00c8a7b0122272c14b801d0036046c51581e5153e0b5457187291519024600e801b03a5006600e801b1596046c51581e5153e0b54175828d0122272c192801d00362b2c34981e5153e0a3408d8a2b01b60b543bc877d1c621f0c70484bf159a09542c3801919c5024600e801b1596047c0f28a9f051a046c51580db05d604943bc8e3117da38240668a8d0992021c0628937048a0242092c01d0036) (q (ReplayFast.packedGroup 6 0xde00c8011006e1d543d980271f12372a01dc7bb002100ce0db8016805b00640178011005a06d40db81b90346363c6198dc11a7201340228fb90ea61d5438987b3006636cc2a8838f0b3219640fd8cd51f16372a019ce27002100be0bd8007002e0064008802f186605ec3dd402f803235c40bd8011033e391c6e0402d800e005e01780d28023006400b8d7100220814012c01902ad005e00c80dc802300646658d15193607c40ab801700220094619864b0032010c0168079000e080469c8181018a3ef41f487530e2601841c184430786015a012c01903e202a4008c01902ae07c468a8dc1004a060c00840258032055c0f88201003234546e08553193600b4012402f80320cfc6e64025898e34e200bc01902a6332c64d80790bce001c6dd83ed004a30cc0198dc10cb600bc6d9803b00b2363c0cb87cf1a7206b400b891a80b300ec00381c1002e00fc4c54033803200946198ccb193636ec1f6802d00f2080469c80490f9e05fc0478d8f0e3e1bf40198db307920212019c39f02520472012c0191996326c03c80191b7600940c08010804b006466587cf0023080469c40078032001c0198019014e332c0088157000e080469c82071b92345464d807903021f3c01240118032001c012801900b630cc00c80111936001c0538ccb047e057c6d983c900b1016e0588006802300640038011006702c46194011803200446e08357000d004600c805b02f6029c66580070b0a063c0508d39040200446ac4025816e36ea008c01902be1c1483e8db31b96335422c8033017600446c44007803207c400c8d7100c634e40038187031230cc0df8dc0800f00640538ccb009235c40038dc91f7a1d343a986fd0e261c8c093861b1b7602cc00c8c331b76029c665803f193601e401284210362023c1c183e9015a10fa031c1270032001c135814a80bf29f41c8805f051a0a4422f823a80bf01942cd828b0669001e00c80071a7208640f440078032001c0538ccb1ae2012403d80b303e207a4619818700be1c343818167043a36b413680631b1d017e00c800700f607c42b38c9b016630cc0128d71030e029c6658049007e3f1c02f8383010606f46c780eb1bfa335203dc019000e029c0b680b8800f00640f480191b8205846198d71014e332c0598dbb193607c4003807b1b6615cc0a88d8f063e08746d64161803235c40538ccb006e1d4c389874d0dfa062464d81f1004a01e42108161070636cc39380ad87860212053c0ad0032029c6198c9b004a02ac0f48dbb1ae205d46d9838d02dd05d600c80ab1c4e07c20b7c217043e34e46e48187023505b60df81f082d300640b2cdc10056389c6d9415d830a09b416740d180320344673415b97ee07e45f041598032340a068c01901a207b40f98c5c80e7006403940678032019a01ac03d006901c600c8070814b006405241218032112a033c12100cd055654282db154905460dd8fc8829f1bbc025414d83e62fa204bc1f5012d052e6b88dc10c3237220a3cd4703ce3202037c06f065a0d1209ec01903e104e626a83c907ba366a099c10f09f60742096c64903860932048c313012104ae012805e8123038c04841298c924112093c03f009504860908cb503ea006464f412183ee07cc08ec0191b99044601f86fa820b194c0e2804a81bb08c40f8401184ee069400840d3807e0932068c0d11901004e06e80d2801b04d4006850d11c60674009814f157503fe69181f9195500760a981d5003903f6185810f02d2007207dcd2919c2063c60240f38a5e130206bc8e301aa035c47d4015826a0c64156801480670d0c019813902961e1a076c21503d1011e0238b9b173e07d45cb404781da011c5e340ed83e607fc5e540e78002039c5cd81db172d039e0f381dd178d03960f08b9081bb0d040ee81f31aa5034e1a081db18dd01be639806f193103466b681f919f9032e0f68c5a819335540968d6c812b113404a81e703c2318a063c1a70451030e60081e1183102f601f85e0816b00640ec40a58c3a185c05240a19b8230cc0d08d8e803f02d400f81e7014102966598dc903f234aa00dc01b0d06404c29780c88143078462f409f9846025e0ff8be080df076c641401f803e31ca008ce3502ba0044726406b8032049a033cd730412321a01fc06b00ce00fc09f8131153e0414510406b827a019e01f805383ca24b201fc053007e019c49f893d012e029403580bf11f101ae01f806700de014c49f893d012e029408784fb003201ac097830511c6033c3dc87c312761a3c1e2866f0142027c08840a589d224ac236893a812f00fc498893b007e014c49f893d0d66019c82c87b717fe3d9a037c05300ce00fc49d84a300dd024e09788e280eb12941ac80ce80df24fc49487ff1279019e03a8937007f04dc033813100a600fc4e78a2f15b2004c1778acb023a17fc05f8803156e3d9c56b40698032048201fc13700ce043c0988053003200fc034813f13962b3c2c382ef09f61eac090872d0fcd01a60988053012500fe09b8067021e04c4029806b0946002c51989a701a61a3c0378a29089e13e404b8a23087a01a42578361144a139c28987b9070a1f0c50e83c50d5a19a42c28e3f04b20aec06080cb06be03b402d83ab094e123c1bc803e812f04c418c800b026e034c0378a29134e014c519868f0946143403380970f6a) (ReplayFast.packedGroup 6 0x2bc00681710122392403080ba81bf19a471f809881b70ddc04c400d81b6003406f80e18cd2039c7fa89350ce6078a06dc0df01b624f433980a7814e24d206ec66f014e24f206dc13b11c600fc00680530096036c47b890f0d1e052429d87f481b7014c09d88e301f224fa006c135001a00fc06e400d807e04bc06d80e101aa0032070c10901c6041c76f86a10215036e09788e3062a0c2402980db061e0c544a68053025e046c17188e3007e012c11c83230291037e029891101c2049a06ec0c90009036e14b89131d42249a06cc50d01e204ec47182971d0203041e9870b0fea1aa409389310b16118c04c40a7826a24ec09d88e3095614343348e811fce014c09388f90182045c1a68015035e0f4c35f811908c61ccc49980990b5a08ba00ac0a1002a04d447e401582760052050c93b02763b644714011927a028449d8315062204ec471830b1db213d409d88e3014e24d42568010814f0a5c0538673052e3b3c39789410182382c03487eb02020e02050c0db007e036409d88e312760c54188830b01ba039406f80a101321d046ba40a18276238c27a84b316c6119c818409b8142026a092c40d070e1ed4772408582720212006c1e5001904460f28110823f07940aa411d83ca099208dc1e5078d044e0f2822482170794756410783ca133207ec1e5200103de0f2848681df079435740ed83ca3f5a075c1e51f9d039e0f2814481cb07944a140df83ca253a06ec1e511fd036e0f2896a81b307944b340d583ca1bea069c1e5154903360f28aa28193079437c40c583ca2882009c235071e004a05dc127126e24f44988261125502be3d2893c815b37fc09340a9874e0262035c1e50df601ac0338f6902b1029e47d836511f902562f082dd012901de03b8ee481430bac2f54099955602640058bd91551026604c8a2281370ec4173810705b21adc0e382390e4a39c4718877101b22fb2045c2e701150266098892e809f013c6eb40958ba6001a047c0db094a0a2c7ed402d9a820e3c69e402b805a00ac003408d89be01a2042cd971b3e0f3426a4083807e1bc200cc019012901be00c806e80fb006406440138032004a03dc01901f9007e00c801e8043006401040798032026a032c01901bd018e00c870880c3006473a405f80323e8202dc01919d1016600c8f72809b00643e2404980323262023c0191929011600c8d6a808700646d8403b8032343a01bc019192d00ce00c8dbe806307cc0fb8006805f00640b18f690b7216ec14480e709c500b600c802d01de325a016c1ff024900ae6bd81f31951009e00c8046804700646dc8d6503c2347a000c019000203dc0f380e4800b00640024017803233c2008c8fd031623ea006c019078e0a8a003c019004600440138023002e0c6409d8011000e003200bc0190022183c0118007125a053c6e64011803200446e48017043a08440f440178046050402280191b9a0064011802b0276001c00a80111b92182c47181410dbe049c00c80231b5a06c428680111b92001c11b8d71040e005c13480d512b625744aa8297095603c420580cd1d46254c4a88f4b0cdd00ae00c802b0de63732015c1410045009e3758dcc80470794003892d0032008c6b880111b9208dc01386030095009e00c8dcd007e1be2011c0191b9a00446e480070c6e034c1088dad040e005c0918145125a1bdc00c825f14b63fda00bc0190022372400382131996081c6ac807d041a34e402480d302f615a404685790e4237042d9812d0062363a008c0230022001c01381a3002d009e00c8027005635c2013c0190046009c6dd802f0022179c00386530caa06fc0d48c3302be326c14e87911b6500ae00c80271b76186c011802f0022001c49081a7034a06a40b88c331b1e017c6e040238032009c6dd802f002234e40158d710c36008c0168c33015e00cc6d6831f1b1e06f40b44033803200dc69c802b006500e600c81e8806f006469c80271b7600bc66587cf00f2326a016c0191a7200ac0118d71004e36ec30d8011007206fc0dd8dc11b1e00b46d68033006e332a019c019043607a2016c31f02b9008e00c801102be36cc0138dbb005635c430d802f0bce001c4908653023e06fc3ab8c3300460e3408d402b800e005c00c8011005630cc0138dbb0372381c0b2402b8022001c0194027803200b46b8803b1b1e00bc0f280070086245418f8dad03d2009c10a8d38804f006401780070086373402689210c8e37040138c33002200ac0af8db2809b00640168d71005e07940038043046e2452021c1e5000e010c4964045800e24b2021c019005a35c411b8019005a35c401d8d8f063e36b420081b11b9a07940138c33005e004400380430c8e06a469c9079008a1d4c3898c9b025603a414580990289010e00c802d1ae200ec6c7831f1b5a009c0e6801901d900ee00c8027186600b400885e7007606f40d2814b02d234e201dc40103620064017800703ca24541438027186600b46b884010bce247c01d814511c6048c08484a50a2e1edc3e08bff0f060c9417182a904ce3b7c0218d3920f21d443ba804d05ee1b4c0898924809b0e644924043803209dc10b84390216244a01dc02f000e04bc0f54027803200b40f48019002200e40168d71037e37042ba803b0376069c6c78d39006e332c0218dcb004e1f2c38183f50a51010e00880391f11))) (q (ReplayFast.packedGroup 6 0x1a00ec02300b20072011c059011e028a00fc01f005e008c0218028802300fc0138031002a00440228015008e007e00f8025005d011e00a804d006200fc0888dec808b01f4000400b808a002a009c05d002500360068012808701dc00940418116004a01ec04f002500ee0b9800a8073139c0054027804e004a01bc2eb002500a60148af8804b009400540218042002a00fc01f001500d60148a70805f00a45bb402b80522de2011c02913f900760148a0c803700a45254019805228e200bc02914ad00460888d86800300040478007805228c2000c0070022005407e800b00520054000801f15990006005800100621ac2000c00b0052000400a80110b0a001c11880990142179c00c87e11cd200ec5664001802215940008041004500460058011002e00840058031003637b200bc0290016005c054834d01b6021c03a8015000e048c270809900fe0234060802f16fa007c22e4017812e001a008c0150221001e00380310279001e7138007011a005c00580210021001e0058015000e007c2924007800e02bc00e8093007a011a00ec0070ada00aa003c01d0026002c0038039063a0c8401b8085006a087408240378016010c6e9401d803a3202003c037000d010e6ea83cd194100a6014800a806f002c01b83cd008500760058d4f1af5004e009800a802f024c03f40138052034a005c00b011e004a005c015003a002c00b402d811e00b2014c02909c201940664029811e01940624001800200a2022c0a7024d00360068126807f0004056403b80a2049a004c009024d00c600080bc805f00040e7402d8002161a015c12700023eda013c237024d0096203812680431044093401f8826049a00ec001156500663148126802f000455b401380022892008c001008a03447f9802a801b0ab403d40098102183c089400581de0202001c30301010006000804d012a000c0048005001a04f402f83d900750036000809d009a025400280030012003400883d91ed2004a008c00d00c60e3c7138030801b01bc7b480488007005c000809b013a000c2b384fb001a088402d8039004e03b4008810d03ae043c6fe8068801b00142b3800d021e01b401780c900cd000e00b80030279005e02680008007158401f85af0169000627d8073007e0244001800107c2057c2b28015004201e4012801d0192007a000c00300e6024401f84fb1cde15842dd83df02be000404f400380e6024401f804b002e000c1038115044215ac052400389f601cc01f804b0122005c1e18019041e005404c80970152000c10080d5005a1bb4030822300a6015402b4019809615ac0af85af0031005e1f0815f00e100060a185af0a6a178c000801701d604ca052c097000501ce00a806b807e01aa02dc0670442056201ec03d018e38da00fc03f0b5e01ca00cc019003e185c02d407180e2048403c80a4801f0c2c04040038006003c05440af807e3da2055cf8f0101017602e8126814f17bc78d408d899e0232040c08f002a029c54640018b5e000202ec05d085e10542c787b90f261cc41cb8080814f2a440058a1e8143036c03e83fc813f0034002407b846e01ec032809f05ae001204fc08f147901fe06d83f8801301fc004407d80fa002204ec4370011026e21a8008813302ac00440978162002204ac0b30011024e04e8008812308fc004408f8262002203dc2eb011d01b6036807a810f0eac04c407f8862026203ec427013101d6257809880cb0b740024059826e002202ac0fb044e066402a404781720022022c07d028e07cc0ed8c70807700ec1c7815b000a07b40f98bdc807700ec02c80cb18fd00ee023803b03de0112031c0750009008e07f80328007001401183a7000602641c786e903c2346a007c005001e018c1c68d1d03c2358a031c0c30009003e007800480c300145f581f9180900c6030806300620112024c065006209240244075813e025c0a6406380c200c40ff8d7680c331fc65181f5008d01660f981f919f5014e5f88ccf071e334a016c02d1821013605b8008800b00fc002801501a9006e2e88126802b04fc00440118dbe0322006c07f023d00260048929009a03a40068011002a039a008c05300360bac030804d00a60a2c006800901d2035c49e893b0d26039c0088059049e09c43b487eb1c1613ac0534061809a014c145893f05da24f4359869905ba30f2026c8e3001a23e40308063009a014c49e8127013624aa030c04d003600fc05f806080c7013409d800900a6003449e800b11f60384123406180a624f416e85e1012a001c2e78982809b04ec49b401b801a23e2004c93b001a0024471813b03bd005602980151279002600680e901ce143449d8053052e24f447c80a1035e043c00489350e5e03040304009801a03a407388f900a624f4050810f0a1a06bc49d822b127e03740088c0300b2036428f801b0cea00241f0400d80a604d449b8063010e01b449e800d025e238c03a80c10a1a02440268934812324f409788e3001a3d5c49d4087825e238c006893d019e1ee43e180750182120c01f895912763d5c7058d7501be24d2031c093127e24f400682ed0d32189c09a8936801b0034494404d8212142c35f80630cda170c077848501e605aa006c00d02123b7c0438135025e04744718937024e24fc0928932801b042476f8135009a014c49d80f70d76) (q (ReplayFast.packedGroup 2 0xa2004c011011e00e425087b501ea00141b9800b0111001e008801b002e0dcc0054005804e0004047801d0022008400280070076179c0048041001a0062004c00f0011001e047801d01d2007c00d803700510016000801d011e004401086a1000e006c0208004800f004400e808f004200ec2f380ab0082) (ReplayFast.packedGroup 1 0x54000804d00d500060168001003a023c00880210072128400987b501ea00140418033000e0104004803500560244081803d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21902 : (runProg 6 (evenMask 217) (s21902,get4 s21902 0) p21902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1175 87),Z5043,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,Z2821⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1410,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2226 107),(R Z6976 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z618,(R Z4775 u8 8),Z618,Z618⟩,⟨(R u87 Z1607 87),(R Z5703 u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7430,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3319⟩,⟨⟨Z992,(R Z4878 u8 8),Z992,Z992⟩,⟨Z1833,(R Z5864 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z7678,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4000 u8 8) u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1193 87),(R (R Z5237 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2079,Z6824,Z2079,Z2079⟩,Z2856⟩,⟨⟨(R u87 Z343 87),Z4576,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1456,(R (R Z5613 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2247 43),(R Z7010 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4795 u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1636,(R Z5744 u124 124),Z1636,Z1636⟩,⟨Z2482,Z7475,Z2482,Z2482⟩,Z3385⟩,⟨⟨Z1009,(R (R (R Z4901 u8 8) u124 124) u126 126),Z1009,Z1009⟩,⟨Z1882,Z6118,Z1882,Z1882⟩,⟨Z2667,(R Z7758 u64 64),Z2667,Z2667⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4204 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1234 87),Z5272,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2097,Z6872,Z2097,Z2097⟩,Z2880⟩,⟨⟨Z459,(R Z4644 u126 126),Z459,Z459⟩,⟨Z1497,(R (R Z5638 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u45 Z2306 45),Z7078,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4838 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1673,(R Z5771 u124 124),Z1673,Z1673⟩,⟨(R u113 Z2517 113),(R Z7560 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3467⟩,⟨⟨Z1032,(R (R Z4980 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1939,Z6438,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z7787,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3764⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4432 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1304 u90 90),(R (R (R Z5350 u26 26) u90 90) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,(R Z6942 u70 70),Z2201,Z2201⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z554 107),(R Z4735 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),Z5655,(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u109 Z2327 109),(R Z7410 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3258⟩,⟨⟨(R Z933 u90 90),(R Z4859 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,(R Z5800 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z7612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3553⟩,⟨⟨(R u22 Z1100 22),Z5007,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1992 u70 70),(R Z6719 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7831 u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1179 87),Z5047,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2054,Z6800,Z2054,Z2054⟩,(R u87 Z2831 87)⟩,⟨⟨Z315,(R Z4506 u126 126),Z315,Z315⟩,⟨Z1418,(R (R Z5600 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u107 Z2232 107),(R Z6992 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4780 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1612 87),(R Z5714 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7448,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3326⟩,⟨⟨Z996,(R Z4884 u8 8),Z996,Z996⟩,⟨Z1847,(R Z5870 u124 124),Z1847,Z1847⟩,⟨Z2636,Z7701,Z2636,Z2636⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4020 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1197 87),(R (R Z5241 u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2083,Z6843,Z2083,Z2083⟩,(R Z2865 u64 64)⟩,⟨⟨Z385,Z4588,Z385,Z385⟩,⟨(R Z1464 u124 124),(R (R Z5620 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2251 43),(R Z7023 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4826 u8 8) u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5749,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7482 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3415⟩,⟨⟨Z1019,Z4925,Z1019,Z1019⟩,⟨Z1887,Z6350,Z1887,Z1887⟩,⟨Z2677,(R Z7768 u64 64),Z2677,Z2677⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1245,(R Z5290 u126 126),Z1245,Z1245⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2884⟩,⟨⟨(R u78 Z486 78),(R Z4684 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1513,(R (R Z5643 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u45 Z2311 45),Z7133,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4844 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5780 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z7573,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨Z1037,(R (R Z4985 u26 26) u90 90),Z1037,Z1037⟩,⟨Z1956,Z6460,Z1956,Z1956⟩,⟨Z2742,Z7791,Z2742,Z2742⟩,Z3773⟩⟩,⟨⟨⟨Z174,(R (R Z4448 u26 26) u90 90),Z174,Z174⟩,⟨Z1361,(R Z5379 u124 124),Z1361,Z1361⟩,⟨Z2205,(R Z6959 u70 70),Z2205,Z2205⟩,Z2946⟩,⟨⟨Z565,(R Z4743 u8 8),Z565,Z565⟩,⟨Z1576,Z5665,Z1576,Z1576⟩,⟨(R u45 Z2332 45),Z7417,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨(R Z958 u23 23),(R (R Z4865 u8 8) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1779,Z5819,Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z7647,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩,⟨⟨(R u22 Z1104 22),Z5012,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1996,(R Z6727 u70 70),Z1996,Z1996⟩,⟨Z2789,(R Z7836 u64 64),Z2789,Z2789⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1183 87),(R Z5052 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2061,(R Z6805 u64 64),Z2061,Z2061⟩,Z2841⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4532,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1423,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1423,Z1423⟩,⟨(R u107 Z2238 107),(R (R Z7000 u64 64) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1616 87),Z5724,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2457 u16 16),Z7455,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3353⟩,⟨⟨Z1001,(R Z4888 u8 8),Z1001,Z1001⟩,⟨Z1856,(R Z6042 u70 70),Z1856,Z1856⟩,⟨Z2648,Z7739,Z2648,Z2648⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4048 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1201,Z1201⟩,⟨Z2088,Z6851,Z2088,Z2088⟩,Z2869⟩,⟨⟨(R u80 Z396 80),Z4604,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1468,(R (R Z5626 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2272 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R (R Z4830 u8 8) u26 26) u90 90),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u80 Z1661 80),(R Z5759 u126 126),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2509 113),Z7522,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩,⟨⟨Z1023,(R (R Z4939 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u45 Z1892 45),Z6410,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z7776,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1275 u26 26),(R Z5307 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6933 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2888⟩,⟨⟨(R Z509 u90 90),(R Z4700 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1517,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1517,Z1517⟩,⟨(R u109 Z2316 109),Z7163,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4850 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1743,(R (R Z5786 u124 124) u126 126),Z1743,Z1743⟩,⟨(R u49 Z2525 49),Z7593,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩,⟨⟨(R Z1068 u23 23),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1965,(R Z6597 u64 64),Z1965,Z1965⟩,⟨(R u22 Z2750 22),(R Z7796 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3799⟩⟩,⟨⟨⟨Z189,(R (R Z4456 u26 26) u90 90),Z189,Z189⟩,⟨Z1383,(R Z5401 u126 126),Z1383,Z1383⟩,⟨(R u43 Z2216 43),(R Z6965 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2957⟩,⟨⟨(R Z588 u16 16),(R (R Z4748 u8 8) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1584,Z5671,Z1584,Z1584⟩,⟨(R u109 Z2356 109),(R Z7422 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u87 Z967 87),(R Z4869 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1784,Z5834,Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z7656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨(R u22 Z1108 22),Z5020,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2018,(R Z6747 u64 64),Z2018,Z2018⟩,⟨Z2808,Z7843,Z2808,Z2808⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3984 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1187 87),Z5198,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2074 u8 8),Z6813,(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2847⟩,⟨⟨(R u87 Z334 87),Z4556,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1433,(R (R Z5609 u26 26) u90 90),Z1433,Z1433⟩,⟨Z2242,(R Z7004 u70 70),Z2242,Z2242⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4791 u8 8),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1625,Z5731,Z1625,Z1625⟩,⟨(R u80 Z2477 80),(R Z7460 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3373⟩,⟨⟨Z1005,(R (R Z4896 u8 8) u126 126),Z1005,Z1005⟩,⟨Z1863,(R Z6056 u70 70),Z1863,Z1863⟩,⟨Z2652,Z7749,Z2652,Z2652⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4114 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,(R Z5256 u126 126),Z1219,Z1219⟩,⟨Z2092,Z6863,Z2092,Z2092⟩,Z2876⟩,⟨⟨(R Z402 u70 70),Z4620,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1490,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1490,Z1490⟩,⟨(R u45 Z2298 45),Z7068,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z4834 u8 8) u26 26) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u80 Z1667 80),Z5764,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u113 Z2513 113),Z7535,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩,⟨⟨Z1028,Z4944,Z1028,Z1028⟩,⟨(R u109 Z1925 109),Z6422,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z7782,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4424 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1292,(R (R Z5342 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2175,(R Z6938 u70 70),Z2175,Z2175⟩,Z2893⟩,⟨⟨(R u43 Z525 43),(R (R Z4724 u124 124) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1523,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1523,Z1523⟩,⟨(R u109 Z2323 109),Z7401,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z907 u26 26),(R Z4855 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1768,Z5792,Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z7601,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3521⟩,⟨⟨(R u22 Z1096 22),Z4997,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1981,Z6658,Z1981,Z1981⟩,⟨Z2772,Z7818,Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1389,(R (R Z5592 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u43 Z2222 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u80 Z603 80),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1599,(R Z5691 u126 126),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7426,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z986,(R (R Z4873 u8 8) u124 124),Z986,Z986⟩,⟨(R u107 Z1818 107),(R Z5852 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z7673,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨(R u22 Z1112 22),(R Z5034 u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2044,Z6783,Z2044,Z2044⟩,⟨(R u87 Z2817 87),(R Z7851 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1176 87),(R Z5044 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2050,Z6790,Z2050,Z2050⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z244 u70 70),(R (R Z4466 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1411,(R (R Z5597 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u107 Z2228 107),(R Z6977 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u45 Z631 45),(R Z4776 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1609 87),Z5709,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7433 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3320⟩,⟨⟨Z993,(R Z4879 u8 8),Z993,Z993⟩,⟨Z1837,(R (R Z5866 u124 124) u126 126),Z1837,Z1837⟩,⟨Z2626,Z7679,Z2626,Z2626⟩,Z3619⟩⟩,⟨⟨⟨Z35,(R Z4004 u8 8),Z35,Z35⟩,⟨(R u87 Z1194 87),(R (R Z5238 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2080,Z6825,Z2080,Z2080⟩,Z2859⟩,⟨⟨(R u87 Z346 87),(R Z4580 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1460 u90 90),(R (R (R Z5614 u26 26) u90 90) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2248 43),(R Z7018 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z724,(R (R Z4796 u8 8) u124 124),Z724,Z724⟩,⟨(R Z1647 u64 64),(R Z5745 u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2490 49),(R Z7478 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3388⟩,⟨⟨Z1016,(R (R Z4902 u8 8) u124 124),Z1016,Z1016⟩,⟨Z1884,Z6182,Z1884,Z1884⟩,⟨Z2673,Z7759,Z2673,Z2673⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1236 87),Z5273,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2098,(R Z6873 u64 64),Z2098,Z2098⟩,Z2881⟩,⟨⟨Z463,Z4648,Z463,Z463⟩,⟨Z1501,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1501,Z1501⟩,⟨(R u45 Z2308 45),Z7090,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z821 80),(R Z4839 u8 8),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5772 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z7569,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩,⟨⟨Z1033,(R (R Z4981 u26 26) u90 90),Z1033,Z1033⟩,⟨Z1943,Z6442,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z7788,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3765⟩⟩,⟨⟨⟨Z165,(R (R Z4436 u26 26) u90 90),Z165,Z165⟩,⟨(R Z1305 u90 90),Z5353,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2202,(R Z6943 u70 70),Z2202,Z2202⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z5657,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z7411,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3260⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4860 u8 8),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1774,Z5802,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z7613,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3555⟩,⟨⟨(R u22 Z1101 22),(R Z5009 u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1993 u70 70),(R Z6721 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7832 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1180 87),(R Z5048 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,Z6801,Z2055,Z2055⟩,(R u87 Z2833 87)⟩,⟨⟨Z318,(R Z4508 u126 126),Z318,Z318⟩,⟨Z1419,(R (R Z5602 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2233 107),(R Z6994 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4781 u8 8) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1613 87),(R Z5715 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7449,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3339⟩,⟨⟨Z997,(R Z4885 u8 8),Z997,Z997⟩,⟨Z1849,(R Z5871 u126 126),Z1849,Z1849⟩,⟨Z2645,Z7708,Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4032 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1198 87),(R (R Z5242 u26 26) u90 90),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2084,Z6844,Z2084,Z2084⟩,(R Z2866 u64 64)⟩,⟨⟨(R u80 Z387 80),Z4589,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z5622 u26 26) u90 90) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4827 u8 8) u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5752 u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7483,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3418⟩,⟨⟨Z1020,Z4932,Z1020,Z1020⟩,⟨Z1888,Z6402,Z1888,Z1888⟩,⟨(R Z2679 u124 124),Z7770,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1246,(R Z5296 u126 126),Z1246,Z1246⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6882 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2885⟩,⟨⟨(R u78 Z492 78),(R Z4688 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1514,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1514,Z1514⟩,⟨(R u45 Z2312 45),Z7141,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4846 u8 8) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5783 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z7574,Z2522,Z2522⟩,Z3498⟩,⟨⟨Z1038,(R (R Z4986 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1959,Z6478,Z1959,Z1959⟩,⟨(R u22 Z2743 22),Z7792,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3793⟩⟩,⟨⟨⟨Z185,(R (R Z4449 u26 26) u90 90),Z185,Z185⟩,⟨Z1362,Z5384,Z1362,Z1362⟩,⟨Z2206,(R Z6961 u70 70),Z2206,Z2206⟩,Z2947⟩,⟨⟨Z579,(R Z4744 u8 8),Z579,Z579⟩,⟨Z1578,Z5666,Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z7418,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3298⟩,⟨⟨(R Z959 u23 23),(R (R Z4866 u8 8) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1780,Z5828,Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z7653,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨(R u22 Z1105 22),Z5013,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2003,(R (R Z6730 u64 64) u70 70),Z2003,Z2003⟩,⟨Z2790,Z7837,Z2790,Z2790⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3981 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1184 87),Z5053,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2063,Z6806,Z2063,Z2063⟩,Z2843⟩,⟨⟨(R u87 Z329 87),Z4540,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1430,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2239 107),(R Z7001 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z663 109),(R Z4788 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1617,Z5727,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z7456,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z1002,(R Z4893 u8 8),Z1002,Z1002⟩,⟨Z1858,(R Z6050 u70 70),Z1858,Z1858⟩,⟨Z2649,(R Z7740 u64 64),Z2649,Z2649⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1212 22),(R (R Z5246 u26 26) u90 90),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2089,Z6852,Z2089,Z2089⟩,Z2870⟩,⟨⟨(R u80 Z397 80),Z4608,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1471,(R (R Z5627 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2273 107),(R Z7031 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z4831 u8 8) u26 26) u90 90),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1662,Z5760,Z1662,Z1662⟩,⟨(R u113 Z2510 113),Z7526,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3436⟩,⟨⟨Z1025,Z4940,Z1025,Z1025⟩,⟨(R u45 Z1910 45),Z6414,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u49 Z2688 49),Z7778,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4421 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1276 u26 26),(R Z5308 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6934 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2889⟩,⟨⟨Z512,(R Z4704 u126 126),Z512,Z512⟩,⟨Z1518,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2317 109),(R Z7166 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3226⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4851 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R Z5788 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7598,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩,⟨⟨(R u87 Z1082 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1967,(R Z6598 u64 64),Z1967,Z1967⟩,⟨(R u22 Z2754 22),Z7797,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3800⟩⟩,⟨⟨⟨Z190,(R (R (R Z4457 u26 26) u90 90) u124 124),Z190,Z190⟩,⟨Z1384,(R (R Z5587 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u43 Z2217 43),(R Z6966 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2958⟩,⟨⟨(R Z590 u16 16),(R (R Z4749 u8 8) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1588,(R Z5678 u126 126),Z1588,Z1588⟩,⟨(R u109 Z2357 109),Z7423,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z970,(R Z4870 u8 8),Z970,Z970⟩,⟨(R u43 Z1789 43),(R Z5837 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z7659 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨(R u22 Z1109 22),(R Z5027 u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2020,Z6758,Z2020,Z2020⟩,⟨(R Z2810 u23 23),(R Z7845 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3997 u8 8) u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1188 87),Z5199,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2076,Z6819,Z2076,Z2076⟩,Z2850⟩,⟨⟨Z335,Z4560,Z335,Z335⟩,⟨(R Z1437 u26 26),(R (R Z5610 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7005 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4792 u8 8),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1626,Z5737,Z1626,Z1626⟩,⟨(R u80 Z2479 80),Z7468,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3375⟩,⟨⟨Z1006,(R Z4897 u8 8),Z1006,Z1006⟩,⟨Z1867,(R Z6066 u70 70),Z1867,Z1867⟩,⟨Z2653,Z7750,Z2653,Z2653⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4201 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5264,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2093,Z6869,Z2093,Z2093⟩,Z2877⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R (R Z5631 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u45 Z2299 45),Z7069,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1668 80),(R Z5765 u124 124),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2514 113),(R Z7538 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩,⟨⟨Z1029,Z4946,Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z6426,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z7783,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R (R Z4426 u26 26) u90 90),Z141,Z141⟩,⟨Z1293,(R (R Z5346 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2176,(R Z6939 u70 70),Z2176,Z2176⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z531 43),(R Z4730 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u22 Z1528 22),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2324 109),Z7402,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4856 u8 8) u124 124),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1769,(R Z5793 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7602,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3522⟩,⟨⟨(R u22 Z1097 22),(R Z4999 u124 124),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1986,(R Z6672 u64 64),Z1986,Z1986⟩,⟨(R Z2781 u126 126),(R Z7822 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4461 u26 26) u90 90) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1407,(R (R Z5593 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2223 43),(R Z6973 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z605,(R Z4772 u8 8),Z605,Z605⟩,⟨Z1602,(R Z5696 u126 126),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7427,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z989,(R (R Z4874 u8 8) u126 126),Z989,Z989⟩,⟨(R u107 Z1819 107),(R Z5854 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z7674,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩,⟨⟨(R u22 Z1113 22),Z5036,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2046,Z6784,Z2046,Z2046⟩,Z2818,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1177 87),(R Z5045 u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,(R Z6792 u64 64),Z2051,Z2051⟩,(R u87 Z2823 87)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4480,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1412,(R (R Z5598 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6978 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u45 Z633 45),(R Z4777 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1610,Z5710,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7444,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩,⟨⟨Z994,(R (R Z4880 u8 8) u124 124),Z994,Z994⟩,⟨Z1840,(R Z5867 u124 124),Z1840,Z1840⟩,⟨Z2628,Z7682,Z2628,Z2628⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4012 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1195 87),(R (R Z5239 u26 26) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2081,Z6833,Z2081,Z2081⟩,(R Z2861 u64 64)⟩,⟨⟨Z348,(R Z4582 u126 126),Z348,Z348⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5615 u26 26) u90 90) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2249 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3067⟩,⟨⟨(R Z746 u16 16),(R (R Z4797 u8 8) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5747 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z7479,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3412⟩,⟨⟨Z1017,(R (R Z4903 u8 8) u126 126),Z1017,Z1017⟩,⟨Z1885,Z6298,Z1885,Z1885⟩,⟨(R Z2675 u124 124),Z7760,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4224,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1237 87),Z5276,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2099,Z6874,Z2099,Z2099⟩,Z2882⟩,⟨⟨Z474,Z4676,Z474,Z474⟩,⟨Z1506,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z7102,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 Z828 80),(R Z4841 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5773,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2519 113),Z7571,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩,⟨⟨Z1034,(R (R Z4982 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1949,(R Z6446 u64 64),Z1949,Z1949⟩,⟨Z2731,Z7789,Z2731,Z2731⟩,Z3767⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4440 u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1306,(R Z5360 u124 124),Z1306,Z1306⟩,⟨Z2203,(R (R Z6945 u64 64) u70 70),Z2203,Z2203⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z558 107),(R Z4739 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,(R Z5661 u126 126),Z1573,Z1573⟩,⟨(R u45 Z2330 45),Z7413,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨Z936,(R Z4863 u8 8),Z936,Z936⟩,⟨Z1775,Z5813,Z1775,Z1775⟩,⟨(R u113 Z2551 113),Z7618,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3557⟩,⟨⟨(R u22 Z1102 22),(R Z5010 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1994 u70 70),(R Z6725 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2786 u86 86) u126 126),Z7833,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1181 87),(R Z5049 u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,Z6802,Z2057,Z2057⟩,Z2834⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4520,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1420,(R (R Z5603 u26 26) u90 90),Z1420,Z1420⟩,⟨(R u107 Z2234 107),(R Z6995 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4782 u8 8) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1614,Z5716,Z1614,Z1614⟩,⟨Z2435,(R Z7452 u64 64),Z2435,Z2435⟩,Z3351⟩,⟨⟨Z998,(R (R Z4886 u8 8) u124 124),Z998,Z998⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨Z2646,Z7733,Z2646,Z2646⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4040 u8 8) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1199 87),(R (R Z5243 u26 26) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2085,Z6846,Z2085,Z2085⟩,Z2867⟩,⟨⟨(R u80 Z388 80),Z4592,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1466,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R Z7027 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z776,(R (R (R Z4828 u8 8) u26 26) u90 90),Z776,Z776⟩,⟨Z1653,Z5755,Z1653,Z1653⟩,⟨(R u113 Z2507 113),(R Z7485 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩,⟨⟨Z1021,Z4933,Z1021,Z1021⟩,⟨Z1889,Z6404,Z1889,Z1889⟩,⟨(R Z2680 u124 124),Z7772,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4244 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1253 u86 86),(R Z5304 u124 124),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6883 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2886⟩,⟨⟨(R u78 Z498 78),Z4692,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1515,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1515,Z1515⟩,⟨(R u109 Z2314 109),(R Z7144 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4848 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,(R Z5784 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z7577 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨Z1040,(R (R Z4987 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1962,Z6545,Z1962,Z1962⟩,⟨Z2748,(R Z7793 u64 64),Z2748,Z2748⟩,Z3794⟩⟩,⟨⟨⟨Z186,(R (R Z4450 u26 26) u90 90),Z186,Z186⟩,⟨Z1365,(R Z5387 u124 124),Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R Z6962 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2949⟩,⟨⟨(R Z586 u16 16),(R Z4745 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1579,(R Z5669 u124 124),Z1579,Z1579⟩,⟨(R u45 Z2335 45),Z7419,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3299⟩,⟨⟨Z960,(R Z4867 u8 8),Z960,Z960⟩,⟨Z1781,(R Z5830 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z7654,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3578⟩,⟨⟨(R u22 Z1106 22),Z5014,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2006,Z6742,Z2006,Z2006⟩,⟨Z2793,(R Z7839 u64 64),Z2793,Z2793⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1185 87),(R Z5056 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2066,Z6811,Z2066,Z2066⟩,Z2844⟩,⟨⟨(R u87 Z332 87),(R Z4544 u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1431,(R (R Z5607 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u107 Z2240 107),(R Z7002 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z664 109),(R Z4789 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1618 87),Z5728,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7457,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z1003,(R Z4894 u8 8),Z1003,Z1003⟩,⟨Z1859,(R Z6052 u70 70),Z1859,Z1859⟩,⟨Z2650,Z7744,Z2650,Z2650⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4070 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1214 22),Z5253,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2090,(R Z6855 u64 64),Z2090,Z2090⟩,Z2873⟩,⟨⟨Z398,(R Z4612 u124 124),Z398,Z398⟩,⟨Z1477,(R (R Z5628 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z4832 u8 8) u26 26) u90 90),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1665 80),Z5761,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2511 113),Z7527,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩,⟨⟨Z1026,Z4942,Z1026,Z1026⟩,⟨(R u109 Z1918 109),Z6416,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z7780,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4422 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1278 u26 26),Z5309,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6936 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2890⟩,⟨⟨(R u43 Z519 43),(R Z4712 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,(R (R Z5649 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z7261,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4852 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5789,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7599,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩,⟨⟨(R u87 Z1083 87),Z4991,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1970,(R Z6599 u64 64),Z1970,Z1970⟩,⟨Z2755,Z7804,Z2755,Z2755⟩,Z3816⟩⟩,⟨⟨⟨Z192,(R (R (R Z4458 u26 26) u90 90) u124 124),Z192,Z192⟩,⟨Z1385,(R (R Z5588 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2218 43),(R Z6967 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2960⟩,⟨⟨(R Z591 u16 16),(R Z4750 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1591,Z5682,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7424,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u87 Z980 87),(R Z4871 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1807,(R Z5844 u124 124),Z1807,Z1807⟩,⟨(R u49 Z2576 49),Z7667,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3610⟩,⟨⟨(R u22 Z1110 22),Z5031,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2021,Z6779,Z2021,Z2021⟩,⟨Z2815,(R Z7847 u64 64),Z2815,Z2815⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1189 87),(R (R Z5235 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2077,Z6820,Z2077,Z2077⟩,Z2852⟩,⟨⟨(R u87 Z336 87),Z4568,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1444,(R (R Z5611 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2245 43),(R Z7006 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4793 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1627,(R Z5741 u126 126),Z1627,Z1627⟩,⟨(R u80 Z2480 80),Z7469,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3382⟩,⟨⟨Z1007,(R (R Z4898 u8 8) u124 124),Z1007,Z1007⟩,⟨Z1876,(R Z6068 u70 70),Z1876,Z1876⟩,⟨Z2654,Z7754,Z2654,Z2654⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4202 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1232 87),(R Z5266 u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2094,Z6870,Z2094,Z2094⟩,Z2878⟩,⟨⟨(R u65 Z440 65),Z4636,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1493,Z1493⟩,⟨(R u45 Z2300 45),Z7072,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u80 Z1670 80),(R Z5766 u126 126),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2515 113),(R Z7551 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨Z1030,(R Z4949 u124 124),Z1030,Z1030⟩,⟨(R u109 Z1931 109),Z6430,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z7784,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3762⟩⟩,⟨⟨⟨Z161,(R (R Z4428 u26 26) u90 90),Z161,Z161⟩,⟨(R Z1301 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,(R Z6940 u70 70),Z2177,Z2177⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z542 107),(R Z4732 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u22 Z1534 22),Z5653,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2325 109),Z7406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3238⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4857 u8 8) u126 126),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1770,(R Z5794 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z7604 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩,⟨⟨(R u22 Z1098 22),(R Z5000 u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1990,(R Z6716 u70 70),Z1990,Z1990⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7826 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1408,(R (R Z5594 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R Z6974 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u80 Z608 80),(R Z4773 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u87 Z1603 87),(R Z5699 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7428,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3317⟩,⟨⟨Z990,(R Z4875 u8 8),Z990,Z990⟩,⟨(R u107 Z1827 107),(R (R Z5860 u124 124) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),Z7675,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨(R u22 Z1114 22),(R Z5040 u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2047,Z6786,Z2047,Z2047⟩,Z2819,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1178 87),Z5046,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z6794,Z2052,Z2052⟩,(R u87 Z2828 87)⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨Z1413,(R (R Z5599 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R (R Z6981 u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u45 Z634 45),(R Z4779 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1611,Z5713,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7447,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨Z995,(R Z4882 u8 8),Z995,Z995⟩,⟨Z1843,(R Z5868 u126 126),Z1843,Z1843⟩,⟨Z2633,(R Z7684 u64 64),Z2633,Z2633⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4016 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1196 87),(R (R Z5240 u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2082,Z6842,Z2082,Z2082⟩,(R Z2864 u64 64)⟩,⟨⟨(R u80 Z384 80),(R Z4584 u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5616 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R Z7022 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z747 u16 16),(R Z4798 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5748 u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z7480,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3413⟩,⟨⟨Z1018,(R (R Z4924 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1886,Z6314,Z1886,Z1886⟩,⟨(R Z2676 u124 124),(R Z7765 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4232,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1244,Z5277,Z1244,Z1244⟩,⟨Z2101,Z6875,Z2101,Z2101⟩,Z2883⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4680,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1507,(R (R Z5642 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z7132,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4843 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5777 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z7572,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩,⟨⟨Z1036,(R (R Z4983 u26 26) u90 90),Z1036,Z1036⟩,⟨Z1955,Z6458,Z1955,Z1955⟩,⟨Z2734,(R Z7790 u64 64),Z2734,Z2734⟩,Z3769⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4444 u26 26) u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨Z2204,(R (R Z6958 u64 64) u70 70),Z2204,Z2204⟩,Z2942⟩,⟨⟨Z559,(R Z4741 u8 8),Z559,Z559⟩,⟨Z1575,Z5663,Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z7414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3262⟩,⟨⟨(R Z957 u23 23),(R Z4864 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1778,(R Z5816 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z7624,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3559⟩,⟨⟨(R u22 Z1103 22),Z5011,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1995 u70 70),(R Z6726 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2787,Z7834,Z2787,Z2787⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1182 87),Z5050,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2060,Z6803,Z2060,Z2060⟩,Z2840⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4524,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1422,(R (R Z5604 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u107 Z2235 107),(R Z6997 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4783 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1615 87),(R Z5723 u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2456 u64 64),Z7454,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3352⟩,⟨⟨Z999,(R (R Z4887 u8 8) u126 126),Z999,Z999⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨Z2647,Z7737,Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4044 u8 8) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1200 87),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2086,Z6850,Z2086,Z2086⟩,Z2868⟩,⟨⟨Z389,Z4600,Z389,Z389⟩,⟨Z1467,(R (R Z5624 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2270 107),(R Z7028 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R (R Z4829 u8 8) u26 26) u90 90),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1657 80),(R Z5758 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2508 113),Z7507,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩,⟨⟨Z1022,(R Z4934 u124 124),Z1022,Z1022⟩,⟨Z1890,Z6406,Z1890,Z1890⟩,⟨Z2681,(R Z7775 u64 64),Z2681,Z2681⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4248 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5305 u126 126),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6886 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2887⟩,⟨⟨(R u78 Z503 78),Z4696,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1516,(R (R Z5646 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u109 Z2315 109),(R Z7157 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4849 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z5785,Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z7584,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨Z1042,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1042,Z1042⟩,⟨Z1964,Z6586,Z1964,Z1964⟩,⟨(R u22 Z2749 22),(R Z7795 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3795⟩⟩,⟨⟨⟨Z188,(R (R Z4452 u26 26) u90 90),Z188,Z188⟩,⟨Z1371,Z5389,Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R Z6964 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2952⟩,⟨⟨(R Z587 u16 16),(R Z4746 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R Z5670 u126 126),Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z7420,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3310⟩,⟨⟨(R Z962 u23 23),(R Z4868 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1782,Z5831,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z7655,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3581⟩,⟨⟨(R u22 Z1107 22),(R Z5018 u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2017,Z6743,Z2017,Z2017⟩,⟨Z2795,(R Z7842 u64 64),Z2795,Z2795⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3983 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1186 87),(R (R Z5195 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2072 u8 8),Z6812,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2846⟩,⟨⟨Z333,(R Z4546 u126 126),Z333,Z333⟩,⟨Z1432,(R (R Z5608 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R Z7003 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4790 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1621,(R Z5730 u126 126),Z1621,Z1621⟩,⟨(R (R Z2460 u16 16) u64 64),Z7458,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3372⟩,⟨⟨Z1004,(R (R Z4895 u8 8) u124 124),Z1004,Z1004⟩,⟨Z1862,(R Z6054 u70 70),Z1862,Z1862⟩,⟨Z2651,Z7748,Z2651,Z2651⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4072 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1216 22),(R Z5255 u124 124),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2091,Z6857,Z2091,Z2091⟩,Z2875⟩,⟨⟨(R u80 Z399 80),(R Z4616 u126 126),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1489,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2277 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R (R Z4833 u8 8) u26 26) u90 90),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1666,Z5763,Z1666,Z1666⟩,⟨(R u113 Z2512 113),Z7534,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3439⟩,⟨⟨Z1027,Z4943,Z1027,Z1027⟩,⟨(R u109 Z1924 109),Z6418,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R Z7781 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4423 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1279 u26 26),(R Z5312 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2155,(R Z6937 u70 70),Z2155,Z2155⟩,Z2891⟩,⟨⟨(R u43 Z522 43),(R Z4716 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u22 Z1521 22),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2322 109),Z7399,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z883,(R Z4854 u8 8),Z883,Z883⟩,⟨Z1756,Z5790,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7600,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩,⟨⟨(R Z1093 u86 86),Z4992,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1975,(R Z6600 u64 64),Z1975,Z1975⟩,⟨Z2763,(R Z7807 u64 64),Z2763,Z2763⟩,Z3818⟩⟩,⟨⟨⟨Z193,(R (R (R Z4459 u26 26) u90 90) u124 124),Z193,Z193⟩,⟨Z1388,(R (R Z5589 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u43 Z2221 43),(R Z6968 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2963⟩,⟨⟨(R u80 Z602 80),(R Z4768 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1598 u23 23),(R Z5685 u126 126),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2360 109),Z7425,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z982,(R Z4872 u8 8),Z982,Z982⟩,⟨(R u107 Z1815 107),(R Z5845 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),Z7669,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩,⟨⟨(R u22 Z1111 22),Z5032,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2043,Z6781,Z2043,Z2043⟩,⟨Z2816,(R Z7848 u64 64),Z2816,Z2816⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z3999 u8 8) u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1190 87),(R (R Z5236 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,Z6823,Z2078,Z2078⟩,Z2853⟩,⟨⟨(R u87 Z340 87),Z4572,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1447,(R (R Z5612 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2246 43),(R (R Z7008 u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4794 u8 8),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1630,Z5742,Z1630,Z1630⟩,⟨(R u80 Z2481 80),Z7474,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3384⟩,⟨⟨Z1008,(R (R Z4899 u8 8) u126 126),Z1008,Z1008⟩,⟨Z1879,(R Z6086 u70 70),Z1879,Z1879⟩,⟨Z2661,Z7755,Z2661,Z2661⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4203 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1233 87),Z5270,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2096,Z6871,Z2096,Z2096⟩,Z2879⟩,⟨⟨Z455,(R Z4640 u124 124),Z455,Z455⟩,⟨Z1494,(R (R Z5637 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u45 Z2301 45),Z7077,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R (R Z4837 u8 8) u26 26) u90 90),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u80 Z1671 80),Z5767,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2516 113),Z7558,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩,⟨⟨Z1031,(R (R Z4979 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u109 Z1936 109),Z6434,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),(R Z7786 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4430 u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1302 u90 90),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,(R Z6941 u70 70),Z2178,Z2178⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z548 107),(R Z4734 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u78 Z1548 78),Z5654,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2326 109),Z7408,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3239⟩,⟨⟨(R Z932 u86 86),(R Z4858 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1771,Z5798,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z7608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩,⟨⟨(R u22 Z1099 22),Z5004,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1991 u70 70),(R Z6718 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2783 u86 86),(R Z7829 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4463 u26 26) u90 90) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1409,Z1409⟩,⟨(R u43 Z2225 43),(R Z6975 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z615,(R Z4774 u8 8),Z615,Z615⟩,⟨Z1605,(R Z5700 u126 126),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7429,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3318⟩,⟨⟨Z991,(R Z4876 u8 8),Z991,Z991⟩,⟨(R u107 Z1828 107),(R Z5862 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R Z7677 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩,⟨⟨(R u22 Z1115 22),Z5042,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,(R u87 Z2820 87),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21902 ok21902)
