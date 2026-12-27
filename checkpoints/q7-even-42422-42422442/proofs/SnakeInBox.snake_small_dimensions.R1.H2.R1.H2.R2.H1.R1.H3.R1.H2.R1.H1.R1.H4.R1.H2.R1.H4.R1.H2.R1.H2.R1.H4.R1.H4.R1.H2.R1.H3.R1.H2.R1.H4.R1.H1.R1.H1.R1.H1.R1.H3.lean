import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s12590 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416606373) (lf 8121131065) (lf 8053850188)) (node (lf 43433863553039) (lf 106115624272048) (lf 3408183) (lf 6789167508031340363788)) (node (lf 10551960982613777399830) (lf 6510288981) (lf 819734305340571664) (lf 11811651632)) (node (lf 33538124898317) (lf 7449960491) (lf 131949449314344) (lf 855777391849996330))) (node (node (lf 2483200005) (lf 93696104730989123407757334) (lf 8523817025) (lf 8456700000)) (node (lf 44533509398537) (lf 44535120437257) (lf 3178857) (lf 6272631653468280750094)) (node (lf 10773348923201055662114) (lf 1925349) (lf 1080943083862753296) (lf 129755123646526)) (node (lf 95119232770189) (lf 1957999) (lf 102261024309294) (lf 1071953475719888944))) (node (node (lf 9597689991) (lf 12953526425) (lf 3318163) (lf 6272631650169745866760)) (node (lf 1220629) (lf 59928820162573) (lf 3277173) (lf 93468420816916)) (node (lf 31339370061863) (lf 15906709733) (lf 900806795214782494) (lf 8707691955289546227748)) (node (lf 61027123601455) (lf 7584211025) (lf 8456699950) (lf 936856480001851452))) (node (node (lf 900803498022609030) (lf 34638576148527) (lf 3162407) (lf 1071931485487333384)) (node (lf 10671546503) (lf 132505178595473) (lf 13087211616) (lf 129753378816036)) (node (lf 89462576903014139050622984) (lf 16577781927) (lf 102261024309288) (lf 855775192826740774)) (node (lf 91882494649641645491191848) (lf 1085498367919587536) (lf 102263038115898) (lf 91882494649641645491191848)))) (node (node (node (lf 77978150488493595035746308) (lf 12416491669) (lf 8389615675) (lf 8322482252)) (node (lf 927820697673220230) (lf 565315) (lf 3244349) (lf 8707655913298387664908)) (node (lf 12751986830) (lf 8120967257) (lf 864770301748576272) (lf 104465550524466)) (node (lf 26941055082509) (lf 1941613) (lf 8456699944) (lf 1062942977796046890))) (node (node (lf 11074084997) (lf 105015642841255) (lf 8389599345) (lf 131949852065904)) (node (lf 97316510998665) (lf 114912455614601) (lf 3309929) (lf 765690006005432334)) (node (lf 1026915284114751620) (lf 1990891) (lf 83569326850072) (lf 6272640672762163413028)) (node (lf 130304007577765) (lf 110620845065368920025317422) (lf 105561572507694) (lf 8781713125362212110384))) (node (node (lf 10134610055) (lf 33539064487979) (lf 3293461) (lf 747672308961034248)) (node (lf 10268876947) (lf 131405666967695) (lf 3449251) (lf 747678906030800916)) (node (lf 57728185999399) (lf 16443613413) (lf 1080950780309930014) (lf 1044925280483246116)) (node (lf 61026049810471) (lf 7584161841) (lf 100063880314934) (lf 1044949469739221052))) (node (node (lf 9597722763) (lf 34638307647519) (lf 3326247) (lf 93467883945996)) (node (lf 10330573028832560988180) (lf 131955422724240) (lf 13087244408) (lf 127554489745446)) (node (lf 837764100167843978) (lf 108807751488355205487820872) (lf 105561572507688) (lf 1062940778772791334)) (node (lf 91882494649641645356941328) (lf 1085497268139327664) (lf 105561572769856) (lf 91882494649641645356941328)))) (node (node (node (lf 1138823) (lf 101167016476820) (lf 8523735103) (lf 8053850196)) (node (lf 26939175854093) (lf 97926681079912863791333380) (lf 3260741) (lf 936825693676208140)) (node (lf 352291) (lf 794719) (lf 927820696129224720) (lf 129754720993336)) (node (lf 59926672416781) (lf 68726792233005) (lf 94566456492076) (lf 8707908131370195288106))) (node (node (lf 13221601413) (lf 9076653869361651826838) (lf 8389533761) (lf 666607515668217864)) (node (lf 936845489248256140) (lf 128107668971721) (lf 3244397) (lf 828740400788733966)) (node (lf 100066766635142) (lf 7315726437) (lf 83571340214296) (lf 6494019616045590200356)) (node (lf 1062946280693907620) (lf 131407344877774) (lf 131948912312366) (lf 1044936275599523896))) (node (node (lf 1122313) (lf 12752216242) (lf 3490073) (lf 801715504489578504)) (node (lf 1220741) (lf 1071971074416623758) (lf 3383707) (lf 936830091722719252)) (node (lf 57727649128485) (lf 15369543845) (lf 105557411610664) (lf 8707718976887310499876)) (node (lf 91277957943850287122137102) (lf 132507192107185) (lf 100063880609846) (lf 1062977062656868412))) (node (node (lf 9887797105876965343236) (lf 106115691405471) (lf 3326251) (lf 129751768203276)) (node (lf 101715094446217) (lf 12544182333624451366932) (lf 79167924535312) (lf 101166478721066)) (node (lf 1053944578863022218) (lf 108807751488355205353373736) (lf 8322121768) (lf 792726996932493354)) (node (lf 132504104607889) (lf 13724936103172250681444) (lf 105561572966464) (lf 132504104607889)))) (node (node (node (lf 2483101701) (lf 134152767963284) (lf 8523849825) (lf 131949449314400)) (node (lf 44533509398543) (lf 125357547602052) (lf 3391829) (lf 8707908114877520871436)) (node (lf 1400995) (lf 843877) (lf 79173159485456) (lf 15570108476)) (node (lf 59927477723149) (lf 1080994218402152620) (lf 837769590141796398) (lf 882802288551755824))) (node (node (lf 1105927) (lf 66524279136281) (lf 8120967233) (lf 9127297032)) (node (lf 10134659219) (lf 8560226109437932765320) (lf 3342703) (lf 1044913185855340558)) (node (lf 26940786663461) (lf 7315693637) (lf 86869740421150) (lf 8707628904894762926116)) (node (lf 26941189349391) (lf 62129856946257) (lf 131949449314350) (lf 1044939574134423612))) (node (node (lf 684626317392527492) (lf 1423172670715281452) (lf 3195173) (lf 882780298319200264)) (node (lf 10671562903) (lf 53331750395921) (lf 107215269396544) (lf 96768029491236)) (node (lf 31339370061833) (lf 7449927719) (lf 8053440552) (lf 9002803832771928522790)) (node (lf 35737416572945) (lf 132507057856721) (lf 102262903668794) (lf 1099008059235991612))) (node (node (lf 11611021453) (lf 1581121) (lf 3244337) (lf 8560027917512914272268)) (node (lf 2080595987) (lf 1777815) (lf 79173159026704) (lf 114360618450986)) (node (lf 59926672416811) (lf 131957033566408) (lf 131948912312360) (lf 828755793951522858)) (node (lf 11289920813158002606098) (lf 16443654372) (lf 109959484899400) (lf 11289920813158002606098))))) (node (node (node (node (lf 155653) (lf 12416606357) (lf 66528306077753) (lf 8322285644)) (node (lf 25840603750407) (lf 12953567416) (lf 3424567) (lf 765688906493804556)) (node (lf 10551960982613777367054) (lf 5973385289) (lf 864770299735310352) (lf 127555160834096)) (node (lf 59927477723179) (lf 16040960235) (lf 131949717749800) (lf 882798990016872490))) (node (node (lf 4630683653) (lf 101717107957927) (lf 8523751521) (lf 8456732768)) (node (lf 79724190736521) (lf 57729259970569) (lf 3211625) (lf 738668408241160206)) (node (lf 88255274378863047984037892) (lf 1990885) (lf 79173159682064) (lf 129755526299716)) (node (lf 130303739125925) (lf 69826438094895) (lf 105559559241774) (lf 1098975073886765104))) (node (node (lf 10134560903) (lf 1531963) (lf 3350935) (lf 738665109706276872)) (node (lf 46730922074117) (lf 59928551661581) (lf 3309941) (lf 9932603412)) (node (lf 26940786663433) (lf 16443580645) (lf 86869472444446) (lf 855774093315112996)) (node (lf 61026184060943) (lf 7584210993) (lf 8456732718) (lf 1044942872669356092))) (node (node (lf 900803498022609028) (lf 69823216705591) (lf 3211559) (lf 1098953083654209544)) (node (lf 12282224791) (lf 132505178546321) (lf 13087244384) (lf 93469628776486)) (node (lf 89464347826477860678582280) (lf 15503777959) (lf 105559559241768) (lf 882796790993616934)) (node (lf 91882494582086001678942224) (lf 1085498367919587504) (lf 1080969471202164800) (lf 91882494582086001678942224)))) (node (node (node (lf 1106053) (lf 16443187365) (lf 8389566573) (lf 8456699980)) (node (lf 927828394321764490) (lf 1614019) (lf 3350935) (lf 828739301277106188)) (node (lf 104464276177038) (lf 6510288921) (lf 1080943082922934288) (lf 129754318340146)) (node (lf 59926672416805) (lf 68727060930637) (lf 8456732712) (lf 1071950177185005610))) (node (node (lf 13221568645) (lf 135802505322663) (lf 8389599329) (lf 8456732792)) (node (lf 114908697043081) (lf 128107132035269) (lf 3342697) (lf 8707628892800135020558)) (node (lf 30239724216359) (lf 1925283) (lf 83570937462808) (lf 747687702123823140)) (node (lf 130304007577741) (lf 110621361578709332567638062) (lf 1080973869248479278) (lf 9003074054247129382960))) (node (node (lf 11208351879) (lf 34638576115755) (lf 3375385) (lf 8707610875103090622472)) (node (lf 1220755) (lf 130855844044998) (lf 3187075) (lf 792714902304587796)) (node (lf 57727112241161) (lf 15906676901) (lf 86869741076510) (lf 1062939679261163556)) (node (lf 61026049810447) (lf 7583965233) (lf 100063611977782) (lf 1062963868517138492))) (node (node (lf 11476770955) (lf 69823216672815) (lf 3457321) (lf 96766418878476)) (node (lf 84628054252196339615170568) (lf 696403) (lf 13087260792) (lf 129753513033766)) (node (lf 1053944578930204834) (lf 108807751488355205487820840) (lf 109959484866600) (lf 1071947978161750054)) (node (lf 106114751766673) (lf 7852679219) (lf 1080969471739166784) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 134152768077988) (lf 115457101795695841518534718) (lf 8322285652)) (node (lf 44531361898509) (lf 97926681115941660810297348) (lf 3293509) (lf 1044912086343712780)) (node (lf 417827) (lf 1040479) (lf 927820696397660176) (lf 12751192124)) (node (lf 33538124849165) (lf 110016824881924623630630956) (lf 94566322470956) (lf 9003056036550084984874))) (node (node (lf 11074183301) (lf 1515577) (lf 8389402689) (lf 90169080578056)) (node (lf 936845489248256136) (lf 119311039013001) (lf 3342701) (lf 855761998687207438)) (node (lf 126456052375714) (lf 7852597349) (lf 83571206193176) (lf 6789167521225479897124)) (node (lf 1062944631225090188) (lf 1974385) (lf 8053850158) (lf 1062950674377441336))) (node (node (lf 22541666230281) (lf 12752216234) (lf 3359007) (lf 828737102253850632)) (node (lf 2080579607) (lf 130855776862350) (lf 3441023) (lf 1062930883168141332)) (node (lf 31338833158153) (lf 1892455) (lf 5100650536) (lf 8707908128071660404772)) (node (lf 35737416622121) (lf 132507192074449) (lf 100064014827574) (lf 1071984262045827132))) (node (node (lf 9731940491) (lf 106115691372703) (lf 3457327) (lf 6272631652368769122316)) (node (lf 828746454143238280) (lf 12544308436063486623764) (lf 79169937801232) (lf 11408998442)) (node (lf 1417261) (lf 131957033582820) (lf 8456339496) (lf 8560081977201117233194)) (node (lf 105564995944592) (lf 13724918087124272316500) (lf 105561572999232) (lf 105564995944592)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 8523849793) (lf 131949717749856)) (node (lf 26939175837705) (lf 13893181639) (lf 3318163) (lf 666610814203101198)) (node (lf 1466531) (lf 876647) (lf 79173293703184) (lf 15838576700)) (node (lf 97318390292645) (lf 131957302050988) (lf 100062001020974) (lf 936845484885508144))) (node (node (lf 1006706695) (lf 12953526455) (lf 7584096321) (lf 114358336749576)) (node (lf 12013707411) (lf 8560262142083443753096) (lf 3482023) (lf 1062927584633257998)) (node (lf 31338833174565) (lf 7315693605) (lf 864777994169073694) (lf 792723698397610020)) (node (lf 61026184060971) (lf 62129856946225) (lf 131949717749806) (lf 1062953972912341052))) (node (node (lf 7379382255801213173892) (lf 11658900736126696767532) (lf 3227941) (lf 936823494652952584)) (node (lf 12282175639) (lf 62127843385361) (lf 107215269593152) (lf 101166076067876)) (node (lf 57728186064937) (lf 16040927463) (lf 8321876008) (lf 801731997163995174)) (node (lf 62126769446953) (lf 132507057856689) (lf 102263037886522) (lf 62126769446953))) (node (node (lf 11610988677) (lf 4362592305) (lf 3326257) (lf 8707601870102859120652)) (node (lf 2080595979) (lf 1630359) (lf 79173293244432) (lf 127554758180906)) (node (lf 33538124898341) (lf 1925227) (lf 8053850152) (lf 8560118005998136262698)) (node (lf 12550856883) (lf 8121147447) (lf 109959216627784) (lf 12550856883))))) (node (node (node (node (lf 90119) (lf 16443187379) (lf 8121032761) (lf 131949449314380)) (node (lf 87420906365063) (lf 12953567408) (lf 3473719) (lf 8707628891700623392780)) (node (lf 10671538318) (lf 8120901717) (lf 8855301925681393827856) (lf 129754184122416)) (node (lf 59926403964941) (lf 15906726059) (lf 131949851967528) (lf 936842186350624810))) (node (node (lf 4630814725) (lf 105015777091751) (lf 8523751489) (lf 131949717815408)) (node (lf 114908697059469) (lf 57729796874249) (lf 3228009) (lf 8707601871202370748430)) (node (lf 10773348921001831055364) (lf 1925351) (lf 79173293899792) (lf 129757942218856)) (node (lf 130303739125901) (lf 110621361578709332567834702) (lf 1080969471201902638) (lf 8707908134668730171440))) (node (node (lf 11208302727) (lf 34638710399027) (lf 3293449) (lf 8707601867903835865096)) (node (lf 10182981044251920580612) (lf 1695823) (lf 3252619) (lf 129752305074196)) (node (lf 57727649128487) (lf 15638241477) (lf 86869740879902) (lf 882795691481989156)) (node (lf 34637770743847) (lf 7584194665) (lf 837769592691966006) (lf 1062957271447273532))) (node (node (lf 1006739467) (lf 69823216705583) (lf 3227943) (lf 639588116927201292)) (node (lf 12282159239) (lf 114912791167120) (lf 10939777120) (lf 101166210285606)) (node (lf 32438747504683) (lf 1908841) (lf 1080969471201902632) (lf 936839987327369254)) (node (lf 91882494649641645491191824) (lf 1085498367919390896) (lf 105561170116672) (lf 91882494649641645491191824)))) (node (node (node (lf 1138821) (lf 16443187349) (lf 8389566525) (lf 8456732748)) (node (lf 927828394321764486) (lf 46734412161093) (lf 3195205) (lf 8707691942095406694412)) (node (lf 303139) (lf 8120901657) (lf 927820694518611984) (lf 12348522552)) (node (lf 33538393350157) (lf 68727060930605) (lf 94566053838892) (lf 1098971775351881770))) (node (node (lf 10000375941) (lf 7010591510958326464662) (lf 8389599297) (lf 630578718649188360)) (node (lf 114910844559501) (lf 114912455598217) (lf 3178861) (lf 792711603769704462)) (node (lf 88859811084653856798556166) (lf 8929278100447367282850) (lf 83570937561112) (lf 8707610890496253411364)) (node (lf 130303739076749) (lf 110621361578709332299202606) (lf 131948912148526) (lf 882806686598266936))) (node (node (lf 13355835527) (lf 105015911276715) (lf 3408153) (lf 765686707470549000)) (node (lf 10268876933) (lf 114363102445710) (lf 3219847) (lf 855765297222090772)) (node (lf 31339370061861) (lf 16443547845) (lf 86869875294238) (lf 1071946878650122276)) (node (lf 61026049777679) (lf 132507192107241) (lf 100063880413238) (lf 1071971067906097212))) (node (node (lf 11476787339) (lf 69823216607263) (lf 3162411) (lf 101164465455116)) (node (lf 10330573028832560988168) (lf 64327135043605) (lf 13087260796) (lf 96768432144426)) (node (lf 1053936882281627786) (lf 108807456308923179341512744) (lf 131948912148520) (lf 1098969576328626214)) (node (lf 132504104607917) (lf 16443662515) (lf 1080969472141819968) (lf 132504104607917)))) (node (node (node (lf 1204363) (lf 134152768077972) (lf 8523849849) (lf 8456503380)) (node (lf 26939175854089) (lf 109964384813188) (lf 3342661) (lf 1062926485121630220)) (node (lf 1351843) (lf 778271) (lf 1080943082923098128) (lf 13153894460)) (node (lf 59927477723173) (lf 110016382146554406048989228) (lf 94566456688684) (lf 9003074050948594499626))) (node (node (lf 13221666949) (lf 31339772715033) (lf 8121098337) (lf 93467615510536)) (node (lf 936845489248239752) (lf 128107132035209) (lf 3162479) (lf 882783596854083598)) (node (lf 126455045701766) (lf 7047258181) (lf 83571340410904) (lf 765702100633337892)) (node (lf 1062946280693858444) (lf 62129856946281) (lf 8322285614) (lf 1071957873766400056))) (node (node (lf 40134926082057) (lf 12550815914) (lf 3490079) (lf 8707691939896383438856)) (node (lf 3691192343) (lf 44535523155985) (lf 100063880069155) (lf 91270471270436)) (node (lf 57728185999397) (lf 7449944167) (lf 6442827816) (lf 765703200144965670)) (node (lf 26941189333009) (lf 132507192074417) (lf 100064014860342) (lf 1099005860212703292))) (node (node (lf 11610988683) (lf 105015911309471) (lf 3178801) (lf 6493992581253686394892)) (node (lf 972878684850667668) (lf 1777863) (lf 79171279978512) (lf 104465013653546)) (node (lf 26941055131685) (lf 128108541542600) (lf 8053751848) (lf 8707655929791062081578)) (node (lf 131954281685164) (lf 13724936101522781798484) (lf 109957605851208) (lf 131954281685164)))) (node (node (node (lf 2483134469) (lf 31339772796967) (lf 8523817073) (lf 131949851967584)) (node (lf 44531361882121) (lf 1646665) (lf 3440993) (lf 96766553096206)) (node (lf 1351717) (lf 942183) (lf 1080943083460100112) (lf 15972810812)) (node (lf 97318390292621) (lf 130307833233580) (lf 100063880069166) (lf 1044931877553012784))) (node (node (lf 2617319431) (lf 12416639129) (lf 3227907) (lf 127552476479496)) (node (lf 12013723795) (lf 59928820162629) (lf 3178869) (lf 1071934784022216718)) (node (lf 22542605918217) (lf 7852564549) (lf 86869740470302) (lf 8707655926492527198244)) (node (lf 26941189316623) (lf 7584211049) (lf 131949851967534) (lf 1071961172301299772))) (node (node (lf 900799099506311300) (lf 1423205656265465900) (lf 3309861) (lf 1044909887320457224)) (node (lf 10671546515) (lf 101553901283135817486237712) (lf 107215269625920) (lf 11006345252)) (node (lf 57727649128457) (lf 15638257831) (lf 8456093736) (lf 828753594928267302)) (node (lf 62125695639569) (lf 132507057660081) (lf 102262903865402) (lf 62125695639569))) (node (node (lf 774698310208405636) (lf 4362543153) (lf 3162419) (lf 747674507984289804)) (node (lf 1220749) (lf 2023575) (lf 864770297587679248) (lf 129753781469226)) (node (lf 24741897609229) (lf 7449976939) (lf 8322285608) (lf 8707691958588081111082)) (node (lf 12282388627) (lf 8523800631) (lf 109959485063240) (lf 12282388627))))) (node (node (node (node (lf 155655) (lf 12013838485) (lf 113643491687329514818043960) (lf 131949851967564)) (node (lf 711647915559436422) (lf 12953518256) (lf 3506487) (lf 792710504258076684)) (node (lf 12751986838) (lf 5973385241) (lf 864770301614358544) (lf 11945869362)) (node (lf 33538393350181) (lf 16040943787) (lf 8322482216) (lf 1044928579018129450))) (node (node (lf 9463472261) (lf 135802102669479) (lf 8523620417) (lf 131949852033136)) (node (lf 114908697059465) (lf 128107132035271) (lf 3260777) (lf 747675607495917582)) (node (lf 10773348923200854310916) (lf 1990887) (lf 79173293932560) (lf 134156257230956)) (node (lf 97318390243469) (lf 110621361578709332567834670) (lf 105561169854510) (lf 8781695110963702595632))) (node (node (lf 13355786375) (lf 34638710399019) (lf 3244301) (lf 6494001586253917896712)) (node (lf 1243039678052057092) (lf 61028331806735) (lf 3408249) (lf 738671706776043540)) (node (lf 31338833174537) (lf 15638241445) (lf 86869875097630) (lf 936838887815741476)) (node (lf 25841409253391) (lf 7584194609) (lf 100063880249398) (lf 1071964470836232252))) (node (node (lf 2885804043) (lf 69823216705567) (lf 3309863) (lf 90169349013516)) (node (lf 1253401) (lf 1080978823360086160) (lf 13087260768) (lf 11140562982)) (node (lf 90068884478223274941366282) (lf 66527500738601) (lf 105561438289960) (lf 1044926379994873894)) (node (lf 91882494649641645491159056) (lf 1085498367650955440) (lf 105561438552128) (lf 91882494649641645491159056)))) (node (node (node (lf 1204357) (lf 16443023509) (lf 68727329366077) (lf 113257751511118)) (node (lf 9346855575561) (lf 46734412128261) (lf 3227973) (lf 882782497342455820)) (node (lf 319523) (lf 14564270233) (lf 8855364976076177129488) (lf 127555697705016)) (node (lf 59927477755949) (lf 62129722466349) (lf 94566322274348) (lf 8707718980185845383210))) (node (node (lf 11074117765) (lf 9076653869361651925158) (lf 8389533793) (lf 639585917903945736)) (node (lf 792713258540826760) (lf 128106595131529) (lf 3195245) (lf 801718803024461838)) (node (lf 88859811120682653817520134) (lf 1876069) (lf 83571205996568) (lf 9002758795676143108132)) (node (lf 792728653582860428) (lf 131957436268774) (lf 1080977167783411758) (lf 936849882932019256))) (node (node (lf 11208417415) (lf 104466155454634) (lf 3424537) (lf 792708305234821128)) (node (lf 1253525) (lf 130855844044942) (lf 3416479) (lf 882786895388966932)) (node (lf 26940786647049) (lf 16443547813) (lf 86869875327006) (lf 1098968476816998436)) (node (lf 61027123585039) (lf 132507192107217) (lf 100064014630966) (lf 1098992666072973372))) (node (node (lf 42334217707533) (lf 106115691405495) (lf 3195179) (lf 9395732492)) (node (lf 101715094462601) (lf 12544308436063486623812) (lf 711647914283483152) (lf 97867943788586)) (node (lf 8633913990596238000266) (lf 108807751488355205487591464) (lf 8053686312) (lf 9003074048749571244070)) (node (lf 132503030833297) (lf 68727597867093) (lf 105561438748736) (lf 132503030833297)))) (node (node (node (lf 7158066364012550996100) (lf 134152365310100) (lf 8523849841) (lf 8456699988)) (node (lf 44531361898505) (lf 1026930679425286276) (lf 3244369) (lf 1071933684510588940)) (node (lf 1368227) (lf 1585320401457315920) (lf 79172891050000) (lf 13959299132)) (node (lf 59926403915789) (lf 110016824881924623630434348) (lf 94566456721452) (lf 801737494722134064))) (node (node (lf 13221798021) (lf 66524279136297) (lf 8121098305) (lf 96766150443016)) (node (lf 3422724115) (lf 8560262142083443769540) (lf 3285391) (lf 936826793187835918)) (node (lf 1035927981061849222) (lf 7047258149) (lf 83571340443672) (lf 7010528450110397169700)) (node (lf 26941189349415) (lf 7584211053) (lf 8456503342) (lf 1098979471933276216))) (node (node (lf 79791760605864921497911300) (lf 68723570860077) (lf 3178789) (lf 855758700152324104)) (node (lf 3691241495) (lf 44535388905489) (lf 100063880175670) (lf 93469494558756)) (node (lf 57727112224777) (lf 7047274535) (lf 131948911902760) (lf 792724797909237798)) (node (lf 35737416622097) (lf 132507191877809) (lf 102262635233338) (lf 1071986461069115452))) (node (node (lf 9731940485) (lf 105015844192414) (lf 3211569) (lf 738667308729532428)) (node (lf 972878684850651272) (lf 2023641) (lf 1080943082922639376) (lf 107763548586026)) (node (lf 33538393350187) (lf 131957033582792) (lf 8322187304) (lf 9002803834970951778346)) (node (lf 131953275011216) (lf 13724936103172250566740) (lf 109959216463944) (lf 131953275011216)))) (node (node (node (lf 4630618117) (lf 34638307680295) (lf 8523817057) (lf 8322482272)) (node (lf 44533509398541) (lf 57729796874309) (lf 3514795) (lf 9529950222)) (node (lf 10773096719422698307588) (lf 1892581) (lf 1080943083728535568) (lf 16375513148)) (node (lf 130304007577771) (lf 131957302001836) (lf 864793387331960878) (lf 1062946276330930224))) (node (node (lf 2617368583) (lf 106115288719513) (lf 3252619) (lf 129751499767816)) (node (lf 97866602414227) (lf 44535388872717) (lf 3195253) (lf 1098956382189092878)) (node (lf 57727112241189) (lf 6778560549) (lf 819742001921966110) (lf 828752495416639524)) (node (lf 61026184060967) (lf 62129856913457) (lf 8322482222) (lf 1098982770468175932))) (node (node (lf 900803497552822404) (lf 1564735) (lf 3326245) (lf 1062924286098374664)) (node (lf 12282159251) (lf 132505178595529) (lf 107215269642304) (lf 127554355527716)) (node (lf 57728185999369) (lf 16040911015) (lf 100063880069160) (lf 8707691956389057855526)) (node (lf 62126769446929) (lf 132506789224625) (lf 102263038083130) (lf 62126769446929))) (node (node (lf 25840603766799) (lf 106115691389105) (lf 3359031) (lf 9002758782482003574796)) (node (lf 1212556) (lf 135254427353238) (lf 1080943082922688528) (lf 134151828045866)) (node (lf 59926403964965) (lf 7315742763) (lf 8456503336) (lf 9002839863767970807850)) (node (lf 8929061901273685835922) (lf 8121131113) (lf 131948912312396) (lf 8929061901273685835922))))))
set_option maxRecDepth 524288 in
private def p12590 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc241cc6190c4a1f9620c8626834b01ac0d241f9807e1f92087c10f03f1178601785e0906f0c84236483580d605a2419c347106300bc236482f844a20b61ae81329057109c2bd4829868e209e014846c89db0ad402e44e389da107c27144dd8832179226cc4df09ba106426c45a7808a04da1bfc37f0221168e2d185a9083e169a30dc61b08721892412c35f026516fe20f85be904717042de84350b6d142602581308a07142420c850290430df41ca481f808a04d240ec0450261206e02287fd86ba04d22aec55d0832161e20a857a8abb1ff42c345598aaa157420f85588ad315ec20c85888acf1fe440745638ace15a420c8562903300f44004817808a20561af8134886310ec21284310c45204e21c842d0c450efe1df881186aa0db2407c03f039a20061ac812c8ffb107c2be44fb883e186a27ac4fb09ea106427c47fb86da111e24d846880e30a1c2a8401f803e0a2422380708fd300643ed47e7870a067c22d401d803a1f6a3f2c1bd03c61f9409642af80f203fa14bc6870e76065c3cf402b80560d1415782968d0707c4142463d8c7a1ba409e86de8177086405d81fe8b2f1f9c2cb868302fe19da2cbc1850b2d1f9e34a874b02fa1e22342c6850302064c39c46858d0a05ec33d47dd827e051439d45e1869611b22ecc66902f6199a2cbc1970e69165603480888b270db42c8c49b08bd163e13882848a830b8c2a0458d87221c6a12fc25f0509125624a8288880f0b8c05a41ef86da015c22284a881bb038406e41af836a07bc0d742eb860a101c175436386c6121a295c52b0bc2107c2ec452b882a10ac2ed430982ea062c0c38788856305ec0bf879e85370c24158410185361202031c0d300c60402294c2df07cd0ac6182830d0a510a9e15882a705fd1336295830b0c210a3614682f0834b06943f3446f88de11da262c06b02d912fe25f84c489970d3c1fc44c58b1e164420a858c897f12fc2cb841f0b2512fe21584190b2912e613684b8897709a425cc07f02050c5e0298316892b125422f44b580620a2a239c4030e210d461a88298859b00c414b429b86de0baa0fec2df03f9037e25584a2817f037c05f41fd85360b3206ec0dd002d02fe0fe80be88271f6c25981e886ef037405f422d868a0a5a0fdc1fb04590c5e11a831686e307ac3ee431587fa11ca091c33f02450bce19883708523046440041f982960dda0b3c1190fd1044e08981f8825b043c09641118222059a144c28905210486086812085d70bac1794103862a040a189c313082504960868124823f043408f4009898a0022257c4cd097d1236266848c88b3133422c44ab899a12ba235c4bb08d5122e24584b88937122c255449589161252222c49b088910f626584b4801310f400440d981b2041a3f9c1170fe51f7e08887fc88b704643fd439f822e0e7a0f7c11903dd0a5608c87de826f045c09b4169823205a209ac117026904ce08b81328263045c098428b85160a5214bc28b052d05c608c817082d704640b5416f823205ba0b6c11902d907fe08d81fe889f045c22d4129833604a218bc0d506230c2c18880ed089e0c5a406c02700b1088606a8220898f18b433e814b0d25033611a80d50199101e263840682030c54069810085e30bac17840e981a603a23f3c1190fcd11ce13582fd82560882117c4bb08e508b611682fd045d202e06980cc87df0bac1f782f2847b036c11e8809819e03d2164c2c90115131e1b784c6900f07c414342ef85d60a3417744d1804e01f223fc4d108fd133e12080f289930904143449f85fa1276138810689071324241444f893a1324227449983961e82031c0f701d10186030800b00c511560fd824e84e709cc0718106810b038404240cd860e0bac22a40c9819a032400b445585e603a424c84cf08990d8e24f8454862f0c2c18b4123804a048a1b0c36306c20bfa199c33307fe0daa195c32b064a011409a4451893e1142402c34306e50e661a08398896712cc22c47f386ba1fca401c35f075d20061c2816a8fff0f6c1a0835d06e51ff61c081cb00ce059a22dc35d073d097612e845a8ff701b40b644938936124a3fcc46108ad049e086812686e30ed41b8429385120bb414947f782360c941948137002607fa3fac11b0022005409b832703fd0dc61be8392806b00d41b844a5898a12923f9c04b026d1fc619483ae8fdf07040f047ed877e0daa3f5c4bf099a128a23ec4cb08f9031e1fa80c7043a130a14cc28b053113061ad8372896f124421fc4b70981097621f848904b912ce26684768887110c259446189961182232c43f08c91f9623084cb08e911be266846e825304543f48129063e0c843f247e98016003409a832502d91f9e1c2816c88db04540944449822a0e143ee4441851600dc1a88296843b1104224412f899611b2003c11302920874097800703f11f9609a801102d9111e223848f898a123a3f1c115006e0d4409447e18962114e262845a873f012c09a439b87360c841cf4379822200fc0e3812c811b1344229408b811600440464377807a0d5c09641ef80da0e140b840b183de01e40584085810a041215dc379063e0dda097c357025d0ae615d82f505710dc6145834d05310dbe267849886330dc418c836e85a30a6c16847df870e05c207bc45309a2112a079c0f705f203ca3eec129001a05b23edc10d0245) (ReplayFast.packedGroup 6 0xe3c3fd4007871219d433d85ed005e000c0c181790e020ce40b98833108e1c6438f80070d86008c006870d04021c1c1f58061053a0ffc2bc406187fe0fac01182ed067204441f982a3098618e410e80a9018a039c030400d8e3e0bb42018111053a0a8c31c80a9001904460118339052612dc2bc8493071a0c742548368801b1c7c201805d008a1b9c0a48574800f060c0bc8701108e1c7c0b9802f08da0c7c41987190412081c3868707000e0a7415186390152033c030400787d6100c0c180070c7200341e283190292207c373400d87d6100c19c84a3095e10da003c4030672006c0af800705120e441c783f10fd60c62003c491092610fc25483f1071a0c62001c675071205cc36b800d053a0fdc37b80030de217b4379818f0dda0fd410486c080070e2433a86d7001a0a741fb86f7067215ac37f81730bda1bcc0178833031e103c23686fb0dda0c7c20183f50d82081c37783eb07e212f4261846108fa124c00386e3094e0a24001801b022218d410d85a6894f0e2433a86d7001a0a741fb86f7067215ac37f81730bda20cc37d84030de6103c017818f0dda0fd436082070dde0fac1f8843f094e0af41c786f9063202b40af807d0c6a033c2bd43f590661bec01183f48ad705cc1a7846d005e17b2149c02305250fde33a86d701df05cc3f1400d8cea1b5c1c48173001a1bec41985ec801b003431a86750dae05cc3f186f7054603bc10786ff04121bcc378840f02be15aa077c00d0c6a19d436b81730fc61bdc151801b01de0e2436085ed07eb1f8c37b8339108e1bfc1768293092210fc379840f07ee0fd420183eb0de20804377400d801a03be376818f0de5003633a86d702e600a41c485ed0152003403e4043808603bc02c45ed8bda19bc33481830ce119ee36b86e103061b7214cc031053119ce3398675832a2062339c6fd02f61c6a1ccc3db07310ac61ab82b082fb05f436b81930de505f60c0817d0db9189e10480fe8c3303fc019846c88e71c9c23987248bdb17b437e81810e3517b60cc81850de50ca6194839c8bd705cc2f085e58bca17ac37e81770e3517ae0c781790de51796376870503061c022ccc2ed004602da182c82b0b110bde06e82fe856304b4223836a8503149420c851683a307540e8424b82520a0210fc36f0609007e151801e838b092c0e2821f0b3108c6118830905621dc2118c73b0e9605e439a40db81b6090411e84cf10aa0bdc11845e38b6616dc20a85b48213101408445a582a6051c395410988021f52068c1bf075102e6083810901a202e403682528b2f09c4141458581a220fa25bc33d096d160615e82a1051112de1768293096e0fda2bcc2ed052612dc1f942dd86420eba063c3b9058e0b7205bc3eb016e031a21bc40b07e109161248713048a092c3794425884a10dc2bc8435083a17a2124c24504921bd22b3c35d1079151e2b38124801b0044006805c81e303c407f45458e0204e437345438a86151420a85468a6314c4297c52f082a14b229ac5350856215a28dc51b083e10ac293451b8a36105428c457b8022003402c454d8b2e1a140cc81830ce511c61dd882088771e643a281390ec5044e0898021004a1b3a089c6c700461d12062c0b7018904461f58112800b11a4238812d000a044217ac2fb05ea20221a6c0410b2907761a682cc83b7076c0ec81dd0b49076e27f81db09f910962a6857b084a10ec310457b8c32109c3134579886e17b420f85e2886f108421b84390c3915362f585e48a97153420c854a891b12342c0857b08461622246c48d0afe10742bc448d883e10d42c2433588561054214861c852f0cd40878289091a118a0c8c2970321074609581d0803b054400e42978cea0a5c0c381890d290a5e33a868903260a5a33ac195032e062c34341918cf6064433a8199052d06460c781908cf71cf433d818d0e951fd61fd823701ad1f9612682948423084410a46258c4a10cc3f2428d86060a321f6c0a307d908a6114824d0fea1fdc0b847e58bde109c3154191832219da2f5c5f1084617aa312c5f1083217ba217c51d085e148a29ac535083214ca18ac2350629132e265842f0fc9132e31284230c5503b6029823501d9084626582108f1b1f643c681790f45215e20f85368197025435840bf819602fa40cc17f0de5137e245846885fb050c40c426980ee137a08dc11b0232093a06bc0d704d20bf242ac0cf01fd214e02580868343068442048518f820b0c34842a7854e0dd21b0c361026d213e005807c909b01a41a8c041010d00de01b835085770ad415d40bb8176084a425c069010d0fbe18680d301d508b6155822c860b0c141f74849808201621fcc32106520fe2423c34f034e20c2422c19d1081210e0d5839a908301ac03e483f820e042403480b8899f033c2674231861e009c14082310152011402e47758016003404346ab8e7a0ac43ba46a580f6137e06880fe899b1aec352817b0d550fb6020802700b9038610c821107da07fa05cc0e10172005a158c175056112ee14d84cc82d3035c25d412380da05a2086c10d02450c460298310823b04742cb81950d09136e26d8439084e13aa26dc4db083e137a41ec23b0265208e005801100f9202612088088b73208c2dc85b3083a16c22dcc41f084616e241dc38708b5162e0b4816b001a20da2aec55d0b150dc608c834b070a)) (q (ReplayFast.packedGroup 6 0xc621c8c3910d761f5c3a587c5003212ea1c8c4bf03161b721bdc4bf092a0e443eb80d106f605b21c8c18b0e9a0df4068422382e60e441e3817304460e463eb874b05fa00643fc83aa844705cc11187450e9a0ce41be835905fa06fc231846908c212ac245847506af0e4c153c3a708360782111c17300320eac22b846105fa1c72092c223054e12fc092879f0f420edc1ab856c824b089c15384bf067e088c2b681250e960d5e1c88582867f0d5c39542a7844605cc25182a702e60d7419f873b0f3e1e841db8369081620143d1433f844e0d740b9807909ee0254351880509410a9e3ab87690ed60eec1534227878e0f0c3eb4223892a089c25f82230e761d2c3a6872b07e61a8c0e185530722156a111c227097e0ecc1ab8701024b12fc24a83f3078a13ac092882d105e20d41118250824b006425f809503161ecc3eb87c504fa070c19f81e708f2114c09243c58d5a062c35d43578eae062c3b44227876605cc2518227054f1d5c39587690ed61a9c1d684b30585089e113873b0e9a1a8c04a81c300f213c2113c173076600641e2882f009e0cbc1a187e90942117c22c844308ee0d5c23e404f905a089c1ae8135009e0a9a1e2c4eb086e0cfc086845f08860f141a184a1091e11f63cf87a10f460df423e44a18d76128420586be878b0d742758437021a116423b84df078a0a741ba43c5821a11742228019078a1c0226fc35d026a013c41686ad0d7a0fac359822b84560a9a251c44f0dcd123e04a848e89431af41b486ba886f00643e287ad0f321ad419d827d086d123e086845908ee0cfc00c82c3082609f43da4437812a104a1abc2c3012a1ef413d841285670e1c154c19d098904b602283b4818b0cdc1ab84370942128c2308459025a00043ed40438086017415482b301890ed601380ab09d9009615e8024822b045402587f3017f02fc00b40d185fa137c06842c3812a123a123c3b51021077e1a581a9104d066e0cd883a803f0cc4161801e83a7074c12381d703be155a0e9c27903a6076a2a8c17300f909862ed85cf04c216da0e2c0030389153600186c48a8f000c38d418983121b72274c71b09d21b72194c323065114b638e81c90de513e6327808f0d590e061c0803d06b2072409684df074d13ce0eb855681bf0ed406f40d186b20342063c01b018d0c1e00c8306881f006c207401d866e0072275c031045902e608d80b886c30b1c0e6836087471ed43bc81cb0d6102061d1808089d3065c33744e78b9e15fc09585b688671f243a3813f0ec910c6218861b0866106c30e44e38866145a24cc6c30e2a0bb438f41bd837a1b9a0e8c6ad09321dc2040c08103a10e2e1c586e68613138c38641b183620c22271c27d0e01138609c874689bb059425344db89b613743a481990cf113760ca81970d25136e34c875303261f4226cc779038e1ac2182c56309b20c12213c4db0872109c2e044db8b6e10842d944d9887210842bf44c38a12207405741ef807a0d5c0f744bd8f16070c354417582ea12f40bd81870dd912f636c81770dad05d636e86f302ea1c02184c4bf046308c418484bd02ee063c39c44bd8e7a060c398430984620c240ca86aa82df01ac0b744bb867e151a170c3e907c60c7c19082e1076112e60de875480bf0b8c02f44b780061c42253c0030df90bfe25382ff0dc9129e253870f02761b7a253c13f02921b6a1c5c63d027e052c31943278e1a18e40af871884930c9c3f8424789ee13cc1c584f8848b092412284a7048e1bba237c77f07fe1dea044c06d01110c1e19b81570fb50c0642a884882f305e404a81b900ce11bc0f1429b89760a6c18083070a5912be38d840b0e3d12a6331840b0cbd129e1228706892f071c0e5876a892b06c411884be8923193c0a5879c891f070c0f1447d88160e4a223c2250a1110fe206833c886f0cdc09f835706d90bf60df82fc86070c0c21f43c58076025402b40c7812e0af4063436186b2203c26f83a885bb0c7c16e430386c20f1420f843685df0c0c177443f878a17c426e85ee886f10542f343c586c2109c210841b0c3d0eae086837f0f89031e20782a1091e125c063425d87561e9c1e287a8824f0974093439587b6210a06fc33106aa0bcc06f836c804b00941ca433d867a1662207c3390b0100760c4801c80cf05e40334403814621321fbc1a710650fd60d685e087e70e7c192845a81d30c2c07443f1832206d425f43eb84f61fba08fc3370042164c08f4395867e125408642db85ae0b6c1ca437f86761f6a033c1b900ce0dfa1d6c33b0fd10eae38283b50e050716390870b0dfa0714375438f863a1384274841909d50c76271841506390e3626c838d08721084273438d89b61382124c71304921c2208ec4bf023a15321bcc6730cf50da61be833b07261f843f443638a36149218dc3ab06360eb21b0c3610c4a18821b0c8130be610ac2f4431d8856139a18cc069109e165218bc5e3062e10642df43178b8210ac2e143158c86050c39542ff8dd2055436a42cd81aa0c5214bc5a50c910a4e3ab86ad038e1dc2144c2251049087618580ed81aa03b2103c0d5062a0d8c25c4111841a03fa087c2d9062d039e2ad855108661552003c3450599000e0038003030619d41c481730cf61f8c38a40c585fe089c1b0406186ae052c1b6844706f100360a583570546006c19c8297021e) (ReplayFast.packedGroup 6 0x534317865b0ca6070c04c82c7105e195c208827b0636015c0f240198032190c0ae8748803305440a7865c802f0004003822707e2005c01080190e96190c351837d02ba056404a81c30e921cfc275835d105e1d143a1833904f6079423b84ab0726102c402874e8033005c000800702a2053c0a680190cb9008600b8001000e089c1f883e309d60d74010874b0c861d14351837d02b20ce404a81c30e7e20bc3a1841104f6079423b84ab0726102c3a7834306ea0b8c1b1402187c6005c0008007029e053400cc653105e18bc0e18657082209ec416823b0b51005e0008007092a0fc403580a510a61424025813501c60c940b88275020d001e18a814f02721922000c7010002006436e40018dba1c7401d8007097e0fc403c8017044e009400087cb0ed21aec1ac809903f10006096837d0676008401a802b022604941bf8001023e078c23c847508ca10f440083a9058e1a9a01ac37d0072016c3b183610d69008619d812d0eca1adc1ac803f024a04341bf87c1004200ac01a4025802e0fc41f28227092a00943e586bb03860322012c02700d60e3c08c833b004a00ac062813703861ae4090835506fa117c22c8443093611dc17982470fda10b416d81e8826f0464035838f004e0324062411f81321a7a064c5ad09fe0b5416b85af05a216aa062c33b008a1f2435b8355038604941bf80210da2032402c4025903603142ab81c30d72009435a40c586761f243e086b706aa04340e18124802f1c741f880a307ca089c00b811f0056070409b87d10ed2031414e84b4838306fc3734137867600ac08980a3024a0dfc0008021006a074c2d640358f921d9436882b1006a0ffc3e7411f8e3600e402d87630f8206fc0e9405b8676043415e81370ec9005e1f2838f044e155c0e083f1092a01ac05188530232009c2278041002e1c641aa805b045203f41bb405b804e03642c2805b0d9a0a7408f4007800e18e20e9c4ff05b216c2012c29f004900e601c84ad09621184229810d06fe1d8c00081bf100100ee38e800707e200ec05586388077001c24a83f1007612fc420802701bf190c0c5865e807700ec36e4057891611ea01dc173044e001c1f8803b00ae0f8c06f412d837e070c353411386aa0d643b340df87e205cc02b871b067605cc06f810d0aae070c31786b5055a12d206fc37d08ae117c21e844309360e4c2ab81c30d720d541df87ed053a105417382c50749015e27580570dce037c35d87c5101e1fe408640df837e0d64275833b024a043438a405789d604b432c862f021a070c22c847707d6078432b827d105e194a01dc0070076197c02b80df0ed206fc18b40df82e60fc409687d1066e03f417486d3053a0ab401083bf0b220eaa02bc0070cbe01041f883b507c500ee0038057092a089c1f8803b067601ec0b980fd05d20a7408981e70ece037c1df85910219044e19d84eb056a044c32483ab026f0d640df812481bf1d8c32482ad051500ee01d83f080af089c00383f107c6015c06f412586fa115c22f8459087a110c23b835681bf13ac19d837d02e603f408983ab08ae117c22c843d088611dc1c980df06b206fc15340df8c920ad41f64057889e0f8a01cc33b08e1001e00387010dba12fc00cc18b0e35001e00383e307e205cc0ee822703a6037c3eb87cd0fa61d3419d83ad01420a9400c845d08be104c0f78445093609ec13e876b00ae0db43de87b500720d4c112813681bf089c0b9825d0e961d243a38331054a0efc06f849b08f6049212ec22702e609743e587d1054a0cdc1838591077d09760b98369075a116423b812582e601e4092822381421c5a0e9c00702e607741f181d30e3a089c0f3c1bf0aad07761f8873b0f3e1e843ce825d06760da41d6840b08be1e8c24d8247053a0a8c0ee879883a705cc00383f103a61c7411381e70e961aec3e882c309660c1a0f3c22706fa079c3a486a306620d540e182c308f211d423b84a5087a12ac1b583a7082a0bca0f3c22706760eb422f8459093611dc16186b90942091c14e82a303ba1ad20e9c71d044e05cc00383e307e21b740e987d1066e0d54183845f09360efc199829d05461f640ee87c483a71b9c1f880a5092a00ee035804b0076021a092c31903d100ee0e9813104e61592003c70107e2049401d8223097e00f41f2822706f60bf4233844503ce1f2c3a580a10032015c14e82a1000e1f120f3c2fd08c211d40df84bf03161d1c050843103cd088e1f8817304461e6c39d879f0f420ee41d6836908ba102c24987a3081e0d0c14c8798844700f411382230fae1f343a680a100320eb422e8493088a103c02b87c7053a001a111c2fd037e118c230845908ea078c0508747075a1f2a01dc3f1024a014424a82230f361cec3cf87a10eae00ec0b983f30d5a0eec0638798807700643cd83ad08ba124c222840f0f32001c14e844f0d5a00ec04b805684470fc40928495044612fc19f83f30722089c1f28051016613da1ddc03101662102111c22707e204941f28223072201e427b43918142025435b42238446113c3b5422387e204941f2849502e6089c03c82230e561da43b2801906760da405084130633106c290422380d6012c3f9808704e61092092c701024a13ac111831907210dee3eb818b0e990c6611384eb04460c6425f856d0b1a160a18cc495014a01ac1d9837b058a))) (q (q (ReplayFast.packedGroup 6 0x136026867c8143116c3ba883681130224000400b826604c418f800b08d9021e014830080f70afc34a4065804a00041fb81a7005e0f840568845104601f4034846d063e04d40508316804b0004012806503da0c0a036c06d02ae198431781cf0cad01b63a686a3039e1d0a016c087027e1f4c0e686b8804b0094016803680931a8c0bf86a8805b0004012802d03da01c4379869f03961c72018c64d0cc2072c317402d80920f84056802d00ea01ec0f6838d0062022c03640b78f8619640a58762811714b4373406d8716039a018c1170a12012c05f402d87da0b7c1a640278ece1cac0aa875c804b00040ce82a900920f84056884502ce000405688450062009c01683f907160092032c4e9097d012602481f10605012603280bd07be0c0c0f68049059e01b435d87d70f961a5404982c70a1a144c215851080db07b41ef8049097e01b405b40878e9a0734351406d806a0c5c0368665009a025c33e881b0c5901b60cb80930d45013634b81cd0cc90126091806d010e012402682cb093a022a05ec1b3023902de3a381970d21029633e80930d4d028e42882c1057a1a3a032c06501130c0c0f6803680cb0f7c035819d108a208c01380a302ce20d40438035062e029403280890d7a025c33040a58eca192404b86a68113073434f40878112021c16582fb0939028e0ce81f2814302843b5875503961a9a050c0a1092e072435e40a18f16073435440658f9a073435b401f80ca023c00f409f827a193a04cc4f90d0d00060008700812b025c35640418bea17dc21585f8807700ec020407380e604e40a2874880e71cac0a8876680e3109c2d1400582e605aa000c00500020b74260803f078e0f243e840378a8e12fa00dc0dd020900160028303006e006c0234037860600dc00240678e3205143734037850e0c5c105803503aa082401b80248087010c35481b70d4d016e20c860a808706e425c403b8142026c34840058002125418183f1070e00ec143804307d2016c2c7831705920a141448004808712541f88387060600ec01a828700d60d6c1e9804306860dd4111824102da0ec403d81fd109218e202dc06b0529010e24a83f1060601ac07e82850fca085a01dc06b00f205b2002c1bd0d3d000600080050f3e1e841db803e804718142ff841f0c0d000600083e307ca00143cf8043007611043cc820900461b2a01dc2090d960aac3cc80238672008c10582010f4600ec3cb4057817a07fa027c41f0a9d011e3138286800b00040218209000a03fa021c28706050106316809f0c750086010862d012218ba01ac51b0502148a010c09501361992002c00507c6089c01f4005800a00044148079000a089c01083e5007d00861da82b5008e010401a40058002001400dc02f00f211b41908079097e01cc0b68546800b00040108005006e006c32486590282194c1058209040212a43318631067a194200dc14302b21da43b1875d00360ce4105820904021db4364875b00770bb420580b6800b00bc0d08005002e1562002c227000a00ec1f1820b095e160a01fc839066a13ec314403d8a3e1454215851c807700141a3820b04120a64012c4af093215da002c02f0342089c00283e309ee00ec113827d03ae194c3da87b30eba1de43d88331007a0e0421082b0800b01a4143802f034201f40b98563044e09f432987b50f661d743bc838106fa06fc1ac82fd000a106c068846108860e4c23a83970672078c16a87ad045a1eba010c021000200bc0d082270086005c012820b007e0f8c02784ff002e089c04a84a90b75013e317815d0d7100fe0008021004a082c021834704120a64100803f0ace013c0ec80570a4610e428c4057885a138a027c04f012a18e2027c5030a0d00fe35d86b50d361afc357840b0679009601781a10086005c113803f1066013c0b98279004a04bc23a805703c9009601281590f6a1de43ef86b080af016c31c404f861200bc02181a1002e076c01781a10086013c1f2834700ad016e0ac80ca80af0d74416813501ca08aa027c35d002e20b409a84fd01ca115408585a90b3e14ec13386b3012a195a021c227009e082c223844f07c6010c14280568087076413d80430a3d015e113844f07c614140ea81da809f113c01fc03f0cba05643d8403f82ba056c3294021800200bc0d0822700420f8c01f80170aad00fe01f820b088e160c021827b050a1592021c7bf08161eea01fc4f7050e13cc2b24021805e089c419807500420e3c1f2811509ee00e61c8862f013218ea010c347009e00bc0d082270072113c0104039805e06842278017007100ee1438564807309f403840258c9a197c033862e8043194c35887b302f21de200bc4bd037606e435e40018e02000400b80210dba04e4012881b067d00960a8818b0fa1008600b800101be053c36e4017897e005c36e8227000212541f881510272008401286a70ece1da4015876300720f943b28099057a01e4285403981560ed415a8047006b0b4c1724025892a0fc40008227004205340a88027008a206c1f187d30d721ec401287c9058e026403c805d05a2143a012c045004e02ac0214021829a0544013806b0146010402c8545089e142442987b1044a036200bc001002e1d340a78660802f0004003801906ba113c113801707ca00843a587470c861a8c0638745068a0dca010c44f029e) (ReplayFast.packedGroup 6 0x10c18580250466035401c853d0a72153c166848708a2087421184ef0a9207ac03c82af018203ac02880550a8202d201cc23300720abc06080e9089611fc0378317059a1fd43154039806a0c5c01c806e808f1dbc0d1872e808b0b641884025808608cc01282af018210ac0008419081a00ac4058616804b010c21584190049010e1208534807707b401f402d805a172a01cc30b02d203dc076403180b61822016c5cf082a1732015c54b0856013a010c52b00421772008c011085600a600884190ba5004e079802900260384413832303fe0842014c0f5061e0174007802901c1004600885d4804b14942c485d3021e182a010c4190bbd003611c800c8033080c07f401784d60202008c41f0ba100361fd8220800f000c31f4001860600340008011000e00fc0f68023073d00461818007001a0a1c2238284801b0c0c00c8007002e2074195800103be0114006803f062e01bc0f680110082059c06d8058802301143fe8817002200ec044807d02aa0e8a00bc0070032207c1af800d00020c5c0378035002e07540d2802b0d0d00660068001003200d401f83dd01210066000800d00420c5c00c803480470c7c0234021801a001c000835f00420f4401281f7035601ea010c383075e00d41e78038803300840d28016801b001c000804307ea006405481a50ffe00341e881f100e200ec044803102ae0c12006c001000e010c00c80a90ffe06ac1fa81f5005a123400685b88033000402183f5004601840d28017009a0f9c05580190ab10136003802300020f641ae804c80c3000401183cf000e0d7c026c81f0165008e0218001034a001c1c78023002e16e2021c0430605011e192839c808700fc0f880070086130c11282848087201c01f403b8e9a1a8c0e58734805b0e0c4014023822e0e0c1af82dd04920cb2008c09f097d001e01f8001000e0f341e8806f00ce1c02003c001007600f4003801100c2008c2464011808600ec00087e70046001c0238371091a16e40088095005a09fc3b386a70ec20ef4026404780461092021c0010076067c0fb8023800200ec011803d83460d2c224402b811e1c02011c007004601840374023800200ec0cf87e707ba001c181806f03e20e2c2198027012600d2003c0010076001c1a0800103461122003c0010076001c0218047034a00ac15d8097091a008c01e8073057e10ea023c00100760e140cf8398808700041ed809900dd0106137816a807b1a1c33e81390ced009e03584d0800f001c013848c800f00041ed800700dd00ee045803b014200040208424804b009401e404187ea011a01dc0a10076010c03483e7014e0104037406981420c0c000808b008e06b4419403b814602840458043007601bc01a808700d2131c324809b0ead00ee000808b0142010c051830307b200d401d80290992212201dc03b0c9e1a1c04e879a814700041fa808a8143000404583f503520d2c30c404380860c5a04bc09707820f2c3d040978f360f0c3e6408b812e022c2ac409f82fa19ba04bc097011616e204bc0970133151436e40738f3613843b2406180e61d5c3ee879c800f01840038756812f00041ed80c68123024431c40958ed61f4c09f874c802f005c0e8407d808a0254406401980321cec32781570f3900e601c807d0c9d01ee03d8638809b073c0264095847e2072048c69f012e1c5a010c0210131023e048869e80fb02543cd407b8cde023c34f404380860a4a037c55d00db15a421584150afd01a6248814502861972030c007013e1cea020c0410dcd013620885bc80831c640a58638807f010401f400180020104000803e808301042658621082e187a020c41d086a10a4311400d801a09fc05040378ef21ecc0bf873e804f1b9c31c813d0db90096012843508521462012c42f0a2d007e00f82970eb9007e00f813d0b4a1cfa00fc6430276194a008c027009a1ec409d8748801b01b43e986b9039e1ee2000c3b3000200941eb83d500220c0c0f881ed097e1f8c00680370f921f2c34887c1030a1e140cd80bf0d6e007c31d403783da0ecc1eb83d503e2003431387e300f6010404380bf102e0f540f684bf00c207c401a8317015a02940a4803680c31f443c381850d2501063f182b900820324051400d8fc612fc159802f104601f42368069063e0cbc09a806f00c21f2431d87cb0eca1e1435b87c1038e0032037c05900ba0c3c17a82b680c30ae403087830ec602dc35a81c70ab10186064804100de0af43c486bb0ed2018432f40a38f860a9432c407b81461f14051807a81930a7c150865c80df1f4415e87c2806f13643ae40118002009418181ed006e02f41c3816d0022205401b81ed097e02f41c3816d07aa136c0f880cb03da12fc0f883d709ea02b4064806f0d21032e1c5804d01e215ea01bc1ed006d032605682d90afa161c2bf4093814a032404986b9027e1a8a064c677027e1a4a063c6dd0dce04fc38c404d809a009a01bc2b3006d031611d8282814302843a4864302be1cfa050c0a102a6055432e40a18f62055c32940898fa61e1c0e586b880cb1e043a1817f0f7501360a4813f0e7d0096000802500ca0c0c0f6804d068e1862026c001004a019418181ed0c4e07c404481290b16165c05080bf009a00d205fc827064221542bd816c809b12fc18b804d00de02b43138326815b15cc2b884150add)) (q (ReplayFast.packedGroup 6 0x3400b802f002a002401f81f1000e133c009823d061e01e402e4007801207c404183f7001201bc25b808902be001a00ec0030089005e00a8086801b00242f28005001200340144015800a01cc0044005800a0024010831702ca00c403384a6801b011c03e4005807e000400e8009001a001401c800b00ce012c0368237002e0fdc4238015040209fc0e240178012189c00b401d80120164000400d800a0024143820b0412019c07f802500d20004206805107fe187a002c0390012010400281b104fe003401d40058012007400281f10031012e2e682570b89010600483790012201c00c800587f2001201cc0090476031440380390032010401c808680830fe402040398012178c03384dd0071005600a8473080a060c237404387f203f410c402781fa093410b4019860600c41bc807300860904013801900de00d4029804c8087010c141402b8056150a023c32100e900960238024802701d406780550646004a012c78d004a1eaa023c78d031e05dc3ca402583061dda00dc04b109500663198639032a18fa00bc019002e06140cc8778802f1a040c1801680331df434681810f65005600a84730306011c237400f80360e140048061001e006403d805f0692015a00cc283001f006c0048071004a003c13f801904a1015e0208056804b003c004802500c3006c1c280090696017a00dc0090066003c00d40578426093405d402380c60022007c00900ae003c0f88060801f03f4011805704fe0694129802300ae00240d2807b001e09fc1fa8065040a091401c4057834a015a036c57d04ae1582032c23b0101015e00483f502e9008e0048061100e0fd4004802300f20a1c1ca813505fe01ba023c4010f25006e00d8008802f1ecc0c2868a801b005c00685c4808b1c443758045008e04ec03686e080670d2c0198062809301243884045808a1c42024c70d033219b2023c7110dd6051c31f40458dd60524392401380260852019c033005e03fa009c057002500ee0428064806f133402481950075007e01b801f008a022c023814703061cb2045c6410306191201dc03b099902260018724810f0de4004401582121ec41ff87b6801f00540078550810b02140c1817b0ea1021639b81950f1d020e03c880c802f090c00b400d8436003202ac20b00a901060208008806f00dc0418733032a1df2041c17b03061d02012c083004a06340c44083804a1c040c986d8810307fc10b405582e6015203ec17302dd01ee0b98328802705cc0094009801212fa011c173004501e60b98822808305cc020402782e6009a03ac1731061002e0b9800a80e705cc41a407182e60a42036c173105101a60b9883280cf05cc2c5406382e611b2030c1730735017e0b9839c80b705cc0b640598c3e095c2eb405180b201443d2405982ee063c3c84055841e0d3c41380f280a3060c3b9404f84de08ec22a824b03f500a6014871b0dba062c380404d8a6a14c2023c6410e52051c3994045832a011432a813b0c9501160a9813d0ebd010e1268212805b00242624011802200b200ec009003a12fa018c03109d100ee0c186a0806300c40ca81930ce100c633381990dc100a60148187032a1c12014c6d9031e1b82012c66b0cde061c333401d832220d4118401b82fa176404f40098076002200bc26104c609942cd400d84c2007413185a080130a1c004803f03da00c40068079055e02141208269041206bc058805f015d0036006855d001a00c4139824102e6005c30485330ba2148c087861e802f09cc00b80110b99005e1398241002e188c298851900a60c3406a823304f216d4309812b03aa0b340008487090a114423580eb02c605840618367024d005e20f8042801b01b40188273048200a40168009007e07b40188241004a00a429884090466097c18b812b001a00d402981d50c421804308800107fa0b342068481090a120c1b7846b045e134c1778163002e0c4c2fd83650c1e0e84294400d806200fc0f6824104e61a940148531062e04ac12f80d504660c3420a800d090e114401a805303aa03ac06080ff00ea0c74272801b10921424323402984e600d42158028804b00840124039804200e2021c0430a6d00c601f81ed050a08ec0048276805314d4014810f006100e629585d6804b176c20a85d6803b09ac1304009807200940f5800904de0a12004c02500f207ac26182af01820024121823304f201bc12082030412083414d8255036a0e242a18531062e00742e686030c3e184c3fa8481090e00fc1b78451051a0fbc2fe8051080d00760b98001081a09642448453003a10542e5861102020b3200ec5cf0c42139c30a83fb05d6011c3ac801d0cfd0096012827f04de0024037804501fe01d42a18317048214c401a805303aa01fc34e83510c6d0116060806f009e150c0228317009a173c30a8001081a0332027c543018208cc18b804f048214ba027c6230b9e18841fd80d70c2a087c240404d806a105410385ca808b16d42e68519040e188a021c5d50c1a043c2934009801200e61c786a5093a0bec17c849f04e2046c05c82f700ea03fa004c00904de009601f81ed05090026121823302e609e40128043061600e429f859d0abe135c26a80d30b8e175413680450a020abc06080e900c61724225844d000203ec07c808d06de096c08182f10912020c14780088073) (q (ReplayFast.packedGroup 3 0x9a003c003000a01dc0f8800f0012008c03482e0800b000c40381f1001e03fc10483f08007001c00280030012003c00c800b801601ac088400b80120fe402d4007801e000c0434005801e000c00280010012165c05e803500560c5c037807f006e100c00d801e800b000c00780090062000c14380430551000e0048003000a00cc2f64005807a000c0048001009e001442a8049002201bc11a804c800b189c001c00900ea0c84016800300120fd40028283000209bc0058009003a01ba002c27f0402093c00040038bd60022000c00f002a002400b80050402082c10480ef0002000c2a687230e4e10fc3854005800a) (ReplayFast.packedGroup 0 0xc0c01f80030002003c0f888070d06001400381b10016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12590 : (runProg 6 (evenMask 217) (s12590,get4 s12590 0) p12590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h84 h87 h90 h94 h110 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12590 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u90 Z1335 90),(R u64 Z3065 64),(R (R (R Z5829 u102 102) u112 112) u124 124)⟩,⟨Z310,(R (R Z1672 u80 80) u94 94),Z3574,Z6961⟩,⟨(R Z747 u16 16),(R u43 Z2243 43),(R Z4847 u126 126),(R (R (R Z7334 u16 16) u80 80) u94 94)⟩,⟨Z1103,(R u49 Z2694 49),(R (R Z5412 u84 84) u124 124),(R Z7597 u94 94)⟩⟩,⟨⟨(R u1 Z43 1),Z1385,(R u64 Z3271 64),(R (R (R Z5867 u112 112) u124 124) u127 127)⟩,⟨Z372,Z1850,Z3793,Z7069⟩,⟨(R Z905 u26 26),(R u113 Z2507 113),(R Z4900 u127 127),(R (R Z7373 u16 16) u80 80)⟩,⟨Z1127,Z2787,(R (R Z5537 u87 87) u112 112),(R Z7657 u94 94)⟩⟩,⟨⟨(R u65 Z115 65),(R u90 Z1451 90),Z3326,Z6780⟩,⟨Z459,Z1959,Z3847,(R (R Z7175 u16 16) u80 80)⟩,⟨Z994,(R u113 Z2549 113),(R Z5283 u126 126),Z7449⟩,⟨Z1157,(R u64 Z2848 64),(R (R (R Z5585 u87 87) u124 124) u127 127),(R Z7776 u94 94)⟩⟩,⟨⟨(R Z192 u84 84),Z1583,Z3498,(R Z6853 u94 94)⟩,⟨(R u107 Z556 107),Z2085,(R (R Z4700 u112 112) u124 124),(R (R Z7303 u16 16) u80 80)⟩,⟨Z1010,(R u113 Z2616 113),(R (R Z5368 u84 84) u112 112),(R Z7531 u94 94)⟩,⟨Z1223,(R Z2887 u128 128),(R (R Z5752 u126 126) u127 127),Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u90 Z1347 90),(R u45 Z3115 45),(R (R (R Z5835 u102 102) u124 124) u126 126)⟩,⟨(R Z349 u87 87),(R u49 (R u1 Z1688 1) 49),Z3601,Z6978⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R u43 Z2248 43),(R Z4867 u127 127),(R (R Z7345 u16 16) u80 80)⟩,⟨Z1107,Z2734,(R (R (R Z5416 u84 84) u124 124) u127 127),(R Z7601 u94 94)⟩⟩,⟨⟨(R u65 Z64 65),Z1397,(R u64 Z3275 64),(R (R Z5871 u126 126) u127 127)⟩,⟨Z391,Z1870,Z3799,(R Z7098 u94 94)⟩,⟨(R Z932 u84 84),(R u113 Z2515 113),(R (R Z5042 u106 106) u112 112),Z7398⟩,⟨Z1134,Z2810,(R (R Z5550 u87 87) u127 127),Z7682⟩⟩,⟨⟨(R u65 Z125 65),Z1471,Z3418,(R Z6797 u94 94)⟩,⟨(R u78 Z486 78),Z2032,Z3861,(R Z7206 u94 94)⟩,⟨Z998,(R u113 Z2553 113),(R Z5308 u126 126),(R Z7456 u94 94)⟩,⟨Z1161,(R u64 Z2858 64),(R (R Z5696 u106 106) u126 126),(R Z7782 u94 94)⟩⟩,⟨⟨(R u65 Z221 65),Z1589,Z3506,(R (R Z6919 u16 16) u80 80)⟩,⟨(R Z588 u16 16),(R (R Z2101 u102 102) u112 112),(R (R Z4724 u124 124) u126 126),(R (R Z7315 u16 16) u80 80)⟩,⟨(R Z1089 u87 87),Z2649,(R (R Z5381 u84 84) u127 127),(R Z7535 u94 94)⟩,⟨Z1227,(R Z2892 u128 128),(R (R Z5782 u112 112) u127 127),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u90 Z1354 90) u94 94),(R u64 Z3220 64),(R (R (R Z5854 u106 106) u112 112) u124 124)⟩,⟨Z356,Z1754,Z3637,(R Z7003 u94 94)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 (R u43 Z2383 43) 45),(R Z4886 u124 124),(R (R Z7358 u16 16) u80 80)⟩,⟨Z1111,Z2754,(R (R Z5502 u112 112) u127 127),Z7623⟩⟩,⟨⟨(R u65 Z68 65),Z1411,(R u64 Z3279 64),(R Z6755 u94 94)⟩,⟨(R Z403 u80 80),Z1880,Z3813,(R Z7128 u94 94)⟩,⟨(R (R Z983 u84 84) u87 87),(R u49 Z2523 49),(R (R Z5050 u112 112) u127 127),Z7411⟩,⟨(R Z1143 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z5577 u87 87) u112 112),(R Z7736 u94 94)⟩⟩,⟨⟨Z141,(R (R (R Z1515 u77 77) u94 94) u125 125),Z3437,(R Z6830 u94 94)⟩,⟨(R u90 (R u78 Z502 78) 90),(R Z2047 u111 111),Z3881,(R Z7259 u94 94)⟩,⟨Z1002,(R u113 Z2558 113),(R (R Z5330 u84 84) u87 87),Z7464⟩,⟨Z1173,Z2870,(R (R Z5705 u124 124) u126 126),(R Z7787 u94 94)⟩⟩,⟨⟨(R Z269 u14 14),Z1601,Z3525,(R (R Z6928 u16 16) u80 80)⟩,⟨Z605,(R Z2177 u46 46),(R (R Z4785 u84 84) u87 87),(R (R Z7322 u16 16) u80 80)⟩,⟨(R Z1094 u87 87),Z2654,(R (R (R Z5395 u84 84) u102 102) u126 126),(R Z7569 u94 94)⟩,⟨Z1247,(R Z2968 u26 26),(R (R Z5787 u124 124) u127 127),Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u90 Z1359 90) u94 94),(R u64 Z3267 64),(R (R Z5863 u112 112) u124 124)⟩,⟨Z363,(R (R Z1782 u102 102) u106 106),Z3708,Z7027⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2490 49),(R (R Z4896 u112 112) u126 126),(R (R (R Z7365 u16 16) u80 80) u94 94)⟩,⟨Z1115,(R Z2783 u102 102),(R Z5521 u87 87),(R Z7653 u94 94)⟩⟩,⟨⟨Z88,Z1423,(R u64 Z3283 64),(R (R (R Z6770 u16 16) u80 80) u94 94)⟩,⟨(R u65 Z434 65),Z1886,Z3825,(R Z7140 u94 94)⟩,⟨Z990,(R u49 Z2528 49),(R (R Z5206 u84 84) u126 126),Z7419⟩,⟨Z1151,Z2843,(R (R Z5581 u87 87) u124 124),(R Z7771 u94 94)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z1540 u14 14) u26 26),Z3489,(R Z6849 u94 94)⟩,⟨(R u107 Z545 107),Z2064,(R Z4572 u112 112),(R (R Z7295 u16 16) u80 80)⟩,⟨Z1006,(R u49 Z2588 49),(R (R (R Z5337 u84 84) u87 87) u124 124),Z7510⟩,⟨Z1218,Z2878,(R (R Z5745 u112 112) u126 126),(R Z7792 u94 94)⟩⟩,⟨⟨(R u78 Z287 78),Z1625,Z3547,Z6941⟩,⟨(R u45 Z631 45),(R u107 Z2230 107),(R (R Z4797 u84 84) u126 126),(R (R Z7326 u16 16) u80 80)⟩,⟨Z1099,(R (R Z2680 u84 84) u124 124),(R (R Z5408 u84 84) u112 112),(R Z7588 u94 94)⟩,⟨(R Z1278 u26 26),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z5794 u102 102) u126 126),(R Z1278 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z1336 90),Z3067,(R (R (R Z5830 u102 102) u112 112) u126 126)⟩,⟨Z317,(R (R (R Z1674 u80 80) u94 94) u128 128),Z3575,(R Z6962 u94 94)⟩,⟨(R Z749 u16 16),(R u43 Z2244 43),(R Z4863 u112 112),(R (R Z7338 u16 16) u80 80)⟩,⟨Z1104,(R u113 Z2708 113),(R (R Z5413 u84 84) u126 126),(R Z7598 u94 94)⟩⟩,⟨⟨(R u1 Z44 1),Z1388,(R u64 Z3272 64),(R (R (R Z5868 u112 112) u126 126) u127 127)⟩,⟨Z380,Z1853,Z3794,(R Z7073 u94 94)⟩,⟨Z906,(R u113 Z2508 113),(R (R Z4901 u124 124) u126 126),(R (R Z7379 u16 16) u80 80)⟩,⟨Z1128,Z2807,(R (R Z5546 u87 87) u112 112),(R Z7658 u94 94)⟩⟩,⟨⟨(R u65 Z116 65),Z1466,Z3328,(R Z6784 u94 94)⟩,⟨Z474,Z1962,Z3848,(R (R (R Z7179 u16 16) u80 80) u94 94)⟩,⟨Z995,(R u113 Z2550 113),(R (R Z5304 u112 112) u124 124),(R Z7453 u94 94)⟩,⟨Z1158,(R u64 Z2849 64),(R (R (R Z5586 u87 87) u126 126) u127 127),(R Z7777 u94 94)⟩⟩,⟨⟨(R Z193 u84 84),Z1585,Z3500,(R Z6854 u94 94)⟩,⟨(R u107 Z557 107),Z2094,(R (R Z4704 u112 112) u126 126),(R (R Z7307 u16 16) u80 80)⟩,⟨Z1014,(R u113 Z2617 113),(R (R Z5377 u84 84) u112 112),(R Z7532 u94 94)⟩,⟨Z1224,(R Z2888 u128 128),(R Z5779 u112 112),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u90 Z1348 90),(R u64 Z3169 64),(R (R (R Z5836 u102 102) u124 124) u127 127)⟩,⟨(R Z350 u87 87),(R u113 (R u65 Z1714 65) 113),Z3613,(R Z6992 u94 94)⟩,⟨(R (R Z775 u80 80) u111 111),(R u43 Z2249 43),(R Z4879 u102 102),(R (R Z7349 u16 16) u80 80)⟩,⟨Z1108,Z2748,(R (R (R Z5417 u84 84) u126 126) u127 127),(R Z7602 u94 94)⟩⟩,⟨⟨(R u65 Z65 65),Z1404,(R u64 Z3276 64),(R (R (R Z5872 u124 124) u126 126) u127 127)⟩,⟨Z392,Z1875,Z3800,Z7103⟩,⟨Z941,(R u113 Z2517 113),(R (R Z5044 u106 106) u124 124),(R Z7402 u94 94)⟩,⟨Z1137,Z2811,(R Z5555 u87 87),Z7683⟩⟩,⟨⟨(R u65 Z126 65),Z1477,Z3432,Z6802⟩,⟨(R u90 (R u78 Z491 78) 90),(R (R Z2043 u101 101) u111 111),Z3866,(R Z7229 u94 94)⟩,⟨Z999,(R u113 Z2555 113),(R (R Z5310 u124 124) u126 126),(R Z7457 u94 94)⟩,⟨Z1164,(R u64 Z2860 64),(R (R Z5699 u112 112) u124 124),(R Z7783 u94 94)⟩⟩,⟨⟨(R u65 Z226 65),Z1590,Z3512,(R (R Z6920 u16 16) u80 80)⟩,⟨Z589,(R u45 (R u43 Z2103 43) 45),(R (R Z4728 u124 124) u127 127),(R (R Z7316 u16 16) u80 80)⟩,⟨(R Z1090 u87 87),Z2650,(R (R Z5388 u84 84) u126 126),(R Z7536 u94 94)⟩,⟨Z1241,(R u49 Z2902 49),(R Z5783 u124 124),Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u90 Z1355 90) u94 94),Z3237,(R (R (R Z5855 u106 106) u112 112) u126 126)⟩,⟨Z357,Z1755,Z3639,(R Z7004 u94 94)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2394 43) 45),(R Z4887 u126 126),(R (R (R Z7362 u16 16) u80 80) u94 94)⟩,⟨Z1112,Z2756,(R (R Z5506 u124 124) u126 126),Z7625⟩⟩,⟨⟨(R u65 Z69 65),Z1413,(R u64 Z3280 64),(R (R Z6764 u16 16) u80 80)⟩,⟨(R Z404 u80 80),Z1881,Z3817,(R Z7137 u94 94)⟩,⟨(R (R Z984 u84 84) u87 87),(R u49 Z2524 49),(R (R Z5054 u124 124) u126 126),Z7413⟩,⟨(R Z1146 u94 94),Z2840,(R (R (R Z5578 u87 87) u112 112) u124 124),(R Z7737 u94 94)⟩⟩,⟨⟨Z158,(R (R (R Z1516 u77 77) u94 94) u125 125),Z3460,(R Z6839 u94 94)⟩,⟨(R u43 Z519 43),(R (R Z2048 u101 101) u111 111),Z3883,(R Z7261 u94 94)⟩,⟨Z1003,Z2575,(R (R (R Z5332 u84 84) u87 87) u102 102),Z7479⟩,⟨Z1206,Z2872,(R (R Z5706 u124 124) u127 127),(R Z7788 u94 94)⟩⟩,⟨⟨(R u78 Z275 78),Z1604,Z3540,Z6933⟩,⟨(R Z612 u80 80),(R Z2178 u46 46),(R (R Z4791 u84 84) u102 102),(R (R (R Z7323 u16 16) u80 80) u94 94)⟩,⟨Z1095,(R (R Z2676 u84 84) u124 124),(R (R (R Z5396 u84 84) u102 102) u127 127),Z7573⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z2970 u26 26),(R (R Z5788 u126 126) u127 127),(R (R Z1248 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1360,(R u64 Z3268 64),(R (R Z5864 u112 112) u126 126)⟩,⟨Z365,(R u107 Z1815 107),Z3756,(R Z7044 u94 94)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2495 49),(R (R Z4897 u112 112) u127 127),(R (R (R Z7366 u16 16) u80 80) u94 94)⟩,⟨Z1122,(R (R Z2784 u102 102) u126 126),(R (R Z5527 u87 87) u112 112),(R Z7654 u94 94)⟩⟩,⟨⟨(R u1 Z89 1),(R u90 Z1440 90),(R u64 Z3284 64),(R (R Z6773 u16 16) u80 80)⟩,⟨(R u65 Z440 65),Z1889,Z3830,(R Z7141 u94 94)⟩,⟨Z991,(R u49 Z2529 49),(R Z5225 u87 87),(R Z7425 u94 94)⟩,⟨Z1152,Z2844,(R (R Z5582 u87 87) u126 126),(R Z7772 u94 94)⟩⟩,⟨⟨Z189,(R Z1543 u14 14),Z3491,(R Z6850 u94 94)⟩,⟨(R u107 Z548 107),Z2068,(R Z4580 u124 124),(R (R Z7297 u16 16) u80 80)⟩,⟨Z1007,(R u113 Z2602 113),(R (R (R Z5338 u84 84) u87 87) u126 126),(R Z7513 u94 94)⟩,⟨Z1219,Z2879,(R (R Z5746 u112 112) u127 127),Z1219⟩⟩,⟨⟨(R u78 Z290 78),(R u64 Z1634 64),Z3551,Z6942⟩,⟨(R u45 Z633 45),(R u107 Z2239 107),(R (R Z4798 u84 84) u127 127),(R (R Z7327 u16 16) u80 80)⟩,⟨Z1100,Z2681,(R (R (R Z5409 u84 84) u112 112) u124 124),Z7592⟩,⟨(R u90 Z1281 90),(R u43 Z3009 43),(R (R Z5808 u112 112) u124 124),(R u90 Z1281 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u90 Z1337 90),(R u64 Z3070 64),(R (R Z5832 u102 102) u124 124)⟩,⟨Z331,(R (R (R Z1675 u80 80) u94 94) u128 128),Z3577,Z6967⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u43 Z2245 43),Z4864,(R (R Z7339 u16 16) u80 80)⟩,⟨Z1105,(R u113 Z2714 113),(R (R Z5414 u84 84) u127 127),(R Z7599 u94 94)⟩⟩,⟨⟨(R u1 Z45 1),Z1391,(R u64 Z3273 64),(R (R Z5869 u124 124) u126 126)⟩,⟨Z383,Z1856,Z3795,Z7078⟩,⟨(R Z907 u26 26),(R u113 Z2511 113),(R (R Z4902 u124 124) u127 127),(R (R Z7388 u16 16) u80 80)⟩,⟨Z1131,Z2808,(R Z5547 u87 87),Z7678⟩⟩,⟨⟨(R u65 Z117 65),Z1467,Z3357,Z6789⟩,⟨(R Z483 u26 26),Z1996,Z3854,(R (R Z7184 u16 16) u80 80)⟩,⟨Z996,(R u113 Z2551 113),(R (R Z5305 u112 112) u126 126),(R Z7454 u94 94)⟩,⟨Z1159,(R u64 Z2851 64),(R Z5658 u112 112),(R Z7778 u94 94)⟩⟩,⟨⟨(R u1 Z195 1),Z1587,Z3501,(R Z6892 u94 94)⟩,⟨(R u107 Z558 107),(R (R Z2097 u102 102) u112 112),(R (R Z4706 u112 112) u127 127),(R (R Z7310 u16 16) u80 80)⟩,⟨Z1044,Z2628,(R Z5378 u84 84),(R Z7533 u94 94)⟩,⟨Z1225,(R Z2890 u128 128),(R (R Z5780 u112 112) u124 124),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u90 Z1349 90),(R u64 Z3171 64),(R (R (R Z5837 u102 102) u126 126) u127 127)⟩,⟨(R Z351 u87 87),Z1742,Z3633,Z6997⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2252 43),(R Z4884 u112 112),(R (R (R Z7353 u16 16) u80 80) u94 94)⟩,⟨Z1109,Z2749,(R (R Z5500 u112 112) u124 124),(R Z7603 u94 94)⟩⟩,⟨⟨(R u65 Z66 65),Z1407,(R u64 Z3277 64),(R Z6722 u94 94)⟩,⟨Z395,Z1876,Z3810,(R Z7109 u94 94)⟩,⟨Z959,(R u113 Z2521 113),(R (R Z5048 u112 112) u124 124),Z7407⟩,⟨Z1140,Z2812,(R (R Z5562 u87 87) u102 102),(R Z7734 u94 94)⟩⟩,⟨⟨(R u65 Z127 65),Z1503,Z3433,(R Z6809 u94 94)⟩,⟨(R u78 Z496 78),(R (R Z2044 u101 101) u111 111),Z3868,(R Z7257 u94 94)⟩,⟨Z1000,(R u113 Z2556 113),(R (R Z5311 u124 124) u127 127),(R Z7458 u94 94)⟩,⟨Z1167,Z2867,(R (R Z5700 u112 112) u126 126),(R Z7784 u94 94)⟩⟩,⟨⟨(R u65 Z232 65),Z1592,Z3517,(R (R Z6922 u16 16) u80 80)⟩,⟨(R Z590 u16 16),Z2175,(R (R Z4732 u126 126) u127 127),(R (R Z7320 u16 16) u80 80)⟩,⟨(R Z1091 u87 87),Z2651,(R (R Z5393 u84 84) u102 102),(R Z7537 u94 94)⟩,⟨Z1242,(R u113 Z2928 113),(R Z5785 u127 127),Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u90 Z1356 90) u94 94),(R u64 Z3265 64),(R (R (R Z5856 u106 106) u112 112) u127 127)⟩,⟨Z359,(R (R Z1779 u102 102) u106 106),Z3641,(R Z7005 u94 94)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2395 43) 45),(R Z4894 u112 112),(R (R (R Z7363 u16 16) u80 80) u94 94)⟩,⟨Z1113,Z2757,(R (R Z5507 u124 124) u127 127),Z7628⟩⟩,⟨⟨(R u65 Z70 65),Z1421,(R u64 Z3281 64),(R (R Z6766 u16 16) u80 80)⟩,⟨(R Z405 u80 80),Z1882,Z3818,(R Z7138 u94 94)⟩,⟨(R (R Z985 u84 84) u87 87),(R u49 Z2525 49),(R (R Z5055 u124 124) u127 127),(R Z7414 u94 94)⟩,⟨(R Z1147 u94 94),Z2841,(R (R (R Z5579 u87 87) u112 112) u126 126),(R Z7738 u94 94)⟩⟩,⟨⟨Z161,(R (R (R Z1517 u77 77) u94 94) u125 125),Z3465,Z6844⟩,⟨(R u43 Z522 43),Z2053,(R Z4505 u126 126),(R (R Z7293 u16 16) u80 80)⟩,⟨Z1004,(R u49 Z2576 49),(R (R (R Z5335 u84 84) u87 87) u112 112),(R Z7492 u94 94)⟩,⟨Z1207,Z2873,(R (R Z5707 u126 126) u127 127),(R Z7789 u94 94)⟩⟩,⟨⟨(R u78 Z281 78),Z1610,Z3545,Z6934⟩,⟨(R Z614 u80 80),(R u107 Z2228 107),(R (R Z4794 u84 84) u112 112),(R (R Z7324 u16 16) u80 80)⟩,⟨Z1096,(R (R Z2678 u84 84) u124 124),(R (R (R Z5405 u84 84) u106 106) u124 124),Z7574⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z2971 u26 26),(R (R Z5791 u102 102) u112 112),(R (R Z1249 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1362,(R u64 Z3269 64),(R (R Z5865 u112 112) u127 127)⟩,⟨Z366,Z1837,Z3760,(R (R Z7056 u16 16) u80 80)⟩,⟨Z883,(R u49 Z2496 49),(R Z4898 u124 124),(R (R (R Z7367 u16 16) u80 80) u94 94)⟩,⟨Z1124,(R (R Z2785 u102 102) u126 126),(R (R Z5530 u87 87) u126 126),(R Z7655 u94 94)⟩⟩,⟨⟨(R u1 Z91 1),(R u90 Z1442 90),Z3321,(R (R Z6774 u16 16) u80 80)⟩,⟨(R u65 Z446 65),Z1955,Z3842,(R Z7142 u94 94)⟩,⟨Z992,(R u49 Z2530 49),(R (R Z5233 u87 87) u126 126),Z7430⟩,⟨Z1154,(R u64 Z2845 64),(R (R Z5583 u87 87) u127 127),(R Z7773 u94 94)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z1545 u14 14) u26 26),Z3495,(R Z6851 u94 94)⟩,⟨(R u107 Z551 107),Z2072,(R Z4584 u126 126),(R (R (R Z7298 u16 16) u80 80) u94 94)⟩,⟨Z1008,(R u113 Z2605 113),(R (R (R Z5339 u84 84) u87 87) u127 127),(R Z7522 u94 94)⟩,⟨Z1220,Z2882,(R (R Z5750 u124 124) u126 126),Z1220⟩⟩,⟨⟨(R Z296 u102 102),(R u64 Z1643 64),Z3553,(R Z6950 u94 94)⟩,⟨(R u110 (R u78 Z715 78) 110),(R u107 Z2240 107),(R Z4816 u87 87),(R (R Z7328 u16 16) u80 80)⟩,⟨Z1101,(R u49 Z2682 49),(R (R (R Z5410 u84 84) u112 112) u126 126),Z7593⟩,⟨(R u90 Z1283 90),(R u43 Z3018 43),(R (R Z5809 u112 112) u126 126),(R u90 Z1283 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u90 Z1341 90),Z3076,(R (R Z5834 u102 102) u127 127)⟩,⟨(R Z347 u87 87),(R (R (R Z1677 u80 80) u94 94) u128 128),Z3578,(R Z6973 u94 94)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R u43 Z2246 43),(R Z4866 u126 126),(R (R (R Z7344 u16 16) u80 80) u94 94)⟩,⟨Z1106,(R u113 Z2720 113),(R (R (R Z5415 u84 84) u124 124) u126 126),(R Z7600 u94 94)⟩⟩,⟨⟨(R u65 Z62 65),Z1395,(R u64 Z3274 64),(R (R Z5870 u124 124) u127 127)⟩,⟨Z386,Z1869,Z3797,(R Z7086 u94 94)⟩,⟨(R Z908 u26 26),(R u113 Z2512 113),(R (R Z4903 u126 126) u127 127),(R (R Z7393 u16 16) u80 80)⟩,⟨Z1133,Z2809,(R (R Z5548 u87 87) u124 124),Z7679⟩⟩,⟨⟨(R u65 Z118 65),Z1468,Z3375,Z6794⟩,⟨(R (R Z484 u14 14) u26 26),Z2006,Z3859,(R Z7193 u94 94)⟩,⟨Z997,(R u113 Z2552 113),(R (R Z5306 u112 112) u127 127),(R Z7455 u94 94)⟩,⟨Z1160,(R u64 Z2855 64),(R (R Z5685 u102 102) u126 126),(R Z7779 u94 94)⟩⟩,⟨⟨(R u1 Z206 1),Z1588,Z3505,(R (R Z6917 u16 16) u80 80)⟩,⟨Z565,(R Z2098 u102 102),(R (R Z4708 u112 112) u127 127),(R (R (R Z7311 u16 16) u80 80) u94 94)⟩,⟨Z1065,Z2643,(R (R Z5380 u84 84) u126 126),(R Z7534 u94 94)⟩,⟨Z1226,(R Z2891 u128 128),(R (R Z5781 u112 112) u126 126),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u90 Z1353 90),Z3176,(R (R Z5844 u112 112) u124 124)⟩,⟨Z354,Z1749,Z3635,(R Z7002 u94 94)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2277 107),Z4885,(R (R Z7357 u16 16) u80 80)⟩,⟨Z1110,Z2750,(R (R Z5501 u112 112) u126 126),Z7608⟩⟩,⟨⟨(R u65 Z67 65),Z1408,(R u64 Z3278 64),(R Z6739 u94 94)⟩,⟨(R Z400 u80 80),Z1879,Z3811,(R Z7119 u94 94)⟩,⟨Z960,Z2522,(R (R Z5049 u112 112) u126 126),Z7409⟩,⟨(R Z1142 u94 94),(R (R Z2835 u87 87) u127 127),(R Z5568 u87 87),(R Z7735 u94 94)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1514 u94 94) u125 125),Z3434,(R Z6820 u94 94)⟩,⟨(R u90 (R u78 Z497 78) 90),(R (R Z2046 u101 101) u111 111),Z3875,(R Z7258 u94 94)⟩,⟨Z1001,(R u113 Z2557 113),(R (R Z5312 u126 126) u127 127),(R Z7459 u94 94)⟩,⟨Z1168,Z2869,(R (R Z5701 u112 112) u127 127),(R Z7785 u94 94)⟩⟩,⟨⟨Z263,Z1599,Z3519,(R (R (R Z6923 u16 16) u80 80) u94 94)⟩,⟨Z599,(R Z2176 u46 46),(R Z4782 u126 126),(R (R Z7321 u16 16) u80 80)⟩,⟨Z1093,Z2653,(R (R (R Z5394 u84 84) u102 102) u124 124),Z7562⟩,⟨Z1243,Z2958,(R (R Z5786 u124 124) u126 126),Z1243⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u90 Z1358 90) u94 94),(R u64 Z3266 64),(R (R (R Z5861 u106 106) u124 124) u127 127)⟩,⟨Z360,(R Z1780 u102 102),Z3691,(R Z7006 u94 94)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2457 u16 16) u46 46),(R (R Z4895 u112 112) u124 124),(R (R (R Z7364 u16 16) u80 80) u94 94)⟩,⟨Z1114,Z2758,(R (R Z5508 u126 126) u127 127),(R Z7634 u94 94)⟩⟩,⟨⟨(R u65 Z71 65),Z1422,(R u64 Z3282 64),(R (R Z6767 u16 16) u80 80)⟩,⟨(R u1 Z414 1),Z1884,Z3823,(R Z7139 u94 94)⟩,⟨(R Z988 u87 87),(R u49 Z2526 49),(R (R Z5056 u126 126) u127 127),Z7415⟩,⟨Z1149,(R u64 Z2842 64),(R (R (R Z5580 u87 87) u112 112) u127 127),(R Z7739 u94 94)⟩⟩,⟨⟨Z164,Z1528,Z3488,(R Z6848 u94 94)⟩,⟨(R u43 Z531 43),Z2062,(R Z4507 u126 126),(R (R Z7294 u16 16) u80 80)⟩,⟨Z1005,(R u49 Z2579 49),(R (R Z5336 u84 84) u87 87),(R Z7503 u94 94)⟩,⟨Z1209,Z2876,(R (R Z5744 u112 112) u124 124),(R Z7791 u94 94)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1624 u87 87) u127 127),Z3546,(R Z6937 u94 94)⟩,⟨(R Z617 u80 80),(R u107 Z2229 107),(R Z4795 u84 84),(R (R Z7325 u16 16) u80 80)⟩,⟨Z1097,(R (R Z2679 u84 84) u124 124),(R (R (R Z5406 u84 84) u106 106) u126 126),Z7576⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z2972 u26 26),(R (R Z5793 u102 102) u124 124),(R (R Z1250 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1371,(R u64 Z3270 64),(R (R (R Z5866 u112 112) u124 124) u126 126)⟩,⟨Z369,Z1849,Z3763,(R (R (R Z7059 u16 16) u80 80) u94 94)⟩,⟨(R Z904 u26 26),(R u113 Z2506 113),(R Z4899 u126 126),(R (R (R Z7368 u16 16) u80 80) u94 94)⟩,⟨Z1125,(R (R Z2786 u102 102) u126 126),(R Z5532 u87 87),(R Z7656 u94 94)⟩⟩,⟨⟨(R u1 Z100 1),Z1445,Z3322,(R (R Z6775 u16 16) u80 80)⟩,⟨(R (R Z455 u77 77) u105 105),Z1956,Z3843,(R Z7143 u94 94)⟩,⟨Z993,(R u49 Z2532 49),(R Z5256 u126 126),(R Z7444 u94 94)⟩,⟨Z1155,Z2847,(R (R (R Z5584 u87 87) u124 124) u126 126),(R Z7774 u94 94)⟩⟩,⟨⟨(R Z191 u84 84),Z1572,Z3496,(R Z6852 u94 94)⟩,⟨(R u107 Z554 107),Z2081,(R Z4588 u127 127),(R (R Z7302 u16 16) u80 80)⟩,⟨Z1009,(R u113 Z2614 113),(R (R Z5361 u84 84) u126 126),Z7527⟩,⟨Z1221,Z2885,(R (R Z5751 u124 124) u127 127),Z1221⟩⟩,⟨⟨Z308,Z1656,Z3572,Z6957⟩,⟨(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z4822 u87 87),(R (R Z7330 u16 16) u80 80)⟩,⟨Z1102,(R u49 Z2688 49),(R (R (R Z5411 u84 84) u112 112) u127 127),Z7595⟩,⟨Z1306,(R u64 Z3063 64),(R (R Z5828 u102 102) u112 112),Z1306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12590 ok12590)
