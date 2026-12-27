import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s12386 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9003056040948131495986) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128106595131529) (lf 9445881518900173848766) (lf 10200776728)) (node (lf 3691241495) (lf 1777815) (lf 3416479) (lf 113257214492700)) (node (lf 1400875) (lf 1925315) (lf 89620801650718) (lf 16912449632)) (node (lf 34638710399019) (lf 139104664330421) (lf 1144001175226662928) (lf 122608297689144))) (node (node (lf 13221568645) (lf 43435743043599) (lf 17249050873) (lf 139648178307096)) (node (lf 3959660571) (lf 14564368537) (lf 1335312) (lf 10603986974)) (node (lf 32439284424723) (lf 66528037642313) (lf 1135006073083625524) (lf 837769592691966006)) (node (lf 16980091067) (lf 16577880247) (lf 16912449552) (lf 8560090969007209201678))) (node (node (lf 9597722763) (lf 62127843434513) (lf 3490121) (lf 12080021532)) (node (lf 8191210140077751713934) (lf 2056347) (lf 13087146000) (lf 1116979577060458526)) (node (lf 64324987412517) (lf 138554371817700) (lf 136352529055840) (lf 1144027563506270286)) (node (lf 2089151) (lf 1153058410315186392) (lf 1135007169977434128) (lf 6936777502612443775012))) (node (node (lf 46731190509587) (lf 102762974726248130400632900) (lf 3514795) (lf 98963563118620)) (node (lf 1368227) (lf 778271) (lf 98966985670684) (lf 12214599734)) (node (lf 1098981675319459988) (lf 16846315699) (lf 2684583952) (lf 1004396184921784334)) (node (lf 1614019) (lf 114852675792889672121417788) (lf 113256140750864) (lf 1044926379994841126)))) (node (node (node (node (lf 1597573) (lf 1098981670956531768) (lf 1597573) (lf 1597573)) (lf 5302231115) (lf 70927023841393) (lf 83570400133144)) (node (lf 10268893319) (lf 2023623) (lf 3359103) (lf 1144030862041055260)) (node (lf 1400975) (lf 8929278100447367282850) (lf 1135014319085289502) (lf 17046683760)) (node (lf 94905178124557991190806554) (lf 9150688575524852891828) (lf 102258474024976) (lf 1044957721847988286))) (node (node (lf 13221798021) (lf 131405532684431) (lf 3293443) (lf 1143997876692451352)) (node (lf 12550660251) (lf 761931) (lf 100066497314832) (lf 139648580960286)) (node (lf 6863008549520194945170) (lf 136355080093924) (lf 1116992774085738550) (lf 1135007169977778230)) (node (lf 34638576148511) (lf 70926621122665) (lf 918833285130780688) (lf 6567779561946705330196))) (node (node (lf 9463480452) (lf 62128917192777) (lf 3391829) (lf 13690830876)) (node (lf 2080579601) (lf 8389402717) (lf 138551552344080) (lf 16643981352)) (node (lf 64325255864357) (lf 62129856897103) (lf 138551552344176) (lf 139646433362016)) (node (lf 140200551866527) (lf 8523833403) (lf 954865381221548048) (lf 9002812838871671652388))) (node (node (lf 46732801187861) (lf 8117540287063797563540) (lf 3457393) (lf 954863182198259740)) (node (lf 98967120789636) (lf 8657838161) (lf 102265520603164) (lf 12483166266)) (node (lf 105015642841239) (lf 68727597867061) (lf 113254932381712) (lf 1071979316391034894)) (node (lf 55531042054213) (lf 9445872513900345131196) (lf 1135023662652096528) (lf 9445534699940041080874)))) (node (node (node (lf 1597579) (lf 15772278987) (lf 70927023743073) (lf 86871619387416)) (node (lf 10671546503) (lf 1777753) (lf 3473791) (lf 139646433230876)) (node (lf 1958055) (lf 15638241445) (lf 1597536) (lf 819754094670823476)) (node (lf 9224227824150619963546) (lf 8523817079) (lf 12080021520) (lf 7010501413119470108680))) (node (node (lf 11208302727) (lf 8781650092016033906830) (lf 3178789) (lf 837756396002066460)) (node (lf 85837127663780156267462668) (lf 1810635) (lf 112163272884240) (lf 819742001116659742)) (node (lf 8929061901273685835922) (lf 7449960491) (lf 109964249792584) (lf 927843784262795322)) (node (lf 12819325111) (lf 113643749955258445950943320) (lf 1116991671687872528) (lf 8707664924895688933396))) (node (node (lf 43432789811215) (lf 14027440332) (lf 3359067) (lf 16643981340)) (node (lf 6509797401) (lf 8389369933) (lf 10939990040) (lf 100063074762792)) (node (lf 93091568025198314593337364) (lf 17114718415) (lf 1144052856904466556) (lf 1135043453861691504)) (node (lf 17114325151) (lf 17114816755) (lf 1135009369000722448) (lf 1098968476816965668))) (node (node (lf 117110136316053) (lf 729159) (lf 3408249) (lf 102262098051100)) (node (lf 31338833174565) (lf 876647) (lf 116561319460892) (lf 136352864600136)) (node (lf 1107989974220062870) (lf 139104933028083) (lf 138546786828304) (lf 1071979317867429924)) (node (lf 5302198343) (lf 115457138711704186634747998) (lf 138546787385360) (lf 936846584397103154)))) (node (node (node (lf 4630618117) (lf 8707800064226900869260) (lf 70926621089889) (lf 102264782405656)) (node (lf 118757524684948) (lf 6510288969) (lf 10938974224) (lf 819741997224230942)) (node (lf 16040419471) (lf 7449927719) (lf 16913031292) (lf 1116991671688233012)) (node (lf 68723570860085) (lf 17114800375) (lf 13825064976) (lf 8559955859918876213260))) (node (node (lf 109960357789828) (lf 53331750412361) (lf 3195179) (lf 1144001175226662940)) (node (lf 999886538786652302) (lf 1826971) (lf 116561319460880) (lf 927828391100006430)) (node (lf 64325255864371) (lf 1941613) (lf 116561319559252) (lf 1116994970223247418)) (node (lf 1564855) (lf 113643749955257345633878072) (lf 927841584031383568) (lf 8560136008302017871892))) (node (node (lf 10403094675) (lf 1728707) (lf 3375457) (lf 837768490630152220)) (node (lf 319523) (lf 16980353229) (lf 89620801110044) (lf 139646433361960)) (node (lf 134702859460757) (lf 70926084186193) (lf 954846689523597328) (lf 1004406080123928584)) (node (lf 17181425852) (lf 16846250171) (lf 109958679560208) (lf 801731996895559718))) (node (node (lf 954862087250813074) (lf 103367511432038938879508502) (lf 3187075) (lf 109958679560220)) (node (lf 57728185999399) (lf 1876163) (lf 136352529055772) (lf 14227865684)) (node (lf 66524279136297) (lf 139104933028021) (lf 837756396002066448) (lf 1071979318001647654)) (node (lf 8486430125394151096454) (lf 115457101795695841518534718) (lf 139646433361936) (lf 1153019369732112434))))) (node (node (node (node (node (lf 1138821) (lf 9445777898717966041138) (lf 1138821) (lf 1138821)) (lf 128107668971721) (lf 9408965512754617893054) (lf 837753097467166744)) (node (lf 3691175943) (lf 2023635) (lf 3441021) (lf 116555749425180)) (node (lf 1342130965958639626) (lf 1990851) (lf 107212987695134) (lf 17046683744)) (node (lf 34638576115755) (lf 9298276040563618513108) (lf 327696) (lf 130856849883192))) (node (node (lf 10000375941) (lf 100949364644900102929465414) (lf 141304291885304) (lf 7527082313574408159256)) (node (lf 3959676955) (lf 16711885001) (lf 1597456) (lf 10604118046)) (node (lf 102816619602099) (lf 66528037642281) (lf 1135014320561684532) (lf 927841585239539766)) (node (lf 16980091061) (lf 17114783975) (lf 17046683664) (lf 9002812826777043746830))) (node (node (lf 10403029131) (lf 53331750395977) (lf 3244363) (lf 12214255644)) (node (lf 2080612377) (lf 9224371956932425629850) (lf 136350381572112) (lf 1144001175227334686)) (node (lf 33538930286629) (lf 130307833233612) (lf 138549404860512) (lf 116555749523540)) (node (lf 17114325151) (lf 1153058410180968664) (lf 1144014369366392848) (lf 7010564478907416199204))) (node (node (lf 29139004497941) (lf 102762089264516544363790356) (lf 3228003) (lf 1116991671687872540)) (node (lf 1400995) (lf 1827023) (lf 107214463729692) (lf 12214730806)) (node (lf 1499191) (lf 2007157) (lf 229392) (lf 122605076414478)) (node (lf 1630403) (lf 139104664527037) (lf 116554675683344) (lf 801734195918815274)))) (node (node (node (node (lf 1204359) (lf 1153025966801928248) (lf 1204359) (lf 1204359)) (lf 5302214667) (lf 70927023841377) (lf 1116976278524887064)) (node (lf 12282175639) (lf 1630359) (lf 3383707) (lf 7516979228)) (node (lf 1958059) (lf 15906709733) (lf 1144021518340046878) (lf 138555109113976)) (node (lf 7010609527555859234970) (lf 9298276040562678857908) (lf 109955994943504) (lf 1062953972912513086))) (node (node (lf 2617319431) (lf 8781650092566125297862) (lf 3391773) (lf 10603446300)) (node (lf 1946329101) (lf 1007691) (lf 107214597963792) (lf 7527082316872943042590)) (node (lf 8929061901273753084066) (lf 128108541542600) (lf 107214866743354) (lf 1144014369366736950)) (node (lf 69823216705591) (lf 70926621122617) (lf 927840484519739408) (lf 9445471637450629873684))) (node (node (lf 13691363466) (lf 53331750363153) (lf 3424597) (lf 13825064988)) (node (lf 6509813785) (lf 6510321693) (lf 139648916504592) (lf 98962489376808)) (node (lf 64325255864341) (lf 69826572574799) (lf 139651063988336) (lf 1135043453861691488)) (node (lf 12819292319) (lf 17114833147) (lf 102261024309264) (lf 9445534696641506197540))) (node (node (lf 99516071190675) (lf 9003002018649834406036) (lf 3482023) (lf 100062001020956)) (node (lf 125355399856260) (lf 106390194929471084095537232) (lf 107214866432028) (lf 136351925076026)) (node (lf 855784546461073558) (lf 66528305913909) (lf 116553869918224) (lf 1004407180440879124)) (node (lf 117111747289221) (lf 9445872513900345000124) (lf 1144030862041055248) (lf 1044928579018096682)))) (node (node (node (lf 1335443) (lf 59928820162629) (lf 70926889590897) (lf 6715326495137909162008)) (node (lf 12282224791) (lf 6510288981) (lf 3506559) (lf 136347495825436)) (node (lf 1564815) (lf 15906676901) (lf 1335408) (lf 9298059832039456702516)) (node (lf 9224227823600260169882) (lf 8121147447) (lf 12214255632) (lf 8560036922513145774088))) (node (node (lf 13355835527) (lf 1712209) (lf 3162407) (lf 927828389891653660)) (node (lf 1302559) (lf 2056413) (lf 113260637044752) (lf 7600896314765679738910)) (node (lf 33538930286643) (lf 16040960235) (lf 112163273048140) (lf 102262098362426)) (node (lf 1564859) (lf 113643749955258445950943288) (lf 1135006070465789968) (lf 9002812830075578630164))) (node (node (lf 10671480971) (lf 14027423944) (lf 3391835) (lf 16912449564)) (node (lf 6509797393) (lf 8389369885) (lf 107212585041944) (lf 1144014369366392872)) (node (lf 103915996995733) (lf 70926084202605) (lf 83564762955792) (lf 1144050653250650224)) (node (lf 1564861) (lf 17114816747) (lf 1144016568389681168) (lf 1153011673150717988))) (node (node (lf 117110136283269) (lf 974937) (lf 3424633) (lf 1116994970222805020)) (node (lf 22542605918217) (lf 106994141370981130044981282) (lf 10939531292) (lf 13691125836)) (node (lf 31339772813353) (lf 136905641320629) (lf 139646432673808) (lf 1004396186532397094)) (node (lf 6912794631) (lf 115457138711704186634616894) (lf 139646433230864) (lf 1044932977064607794)))) (node (node (node (lf 9463472261) (lf 8707854107422429315212) (lf 141304359002361) (lf 10201333784)) (node (lf 972861642219094152) (lf 8120967257) (lf 13086457872) (lf 900806791724859422)) (node (lf 16040386703) (lf 16040927463) (lf 837768497676632116) (lf 1135006070466150452)) (node (lf 68723570860061) (lf 16712130791) (lf 786448) (lf 9445534683447366664204))) (node (node (lf 2885787659) (lf 44535523123217) (lf 3391797) (lf 327708)) (node (lf 999903581552459926) (lf 1728667) (lf 10939531280) (lf 86868935573534)) (node (lf 33538661834789) (lf 68727060930667) (lf 1144030866671910996) (lf 1135009369001164858)) (node (lf 12819292319) (lf 1153058410315284712) (lf 954863182198259728) (lf 6567788577942053109796))) (node (node (lf 12013707411) (lf 1990867) (lf 3408225) (lf 900818886352863260)) (node (lf 352291) (lf 794719) (lf 107212987154460) (lf 116560312827956)) (node (lf 846776247694688404) (lf 13577380161132323209296) (lf 83570400100368) (lf 1004407179635572744)) (node (lf 1597507) (lf 2072701) (lf 1117002666804314128) (lf 8560090982201348735014))) (node (node (lf 954862087049461892) (lf 1827033) (lf 3219847) (lf 112157702848540)) (node (lf 31338833158153) (lf 1876131) (lf 138551552344092) (lf 14227996756)) (node (lf 66524279119897) (lf 136905641205941) (lf 927828389891653648) (lf 122606955462698)) (node (lf 99135754527527676485877768) (lf 9445881521099734106334) (lf 1135043453861691408) (lf 9002857882564526833714))))) (node (node (node (node (node (lf 1204357) (lf 9445795913116475555890) (lf 1204357) (lf 1204357)) (lf 128107132035209) (lf 2105473) (lf 927825091356753944)) (node (lf 10268893331) (lf 2023647) (lf 3473789) (lf 1117009263874179100)) (node (lf 15772115115) (lf 1990819) (lf 107212987826206) (lf 16643981424)) (node (lf 94905178124558541550665754) (lf 9298276040563618513076) (lf 98959536488464) (lf 1044957721713770556))) (node (node (lf 11074183301) (lf 100949364644900102929465358) (lf 3227907) (lf 83570400690200)) (node (lf 10671579283) (lf 14564270233) (lf 98966985670672) (lf 136350046027806)) (node (lf 100617462112403) (lf 62129453998121) (lf 837769597188259894) (lf 100063075106870)) (node (lf 138551150198964) (lf 17114783927) (lf 837768490630152208) (lf 9445534684546878291982))) (node (node (lf 10403045515) (lf 62128917192781) (lf 3359055) (lf 12482723868)) (node (lf 2080612369) (lf 6510321749) (lf 136352529055760) (lf 9372062969021915398174)) (node (lf 64325524332597) (lf 1957999) (lf 138551552344160) (lf 136347495825504)) (node (lf 12819325111) (lf 8523849851) (lf 900822184887795728) (lf 7674647265562168016932))) (node (node (lf 46731190542357) (lf 102762974726248130400632852) (lf 3309923) (lf 1135006070465789980)) (node (lf 1466531) (lf 2089183) (lf 100066497314844) (lf 109963645616186)) (node (lf 34638441930791) (lf 68727329415253) (lf 98959536390160) (lf 1004406080526581774)) (node (lf 1663171) (lf 139104127525053) (lf 116555749425168) (lf 8560090984400371990570)))) (node (node (node (node (lf 1597575) (lf 1071984262045827128) (lf 1597575) (lf 1597575)) (lf 99740291179273090748661770) (lf 70927023808625) (lf 1134990677302804504)) (node (lf 10671546515) (lf 2023575) (lf 3408255) (lf 136347495694364)) (node (lf 1564839) (lf 16443580645) (lf 13087014952) (lf 139654620758136)) (node (lf 9224227824150620029098) (lf 2023543) (lf 7516520464) (lf 1071979319612260414))) (node (node (lf 2617368583) (lf 8191291231262545068174) (lf 3473695) (lf 810734797835190300)) (node (lf 4093878293) (lf 104576584825608356753915930) (lf 102265520603152) (lf 7600878300367170224158)) (node (lf 8929043885775664726162) (lf 136355080093896) (lf 102265521045562) (lf 1144014369366868022)) (node (lf 69823216705567) (lf 66528306077753) (lf 954862082686615568) (lf 801722101290909716))) (node (node (lf 13691363460) (lf 62128917192721) (lf 3490133) (lf 786460)) (node (lf 6509813777) (lf 8389369941) (lf 139651063988240) (lf 837769590141796392)) (node (lf 64325524299813) (lf 17114718443) (lf 1135043458626453624) (lf 1144050653250650208)) (node (lf 17114325175) (lf 16980599027) (lf 102262098051088) (lf 846766893926121508))) (node (node (lf 99516071190661) (lf 9002984002601856041108) (lf 3252619) (lf 100063074762780)) (node (lf 10847144904496058220550) (lf 843877) (lf 113262784528412) (lf 13422559304)) (node (lf 1107989974220161190) (lf 68727329300565) (lf 7516422160) (lf 1004406082002976804)) (node (lf 8412634141899923931268) (lf 9445872510601273245884) (lf 7516979216) (lf 846774590507515954)))) (node (node (node (lf 1597587) (lf 59928820162573) (lf 70926889590881) (lf 711652311524687896)) (node (lf 84122707067016) (lf 5973385289) (lf 13087014947) (lf 139646433361948)) (node (lf 1958079) (lf 16443547813) (lf 1597552) (lf 954862083492184116)) (node (lf 1548349) (lf 8523800631) (lf 12482723856) (lf 1044909887320424456))) (node (node (lf 40134925950983) (lf 53331750412365) (lf 3211559) (lf 954849988058529820)) (node (lf 4228112399) (lf 1810587) (lf 113262784528400) (lf 837756398552432670)) (node (lf 31339638579237) (lf 16846266603) (lf 1144026468625399884) (lf 1135009369001033786)) (node (lf 12819325087) (lf 113643749955258445950812216) (lf 1144013269854748688) (lf 9445534687845413175316))) (node (node (lf 10671480967) (lf 696403) (lf 3490139) (lf 17046683676)) (node (lf 6509764625) (lf 14832804045) (lf 1135014318682636312) (lf 900822184887795752)) (node (lf 99517816152213) (lf 70926084186217) (lf 10200743952) (lf 1144052852273938544)) (node (lf 17248542909) (lf 17114816699) (lf 918844280247222288) (lf 9002857874867945439268))) (node (node (lf 810731505810817156) (lf 680007) (lf 3449251) (lf 1144016568389681180)) (node (lf 57727112241189) (lf 1892581) (lf 13087014940) (lf 13825212494)) (node (lf 31339772813337) (lf 139104664576213) (lf 10603446288) (lf 1004406082137194534)) (node (lf 13893181639) (lf 115457138711704186097745982) (lf 136347495825424) (lf 1062947375842525234)))) (node (node (node (lf 10000343173) (lf 8707854109071898083468) (lf 17249067261) (lf 10201464856)) (node (lf 118757524684936) (lf 8120901657) (lf 89620801110032) (lf 100066161770526)) (node (lf 1466419) (lf 15638257831) (lf 98966986031156) (lf 1144013269855109172)) (node (lf 68723570810909) (lf 16712130743) (lf 917520) (lf 1044912086343680012))) (node (node (lf 2885804043) (lf 62128917192783) (lf 3408183) (lf 109955994943516)) (node (lf 999903581552459918) (lf 2056395) (lf 13087014928) (lf 1134993975838244894)) (node (lf 64325524299827) (lf 68727060930637) (lf 10939662432) (lf 9298276008120105762874)) (node (lf 17114325175) (lf 1153058410315284696) (lf 100062001020944) (lf 8560054952304818077732))) (node (node (lf 12013723795) (lf 1728659) (lf 3473761) (lf 954862082686615580)) (node (lf 417827) (lf 778319) (lf 1335324) (lf 12080382004)) (node (lf 1098981675319574692) (lf 16443662515) (lf 1143997876691730448) (lf 1071979315988381704)) (node (lf 565315) (lf 114852675792889672658419804) (lf 112157702848528) (lf 9002812839971183280166))) (node (node (lf 954862087250813060) (lf 1777863) (lf 3375485) (lf 954876376337989660)) (node (lf 57728185999397) (lf 1892547) (lf 139651063988252) (lf 917600)) (node (lf 66524279021593) (lf 136905641074869) (lf 954849988058529808) (lf 1071979318270083114)) (node (lf 128107132035271) (lf 9445881521099733975230) (lf 1144050653250650128) (lf 8707718984583891894322))))) (node (node (node (node (node (lf 1335429) (lf 9445831941913494585394) (lf 1335429) (lf 1335429)) (lf 1663051) (lf 70927023841401) (lf 954846689523630104)) (node (lf 10671562903) (lf 1826967) (lf 3506557) (lf 1135023662652096540)) (node (lf 1400999) (lf 1597603) (lf 1116999920575774750) (lf 16912449648)) (node (lf 94905178124558541550600218) (lf 9298276040563618382004) (lf 100059182333968) (lf 1071979319478042684))) (node (node (lf 13221666949) (lf 100949364644900102929432590) (lf 3252619) (lf 1134990677303361560)) (node (lf 10671579275) (lf 16711884953) (lf 107214463729680) (lf 138549069316126)) (node (lf 133603213631667) (lf 66527500509225) (lf 107214598307894) (lf 1116992771199860790)) (node (lf 1564735) (lf 9372063017957968363702) (lf 900818886352863248) (lf 8781587005880947834894))) (node (node (lf 1155085) (lf 53331750395921) (lf 3457359) (lf 13422362652)) (node (lf 6509813789) (lf 6510321741) (lf 138549404860432) (lf 786472)) (node (lf 31339638464533) (lf 62129856929871) (lf 139651063988320) (lf 138546787516512)) (node (lf 105015911309471) (lf 8389615675) (lf 927843783054671888) (lf 8560090981101837107236))) (node (node (lf 46731190509573) (lf 9003002018649834406084) (lf 3375473) (lf 1144013269854748700)) (node (lf 10773348927599102173218) (lf 1826975) (lf 107214597963804) (lf 12483035194)) (node (lf 93696104730989123407855638) (lf 68727597867093) (lf 102258473926672) (lf 1004407180038225934)) (node (lf 1613893) (lf 9445872513900345131228) (lf 1117009263874179088) (lf 9002812842170206535722)))) (node (node (node (node (lf 1204363) (lf 1153049056546455608) (lf 1204363) (lf 1204363)) (lf 13893214411) (lf 70927023808609) (lf 1143997876691763224)) (node (lf 12282159251) (lf 9076798002143725928598) (lf 3441023) (lf 138546787385372)) (node (lf 1368207) (lf 15638241477) (lf 1335392) (lf 139654889193596)) (node (lf 9224227824150620029082) (lf 8121147507) (lf 139646432772112) (lf 1071984269629177960))) (node (node (lf 9597689991) (lf 8781650092566125297806) (lf 3490079) (lf 819741997224149020)) (node (lf 4093878285) (lf 1827037) (lf 107214866432016) (lf 819742000042917918)) (node (lf 8929061900174174208146) (lf 136355080077512) (lf 1135009371618508858) (lf 9298276005921082507318)) (node (lf 69823216672799) (lf 70926621024313) (lf 98963563118608) (lf 8560090972305744085012))) (node (node (lf 1171471) (lf 114912858317001) (lf 3424599) (lf 917532)) (node (lf 1946361873) (lf 6241820701) (lf 107212584484888) (lf 927841584031383592)) (node (lf 64324987297813) (lf 17114718439) (lf 1144050657881211000) (lf 1144052852273938528)) (node (lf 140200551833759) (lf 16980598971) (lf 1116994970222805008) (lf 1044925280483213348))) (node (node (lf 117108257235077) (lf 729171) (lf 3375481) (lf 954865381221548060)) (node (lf 12282290311) (lf 876645) (lf 116559171977244) (lf 13422690376)) (node (lf 1107989974220161174) (lf 68727329169461) (lf 136347495137296) (lf 1004407181514620964)) (node (lf 1630279) (lf 2089087) (lf 136347495694352) (lf 882803388063350834)))) (node (node (node (lf 7158066364012550996100) (lf 8117504253868195217548) (lf 70926889525345) (lf 100065759117336)) (node (lf 972861642219094152) (lf 8120901717) (lf 107212584452112) (lf 1144050653250650140)) (node (lf 1958031) (lf 15369543845) (lf 16912769148) (lf 98963563479092)) (node (lf 33539064504349) (lf 16712130803) (lf 13422362640) (lf 8560145008904202862600))) (node (node (lf 110511187370117) (lf 62127843434573) (lf 3162411) (lf 86868935032860)) (node (lf 86441664369572064459407374) (lf 2056415) (lf 116559171977232) (lf 837756399626174494)) (node (lf 31339638579221) (lf 15906726091) (lf 113262784675918) (lf 1144016568389992506)) (node (lf 17114325179) (lf 113643749955258445145505848) (lf 837769590141796368) (lf 1153002877057695764))) (node (node (lf 13892837519) (lf 1745107) (lf 3318163) (lf 819754091852234780)) (node (lf 303139) (lf 16980353237) (lf 1144021517937393688) (lf 138546787385384)) (node (lf 134702322573461) (lf 62129722695761) (lf 837753097467133968) (lf 9372081032898448162936)) (node (lf 2105533) (lf 16846315707) (lf 954873077803057168) (lf 8560145024297365651492))) (node (node (lf 954846693886673028) (lf 974919) (lf 3506553) (lf 954873077803057180)) (node (lf 31338833174537) (lf 1990885) (lf 13087146012) (lf 13825343566)) (node (lf 66524279136309) (lf 139104933028053) (lf 819741997224149008) (lf 1004407181648838694)) (node (lf 13490512007) (lf 115457138711701987074490430) (lf 138546787516432) (lf 1098976173398360114)))) (node (node (node (lf 11074084997) (lf 61028331806795) (lf 17249067257) (lf 138548666662936)) (node (lf 118757524668552) (lf 16711885013) (lf 107212987154448) (lf 113260301500446)) (node (lf 32439284441139) (lf 16040911047) (lf 107214464090164) (lf 1135006070466281524)) (node (lf 12685107381) (lf 17114783987) (lf 16643981328) (lf 8560136003903971360780))) (node (node (lf 5033517067) (lf 53331750412305) (lf 3391803) (lf 7516520476)) (node (lf 999903581552427150) (lf 1663131) (lf 10939662352) (lf 1144001175227203614)) (node (lf 29140480991253) (lf 1135037413930598604) (lf 13087146080) (lf 918844282663174216)) (node (lf 1564831) (lf 1121531563521933528) (lf 100063074762768) (lf 801730897383931940))) (node (node (lf 1220629) (lf 64327135043605) (lf 3490145) (lf 98962489376796)) (node (lf 1351843) (lf 1040479) (lf 1597468) (lf 12080513076)) (node (lf 1098981675319574676) (lf 16577880243) (lf 86863432089616) (lf 1004393985898496014)) (node (lf 614467) (lf 114852675792889672658288700) (lf 954876376337989648) (lf 9445534697741017825318))) (node (node (lf 3691192343) (lf 2023641) (lf 3391869) (lf 113256140750876)) (node (lf 57728185999369) (lf 1990891) (lf 918841536971112478) (lf 16643981408)) (node (lf 1531963) (lf 139104664461525) (lf 86868935032848) (lf 122608163455032)) (node (lf 128106595147913) (lf 9445881521099197104318) (lf 83565568294936) (lf 9445669812326908952626))))))
set_option maxRecDepth 524288 in
private def p12386 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23405d4833811a2052412c09f078610fa39bc5ed081a17ca361c0d10bc51aae13f82810d91188e0df80be86870f1c19e83e085ff0bfc1a1442d885a02da21ec415059210f2156c2ad090d10f61b4843c8b530da41b3871484071cdc0d486be83fb080c0fe828e819316a435580c90c450fae18683ea89131064361407d80fa0baa073c84701cd0ed61da82b105d511fe412843e887b11fc419416780fe047c0d58395013e10f40b3407d8912116203cc07d000a01e21fdc36707690fae18581f886670f2c1cc83eb07f60b64199442d885a089a40bc369102d1b1e18a8382842f079c10b43d383820d44200431b86361b1a1e8c3fd0802115c1e083d307a20c6c1868308909b1034381470b88321c2a22bc41f08ad212e20987008e17105c385482186960f14219882107ea013c0d380be885f0204217839504f2123a020c04100912126104844280a7014c02a8016841f013c107483f851a0272415c087013920862198445078a0d2c1f88277044d0cce1998342903b073c05d481782f60ed2245c82b04c91206111882107e111d604983a5039e05ba239c3a5039e100a236c413078a11961c88464885b111c216446586960fc2230c2ab07e10e2e246842b08a50e06162836b07010b861c883c505c10e1e1c582f7070d0e06175881704c90bce1c082f288ab0f24170445385a60f1c0cd83de88a30824111420f841e08b21f9c01d0042095a076c0931039036606c80ec8207036c081426584aa0992130c25504c10bae16d82ea85c30b7c1f940b785c202da1fac2df07e90fc616f83f087f30b7c1fc422785ba089a111c2dd0445089616e8224855b1184156444188c21102000c46d000109e623a8278889f11d423944258902109221dc4810875110e245844285e7119417942ad88aa0ab2221c4510559109622982ac84f3113c13c420d88860832000c4250001049e16d81269073021c05d43f785be0fda19bc2e5066d11e6153883e814f0b9c053431781ca11e2134c0e5062d03ae06f80ea84af095c134426d84ae09b20f6c1e103d908b6171822c845f0b8c117422b85c608aa118c2e30461100e172840287f70b941fd43ff85ca0ffa097c0e5025d04c60728130825b0394096412981ca04a2095c0e5025520460728810817f0b9c05f40b985ce02e205dc2e701750ff617283fc88030b942004831879620e20dec1bd1061030617380c0817b0b9c05e433787460cda1f6c28d013107fe0ff828e86df0dbc12a82d3033a0fb2423c44d090d0fb61ef806907d921160bc8393076920be23883b08df701c441740658c3a019437d448989160b7c24483f290870e74420c379077910fe1e482df03560e541f943c3878610fa41fc39d0781027e1e481ab013d20f60bc8393076d071615081c484c7095413146ef86460c9c37741fb83e207ea378c29f0de1106e20d845787320ef2214c15d107a057a1c0c00108ae10a20e2c381038920f601280ea889b1184226444589161112378c2570de111ae12a829700d20dac167826488d311ac234483b85020a341de483985ca106c1cc83fc8de30ddc37841c584ae0b5c0e24837810e205241ac257038911fe1da816d82da11fa415c82b076905b6240847082d705ac146816c90670f1c1b4819907bd20c61d28812905f022c416c2a10131204e172841d102510e612a836704c9071e17381c6855f0ad41578438905711242384829813a026400e881c887b10f4413c481087d10be1e2842e904b10cc2374823873e0e8c18448218922111e235844690270f2c1fe43d7852e0b4c12a836707be02b4132409f823e027a135c2e70392204a0e2c07104d504161eb8104824f0a6412482ea820b07140c78191024e041240fc39d077920561738814903b0b9c0dd881d005e02fa40ec2e70376112c05380a5002d20560da88128de30b5c13546c985ca070c1fe82c101751b1e1e983d1061118ee17283d50392100a2c1c25705aa09aa23dc25704d5099e12b826688bf118422f447980b604a223bc11102e10d3e1a6834f0611048e091818e88c70a9c04c444b85ce06ec21cc093017510de15382f0886b18ec36380d30b0510ce2458488886302a41738813031e0234049812c885f0b7c1ca81af07e5041608283088857120423f43ed89060fb4132442788960f7c23a848287770a9c1dd43ed88ea112a0e3c1c70126204a1f4c47f0787120424641b787aa0e64172841f036e0ff21ddc08701310cde18d83fa863f205423f42f181160262177c461085d0bb6240842a8563117c230847681cf0f141ef40a7814e02ea06bc30b0651013618683288047008c024404b8096000c026403d81ca0c7a016c02d01ae0bbc07682ed05e2039c158803c85df035c219843508f211ec218843901ce0bbc01e431f80b6055c18b403d807a040a158c2b1086107de0fb801685670eec13f83c284530b641f541f987d20acc1f6403383c600cc114831f03f10cd619a833705850f6621a847b08710ac623c8436843b0094074c0df01d1086610e82b104310c5e1ae812e8053037c014831701d50cbe213846305e50cb636483250de10bd619782f506590f5e1ec83d70611206e053801690330a9404e481788b611262408448902b120422d418d885e1184249409f8142065c0c24095813e0a0404a418b831a0b040c54813815202ea408c05b0259) (ReplayFast.packedGroup 6 0x18aa07cc0c70ae903de35080f18c36030e061864c816b0344350404d809a02d408681150ef21e0c1aa8434816b03c417180b501ee0334063856d069615a207bc0f1016a03dc1a586fc81ef0b8c2f080c50cfd02d607880b505c60b9c35d834b0d7102d617182e7016a0d2c14340b585ce080a026c0f1009a0b8c17380f70f0210d405a877702221e34351834b0d3d03de02680f1086a03dc05a878081ef0b8c089877702221e3407b834b0dea03342cc40f78dee01442ce40f185ca0b9c35485a3019a1c0a05ac0f901e203dc3c4876f06221d6a026c04d034e04040918181016a0a1408381ad035e03342db4107834e02d414282e305ce041c08581650d321ab4358834b0ef20d543c1416585c60b9c0d581650d65041e0d382850ee60b9c18c857701a60b9c31740b585ce044408781070efa1d8405a83c10696080a0c0c1230202013417282e70302043c0838761016a0faa0c0c1a705ca0a141ff80cd0ba606a42e1412385ca0b9c0c783eb031e0ae415b81a70322041c084812302020b9406685c3016a06020c7c2b9056e069c0c881070212042c0c7812302020b8c13d81af06b20eb406685b8875b03341a585be86b302d43b4435581ee03c407c875d0ee20c443c7427b85c60b9c13d82878af60b8c17383ac84f70a1c173827b02ca15dc34c86b106960d640aa80d50132184a0b2c2e702ca080e1f3857e820301340d382e305720adc1738101024606440858109020e080c1aa86bb0d721abc0b2c34b0ef205943c1435585c606bc39287230b7a0d2c028876884070b8c17282e70d7e17cc3a0872b00a206063af81650ec504060d382e305ca0b9c08086bf0be6080c3a0872b00a20a1408781070ec104060d382e305ce040435a86bb0d7206ac1a586af050a0444083877c8203069c17181ad035e172c39987310e420d2c02882850222043c3b4404d834e0ae415b810103220d540c086e705720adc0d3810103220d540c0804d019a1652026c2e70d6a01343184355875e1d943bf8355016a0ffe17282e707d7160417382e50d7e034c31c4355875e1d9415c82b7034e04040c882e706aa04443c380b507820d2c2bf86bb07cf034c31b43c185c60b9c2bd86b9075b034c3194355834e0b9c142877502ca0eb41aa86cc875f069c17182e5022e043c3c382850eea1dfc0b283ad0da21b4c1a586ce875b03dc07880f90eb21db418887848757031c06585528753168432980d30e010e8e3a28751073f102c3a9431186220e2600f80ea86ff19a433781ab0d110d7e065860886b31de43c180f10ee10a16142828702e1048e15c82b70245036600e8038805700ac06c411386b2044c086875e86b31d9c087877686ab06b434c431982ca1dea06cc31901b10d36207874680b30df402c4175854e0f0207fc64f01fb031c35140fb81fe03f407d879681ff1f5c07f879082cf05d40b3432d88422102187c23d044905a632980d10c3d017602e816902590b8614f82d706ee099a0f6c40705c1016615380710b0607b4136404580b2011400b429985320b2417542238922124c223845f044609c417542018532092403e41ed873a022c1df809b00430084187820103d90ca60688614862b0c5407880fb0f250c563ca80f30fc10ba6234845c85b319e4191863c84bf18fc190863c84a3190c37080d10c2d085621a86ef065a1c12102c161029f016c098414b8a820c8429840f5819a18aa06bc0d309d503261f58328800f107400381d880f3034c2db407581a616fa032c04d0ace0334318404d818e034c2bc40078342001c37386450097034c2ca4007800e068c0de87bb023e1b7432080d30b2100b606985ce800f10741e583ff0216204c20e828d07960ffc4188007029d004e0538016801f003c03d4007883a0f2c1ff8111000e035c409827f037a068c20e81a106be0a34418809d013200740748013086a05e43dd40138fea1fe43ec87bf086a03d43f982f5040a1fc417483590df9001e06b81bd034610740d0835f10260e8c1cf8831000e01e402680130fea1fe43ec87ad00ea00b41d487f706220c3c0a587ef04be1b6a016c30d062a1fcc3df835501ea019431f4013837a10741e583ff034606841af883100f2204c1d1839f051a045c1a880bf00ea012c1868315005a0ebc009402d8f96200c3ef87b50f4a051c07a802c80970f9c1d482d90622012c128814b075a0d341d5879b100a1ffc10a80c8869b1f743d180f1005901d61c48329075101363f487e3075e0eac3f2804d0fcd001e0d183cb01ae107416b83e71026001c1ff40138fb61f1c3d787a101e2051c016400786fe0b5c13f84d1069a001c009882300ea214a268c50f09a2034426e47bb8c861ece37087a981a6164a06bc3e3083a0f2c1ff8813037a068c0d0835f07460a3441880d70752053e08b80bf10a9052e0a787b30f92052c3d447b38292051c3d9414f8fee1eb40a787be875b1efc3e187cb0f761f243d487c502ca052c174871087530ea43fc8807075a200a1d4c3a910020eac3f943a9875e0ea43fb48558ca21bfc06386a48027004c00a8822800f001c004882290a7078412b44558722115240dc2c705d511ee1558222804f099c013847a86bf04ac1b0835f07f902f623d826700b6009e01380748123023405f80bd0122206a428c3c707bd213e05480bc8aa703342a9408d814a)) (q (ReplayFast.packedGroup 6 0xf42022c045011210f2070c0e501c205aa060c1d100ae100c15e82c104620a2c060418986d60622042c08500d6118a05ac611016a18aa0f8c1a3080a0de40fc80b90d46104419986a88063022c0b8809d013200c406c411385ca044a0a6c3250bb505261b38453108e0ed2064c3cb019105060a687be827b04f40994139828204e40a487c082831f340a087ec80b7016c40881b1025d01460f8823b00a210b20bac175061a09ea13bc4450866114413b83f0874f10441c8828e84730e740b74127800e0ffc2ac883707dd001e2f18457074e15f411c85eb07d6100420f85e7000e17a416484050bca12e425b8839010e0b0405f843d04fe0a9420185d7068a092409382e986420ba21f5c2390bd6070c1f544018ad608e42f584b9096e100414880c70af90a460e180871072122c05f4239847210442f242398b9210e42dd839503560f2425c84b70ad6031c16580d10afa15640df8087107202fc21e805705220a942ef807d0472175a18fc31f103510e625c84b7087215641f5845d811606e441c80bf087a043c13f817088af10e42ac445588aa02fa21cc0d10ad50f4620f83d0880303442ac43ff8d8615aa1c2c11f070a10fa1f5c3a70af906161e3819b014206120a1c14307d50d5e1c9835687df15f42f183a7818e15aa1bdc22508b102e61bd830b056501261cc84008087012402180b8828f159432f80cd0c5904fe0e18006826b04d40a3813f0ff104d63db81350f69055e0ab88108423084411841f7882a07da1adc0c70a090ac620a836907260e9a0fbc369074d029620b873880f7105420384130e9100ce019827f010e070c05d807b0a3e147421e407b814a1184019827f09a2021c0e180bb056a0234003843d075e0024133807a828710f405d40a5806609fc04381c301761384271843c806713440a18439014a021c0e180bb000e00cc0fb866109c2138c332865f0cae1974164839306ce0a3c32d82a508790a3e14d8321024e0ac41d841f789a2050c0e1808701760b0420183450872001c0fb871b0a46148438f82cb05360a3c22e8469087a0a9438983ff06420d6a147c2eb049a16ca0fbc1c3014a0fbc0fb84570e2107de0fb80330386021c05d84d1028610e406982d3094e16b42d7836708a6121c22f843d024e0a942d341f788c21472019c087038602ec160840305760ad4053808d05ce0a8404b828f006607dc28e846109c11346043841f07321b22245c6c908f709fc21e446181a6129222bc08701760ad4046871d0a3e147432f800708aa014c38d8719012e1c5c2d484390e2a114c14b8483089e0fcc3654455854e10f604e8099005e00740224439837e1b742078415087a001c21c8666887b199406985b28873034c2da40a58896029404381bb017e20dc218c10f01b9050e2d8866301a61c6204bc2a100de025a095c35d025502de0518081035202da09dc2a1106904ce09987c90ff6050c3fb413382661f5409a8808826704cc09d87d0885f01443d34225888a10cc1124427837607621dec2a70779106e16e82c710910896113822504ee11821ffc2490e3d0fae04380be86af0a6c21e415b82b6057a076c08b103200dc076428785920a6c1c8841303da01f4143848f06ae0faa1fbc40910410806208820085bf0b7c21740e381c610c21bbc29f08420ddc40f43e1878a0f8212dc25d04b604b2188c3f704ee0c421fdc5f5082e17ea1cfc3fb082e0e7a1fdc75108221d5a12bc29f0b05056e363815a83d707ac12b418d831a02da1f9c32310790fb613f883e85d30ba41ad418b86460d6a071c0e501c6062a1f5c44f0761085e22f844d05d60984119821687cf0a5c1fd43b5859a0f9a1d3c2c905360ed20fbc1e303ed09d613a8424871f0d9c1ef42f3871e0bca1d0c209088a110c13a8450866f0bf418183a705b1062614b848a81bb05c40b583a1025d032619b80c881b7036c06e8188840b08140ae42ff85ee0bfa1f3c29708710a1e1e2828687730e4c1dc43dd874a1002143c28703d90f060d6845487730e443964253845e08c40fa82528487090c2ec409787e6025a1aac16d06a90ece19083230b150b660f18259051d097e16c832704bd0ebe13f83ec875b00bc00d8038870b12344138184870313bc278801686b3139c272801686ab0ecc13983b8868705840ad835d02610b461688342841b0a6c1c041df83be08320fcc1a303f1041e16281068633024c40e4311869611ec1fa41f988420de40fc42b785260b341b38415084e0992143c48d08560f72142c399083e05d2133c1e106060be4150825704ce01c41c2427b854e115a101c1a1036207620a5c14b0a7d063e0c780c7018a12f20c7c4f5019a126a0b2c0c70935048e06784bc822b134c06784f482270e940b24077880a0c240868113082e104408a8123061201dc2a784fd031e031c2854191854e210a0c7c01506f2068c0ec81bb036a04c4214407780ee001c0e18507018e13e208ac1130612043408a4181854e09640f1839d02cb022c14741158822105c2028115024715342a884fb0732031c068850909aa021c3644115821610440f08009002a153c27e82e100f6031c068850b0776135a03bc1a306f207841708009002a06f40db8115026201dc0af411586f20a9c20d41138a220c22086c419081a104c2a3854502170704003410785260baa080c61101a2) (q (ReplayFast.packedGroup 6 0x10ac09783df06ce14e20f0c10b0a7e04340c8854707920d2c2328491036711a408684bd0482062c286412389a6048c27a41a1838620e20c7c13f009905061808303060e0bf417c8140828b14ec1b385508283105403b8548802b0d9c00a405d878e0b74104805c825f0b54133411584b2078c1508112813f0d9c1f3816d08a500561ef842b105d00360068015013e045205dc18f0a05027e00a800d013e02be06984ce813f035400ac00d092e005425e4041892e0056068849a801b05fc0c882dd03c20c0c00a82a7001a058c09881a1009a0b9c268808705b20e34097849b099a02841e481ab02820fe404f848d094e04440938255084a082425881e100120794180830705f206fc05d80bf056a010405783410435050626884cd03220d2c260412f809a00340c8851109a204bc06984fc825f04bc06984f6825f06ac1e4823f054e0b9c04382d9071a06841808303060e0bf417c8077069607b403e849104e2111c113804f02d501360c78503093e034c26d4011826600440a08138802304cc0a28138801b05fc006852703720132006c17f00120054008800d042206cc026c303002a022c0c0839d02de04bc0268153086d08460048015002200340dc81b38956034c1ac41a1834213d416982cf036507fe06384ff0a12066c16841a1859206820f8c23d0a6a15440f884fd0142066c20d82d104de0c7a0fec1bf107107c61e483c70aa1068616582c5034107b61e4834b07e906ce0f0854505c214e20d0c1e100120054008800d07020b8427d411186fa0a84088419189da12d4069853682e70e74173809305b1059e06a812682af101c0f68367071502e6038882c815f10841bc81f9034602e421440ad815e02b43cc412b847a0d2c154411180e209b2082c0710475030e2198445069609041884045878a0e4411b820908da0d2c022848080bb0ab4168405188fa0b42022c275091900c6018804501a600c402885a30822167202dc0d3024d011601880510caa1044327403182ce030c02884050a1e00c4127804503460de40fc81f1017202140ec8429036604c2022c0310dc201443818167080a01140d381ab03b2068437340458dba059c0618051049e193415386fd00621b8438185110a1e101402d81a10dce047c04f834506a60d2c37a82e300ba0c5c08283e307ca0ef4159828305120e6c1cb83ed06160c2400e8335008a0842082c1d30ff9017637e80510e0600c437081670186093c32686dd00b60684373809f06a6047c20286f1075e1be41de806902560f8c3d8405b80a2093c0188167018610140ec810500b60ebc23183bd06e20172082c6dd00621b8408281730869027e1ca83c9013e0f0c1fc4105880a076436e864d00621b840d986e7023e065c3f6405b80b6055c1cb83bc8137094435040318c9a101428880c30a1e117435081b9011601443818167049e0a9c1ce847906ee0ef40c8823902e20c7418686f90dba01a419580310dce09a401e81ad04ba026c3b581fe8063030c2028051049e11e41ce83bd061a06e40458171063a0cac37e85110a1e1174350870302ce0684082810f02220aec15c82bf0b3600c40fe86f5069609042174251818a166a0abc35d02ad059e02881670e021c0c20486fc84631aa4063865482cf01440b3422f8b46034c32a416782ce102c20b870882cf1c3c20887068187014406180f102ce09f4078840b0186014416181678c42102c30f40f18c9a032e172861a818703c40b180510196030c0d08167045304040a7c60101d7034c2aa40c3819603c40b18051080a0764061825304fa104436f822f036a08c2061c40503b2186c0df80c30d41032e07880cb00a2143c20281a302c6093c1bc81f9107602e40f8842901d6205407b40eb829e04c40b0800501d5032e02880cb049d07c61e6822905fd040606880d50ac5032e1298405034607640df80cb03e103c6128829101e2040420281bb0126080c04681d9017e068c218429181e2101437086a10522068c21342918376024c2028203011a10c405f40f1875603c2129c621082218720e6c1690d3906de066856282d3031c3214051821601440db81690a2e14642028291066506de028810b0e0102d61d580b481130e64024831b07f901460288089082e07040db8399054e144c28a83d0836f022420b8318811301441ed85110a1e1bf4129807f87320222028c3db080a01440e683a507ba03840db85110dfa01fc12941b7839a038420283dd074a105c20a87050a2a01fe1e8828108ed01460288417082a070420287050c3a144c28a839907a21aac118405187b6101428785110dc2186c03f86fd04a606dc0e083990dce01241e883d3068a0a8c37a86ed0d561a8405181a900a2166a1dac0d10ac50dee068864482cf059c36e436b8b3e034c32843338d4e031c32943258d4a031c32843198e0a105437e42e5819e166a117c61d045e1b8a0b3c7030c361b8432681670dcd0b0e06a85a084fb034432a42538e16212c37f424f849e1c3437f84110e09093e12784191099093e37e840f0e1108c637e80cb0d4508be37481670c9d06c600d8040805300a41364031836208bc1188253049e09f401842bd86320b0423942ab874a05c2154c37b020d0a2e14d839105560aa403e425781520b0a11dc37d04ad01d603a872482d7021c311407580ea19b2044c1c1054e) (ReplayFast.packedGroup 6 0x140406284ba811302bc067810509a20a141cc841f07a6070400380890392136406684988393031c069849c824709541668424819f02bc1d481230ca20654326819f0c8a193c14d82c90062050432480cf10a2121c22f82eb049a158a067c36306ce033a091c123036b1bfc069859e8367034c2ba4123835e067c0d981b505a6034c2ba859d094612842c981c30342021c05f8393056a10f409d82a50246165a0dac0d300a215d20d9c0310a1e1b9c28886a10386068404380bf00a20ad421e86e102760a9421a8179042a05120d7c0c704a106a606985d0826704cc35e412580be01c415b805a819f049402d40c182461712057c0af0c9a040430040af815e033c0604111872604420b6c367059a0f9c0b68850830f0f240c34153873a0bc4045815282df18b40bb862e80571e54406879d0fd61f3c01587e080870234021415382a605ba0cbc2cd01cd064e166838e8207064c0814189832e062420884190bf9065e39b85ee80f701ec0cb839f0e9a10243a54197881a1064209874e8327064c20c84130be1064e1fd85ee832306ac0d786b680930704024418f881e1a520c4c5ed0bea103c2fc407b874601ec1a68754820717dc2f684150be903ce079824702050596189838881e703cc122824281e7177412485d4802b0e441e2801481d30f1414a86eb0dd20e44190801481c710fc0d580f2804b059407480250129009e1e781b510662054071828106ea009a05ec0871051023e05e8027011e08e2077c25101dd061606285bc80cf043c03340ef85ca1c0c288861b0a1e1a8441b86e7014211740774181878e0dba09bc1bb01c20b9c09b41758542099c21e411182ee044209dc36306ce04ec02d40ef8dc21b7407786e6824b0b5409d411386960612088c2cf00d20622020c235008103be1e480ee80a3073c02840a987aa02a2082c41f022501be150806e81d70b1407540ef83560e12055c7b901561e7a05dc0870171020e03a85af0bf220942e64021854e0df40388105022202541d7802080df01bc05d402180420efa00bc337002d0006000832f010607cc13c4013839605bc0b8812501de004a073c0e704c901760e8805d011a001c021405d83a2017402b828d017d02a60e480a90325059e1a88007069d04de0c0814a81e703cc246412d87d20f02093c1bf03b1016e02d86f8823706fc0a5405b82ea016c0c7811b0d0613bc2788127083201fc3424127831e1a0c08d812d09de13c4043813f038620e426880bf0d0e0b04342843d04fe0a942018677068a0924174829882371a0c3448411032219a421f8491088e05fc1bf81670c0e04b4093824d09de13c40b581bf009e015c0a5867d0d0a046c09b4191825a059c30384f109de11720c7c1670c0d00f621081b9007905d60ba805b0cde20dc096c12d0c6906362108202830b08f4112417582ce016c303413786960c3a09ac09303760e740b8810f017d04b6066812681ef0b9c096812904b60d8412b40b58dce065c3264091816a03da01ec2a7103e022c21b803d0471010e02980908037006c0d88042801f04d409b87aa8007000c0074165803e03a20a8c2a7103d052e0438455107103ce4138184807708ac1168345009e06341fc402b807603cc0154141882e05020a4c36902f605420a2c35508a504de3e981370f950506122831f05a104f606a8566827303542b84133818a17c208fc11f0fd9040e125824d0e7d004600881390265004609e801080570cc401583d9020504be1e2828682471064147411b881e0a2a089c39902e904360bb835681d70a4c10b40dd853a205a06bc0d701aa033c347407780ee17b431280cf0d1501de03b855b01a6182203bc0d500ed035e2f880d10ae103061da859a81770b540f540af81d6186a03bc5ed01a215b2033c09301b901860e3826880bb0d44060404d854e20aa022c29306dd00d631d828d04d5001e01a80bb000e00d42958837024500d601a804c80830b1c104822304ee0fc422c827305d500d601a800701ae20dc01a80d5015d00d600384af006a20dc020403582ca127a006c0d3095d001e006800709f2150406984c4800f137c01a800701a2034c24b4007832200d4022805d05960a6c11e82eb08b210cc030845b0856003403380070aa207c4229812f0289001e033803505960644022829b00ba08f4175845b085611240068077025e0114003407780ce00d41658191008a0a6c02e823d05d6116c2158449001a07fc0e18839056a099c003c17f01a6132400383c707ad019e0c78191006a011402e82cb053608f417584590866018406984cc80c30f24232405d806a034c260405181260aac15e811b017d01161808303060e0bf417c80770282103c27b854b027e0d6a01ac00d03220b7429f84f5021a028409181e10a8a0f1c169819b008a151c0288349068e070402e853904aa0a5c1b3814908a60184033847d090e120c2218441089a113c105821f04c200d429388450a1900d614b853f021a12540ed825903c6044c152850d029614c40fd83b103d200d4179405d8a8a14fc18082f9022a04bc13385270a660cfc15a805d067a20e43c581a90a05014627a81e10a8a066c16983c70246028429f810d001a064416e81b30a7204bc2998237074201420d9c4f503c2151429f810d03220d9c22981b3090901162a2810d05ba11b4022848d0a66)))) (q (q (ReplayFast.packedGroup 6 0x4fc0698102800b02240438003038602fc002803301a6068415a84d1027e00540058111021a016c2638174801702240438003038602fc002803301a6068415a84d1027e17ec261800a802b02240438003038602fc002803301a6068415a84d1027e019c25480150b8205d414d818100b5005604480870006070c05f81a1056a134409f80670e5e14a4005c3c702ea0112002c0890006021c05c84d1027e017c033883700ba000603680b9012a0014005807d07120bdc0988000801f06fc021400381a606fc0018089106e019c01d801d0312013404382e7011a02fc053802f001e00dc1528016801f000c0448087017e00bc02788370076019c046812910720ad400e818900aa020c01c80d9012e007c02d805700d600540eb800e802b00bc17a807b075a036405680aa8007022441b8067007600740c480550106021c04e8819012a0a8417a831700b6000c03d81bf02d6015c08b810f0212013c0588015043a00ac18a87bd0f8e060c07d407b87660532035c5b500f616aa02ac5850b12161c412858e807701ac04480870172016c0338837010e06fc0b58055011a00ec002c099054a00e4002801f00f901ae04480870172016c04a806b007701b40b58057009e00ec26584bf00f612ca02fc0e505f6037c18283830091013604284a4803b022402f801d0996104425f401d8776013400e81bf02d6023401d405f8112017c03388370102046c042c4cb095a20942544081899a12ac41284ae80bf017c05084050036049a02fc05f0112129c252811a80bf022402682a700ce20dc02f832d03f20de41cb81650101017e044816b011220dc03383bb00be021c05c805b052602dc042804d003a00ea05bc0df060a132c25684c70102066c1b181968163174c2e6807b0b8d028e41b80330b49019e044800983760384033800908b9019e04381bb017e0234070803a804706ec05f808d0846008c03340a18b5e10442da408b82ee0ac2022c04500b50226068814e8103006c102407d80360d0a03dc4110255019600d80ee80a7006c0af404b80360582024c01b02b900fe00d81a4800300040ad403b80ae001c0294023884e006e0d180008033021c0a14015810e006c01180948003000400a8019033e1cd200cc001002a1a3c00c862700761ca4024874f035604cc2a28543023606fc3a5842300f6202c0bc86d68077000400a80190c4e1a3c2a281330372022c0fe803f02d5006606b80158092000438180150002026c32640158002006429f8015010e067c399868b01761d0c01d874502ae069c0d581fd017e01d401fc10f007d00ee29e853f0235006600a80870002067c05d805b003206fc0b581fd00ae043c003803f0dce0b3420483c5032a012c246842b0075012e204843f0e4e11b4391403f81c211ec0b8403b871e1bfa00cc015000206fc0b58057000e143c0a5401581e200061d4819f0076006401f83c5081600040ca86fb0096016c00a80650ce218dc349812d0325019607e80158df6016c149840b059206ec070806509ee1a4c076825f002901960dd80e10df6016c149840b0592034c2fa84c1002a03b42ec83270b1900ee03b80198002006401d804b854e10dc0a9815903aa054201dc091000204d400cc001007e012c00c83c508160b240ca86fb033e016c1498105024a0d9c00a82f1074e0c8c15286d48033067c00c803a809700fc1e2840b00020b240ca82290df6016c149804b064a04941b3801505e20e9c0978323054a06b434d404b8df6016c149808b078a102c16481bb08960abc05f82bf06d604941b3838f012a0bc424381b1054a117c07580f305d5011e02b8568807f0124117402184fa183c069855c800302240008065033e008427484eb037e052c01dc13d0c0500860cf804a8033034c06885568003022416d817f078e033c2058001003201d40c88395087e1234249845f05de00fc010805b04aa0a4c083823301fa18dc0518081016e0b7c091822103de081c01d8680807f00fc1af8636807f031c194401980020654048802100b60734149814108160f1c1648395087e06ac100807d092608cc11e82ef003218ac32486470c9602dc0fa820e80330b2420581ab078e0a4c1ca807d049a03e2000c40b059206540008075087e123424982ed089210ac22f83e1067201dc043804d0776008402f805b0526041c131823303ce084c00c867b0036086200cc339014202c402382190de500060ca82290776008402f805b018a0a4c0a0840b078e0b2416d8395087e06ac03e848d049a08f421583e10676158c21f848d0892098c0ee882705da123c0d5839501ce0db41b28255078e028407181230162036c0c38121007e006400081de819f01241188049019e195406981d3099613340a540cf8092195402480d301a21572044c089019e01960cf8064819f0224024807b04620c9407f81cd053610fc247844f07e610d2044c04900f602240cf8195019e040408283c50592186404381250172026402d82a501d21b92082c02d0ce5040633a80d30ba5033e0cf837a81130224062c7a90c85022608083c7009201ec1648195018a033c21f848d085602241c7805b017601da067c6290db21d4c04383b902f202e40b6805a818b08bc21f848f089e10d41b5829b07e5022634980d30be9012605780cf04f60dcc044810509a2107c024816709e6) (ReplayFast.packedGroup 5 0x20dc00f8004800f002c3734005906e026a001c0010006026c00080030a1e144422e80ca800319342b180f50002015c326856302d6005a000c5630c9a03d432680030ac6137c26e80050caa042c1d4805d01aa180403f81fd010e20dc15a809700020042002c5630c96193432780030c86137c26e800f000e00143224007869608fc01883c903560104061864908b20354083860100de016a002c837002d000e0038005037a002401e801d0006031c00a4009800a06f40038091000604d4010840f0066011a003c013000600140de800709fa06ec07080b3008a035422e860e800f004c0018007026a15bc0048032800f004c0dd8093017e038402b8007004a117403b4025802606ec04980bf00ae013c00180090052009430285ff0696044c01d402581aa15840be8036800b002c002802502721832012c005004a0cca002c0310016004c327800500a21952002c0050016004c2b180930376016c126810708b202fc1fb80570c9500960dd8137106e00fc0ec80510845008e1508115017900160098005004a01441ed8022804b071c009401781aa1802002c0130376024c11c8005004a06ec09b82af002d009604680608027004c00fc0c70365004e0db862a800b007c14f817301260df4002839d002601cc00c401f80b20242008c3db070e002c00f81c3106e0684043808d007e0ad415f80bf01ee00bc0128010803f2154005802d028e007c0bb8048805b0f6c2af862d02de00b2024c3db0ac600b40a340478ade000c2f7403d831a00f2006c41d01920032022c5f30b02000c2b9404386d205ec0cc88088047024c011403b88ce062a01cc19500c900de1c8829b009e15b419183b7008e044c237403381aa182a016c02d066603340fb83930c5d00be0198658805b03341268636805706740774029847a09342b4401f82d20614335401d803a1a5c34684110d25007600e8691081a1a2a00ec419031d0066025805302aa00a200bc29f011d005600a84890d89002e069800a802b103c20886c0801b0c8c0bc880e8017031c0018574800b039406f804880070014044800309a204fc41b800b001a105420c873a801b029439e400b800a000c09f8067011220dc005800d002a016c00b84ad0a5a1494297824d0115005e04381a1056a134409f81c302ea02fa00ac0690222083403a824d0b6d003600280890006134409f8837010e003428d80b900bd003604480870006070c05f800d01a6028a006c00b000a022400181c303420ad409f8837002a003400c82a503520e4c165813b01a603042e6401581120014033883700f1002e00280890006134441b802c800b0224001800509a2)) (q (ReplayFast.packedGroup 3 0x1b8437f850f038e0da4373803f08a6121c226846b00b6008c046861b008609a423a4007800a1bfc00383a90002000c002816300121b740ce839302ee1a840e1808d001a1b9c01f8129023d00360e1819d006220dc42780350c36046403180dd015211c408e843b029100261d4803100561b72003c0050006000401886ff0dba1a84088813f00b600e407782d7016a20dc013400580160002001c001036a001400180f0800b08a4001c00300021ecc0008005001610d40bc8031000e016c15081c500e20ea400c8363028a0c8c37e4007886a05e41c9801b00620a5c04f83a90dfa00341f9847f0e05001600080070002) (q (ReplayFast.packedGroup 1 0xe00081af000a000c0008031000e002437086dd0d4206f407781c701690026002800300020024003800500061b7435083a9000a000c00080310386) (ReplayFast.packedGroup 0 0x10016026c00180010016143c288811b015d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12386 : (runProg 6 (evenMask 217) (s12386,get4 s12386 0) p12386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h72 h78 h87 h88 h92 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12386 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7725,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1879,Z3262,(R (R (R Z4906 u22 22) u78 78) u86 86)⟩,⟨(R u43 Z531 43),(R u107 Z2230 107),Z3875,(R (R Z5174 u78 78) u120 120)⟩,⟨Z1042,(R u113 Z2516 113),(R Z4234 u112 112),(R (R (R Z5501 u22 22) u86 86) u112 112)⟩,⟨Z1468,Z2991,(R Z4783 u72 72),(R Z6540 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),Z2009,(R u96 Z3303 96),(R (R Z4965 u22 22) u86 86)⟩,⟨(R u45 Z628 45),(R u107 Z2272 107),(R (R (R Z3990 u22 22) u72 72) u86 86),(R (R (R Z5217 u22 22) u86 86) u112 112)⟩,⟨Z1266,Z2645,Z4462,(R Z5658 u112 112)⟩,⟨(R u96 Z1549 96),(R u107 Z3041 107),(R (R (R Z4811 u22 22) u72 72) u86 86),Z7123⟩⟩,⟨⟨(R u65 Z221 65),Z2059,Z3658,(R (R (R Z5089 u22 22) u78 78) u86 86)⟩,⟨Z776,(R u109 Z2327 109),(R (R Z4036 u72 72) u120 120),(R Z5307 u120 120)⟩,⟨Z1316,(R (R Z2782 u86 86) u120 120),(R Z4700 u112 112),(R Z5846 u112 112)⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z3103 u92 92),(R Z4847 u72 72),Z7435⟩⟩,⟨⟨Z466,Z2176,Z3763,(R (R Z5123 u78 78) u120 120)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u43 Z2395 43) 45),(R Z4138 u78 78),(R (R (R Z5449 u22 22) u86 86) u112 112)⟩,⟨(R Z1359 u92 92),(R u113 Z2937 113),(R (R (R Z4752 u72 72) u78 78) u84 84),Z6120⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3182,(R (R Z4884 u72 72) u112 112),(R Z7526 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7739 u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u45 Z1892 45),Z3266,(R (R Z4917 u78 78) u120 120)⟩,⟨(R u107 Z547 107),(R u107 Z2238 107),Z3880,(R Z5182 u78 78)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u113 Z2521 113),Z4248,(R (R (R Z5505 u22 22) u86 86) u120 120)⟩,⟨Z1492,Z2996,(R (R Z4788 u72 72) u84 84),Z6612⟩⟩,⟨⟨(R u65 Z71 65),Z2041,Z3325,(R Z5053 u120 120)⟩,⟨(R u109 Z660 109),(R u45 Z2299 45),(R Z4002 u72 72),(R (R Z5221 u22 22) u86 86)⟩,⟨Z1301,(R (R Z2676 u84 84) u120 120),Z4502,(R Z5700 u112 112)⟩,⟨Z1584,Z3063,(R Z4830 u72 72),Z7191⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z2066,Z3708,(R (R (R Z5094 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z782 16),(R u45 Z2332 45),(R Z4044 u72 72),(R (R (R Z5324 u22 22) u84 84) u86 86)⟩,⟨Z1322,Z2793,(R Z4716 u120 120),(R (R Z5865 u112 112) u120 120)⟩,⟨Z1614,(R u45 Z3121 45),(R Z4853 u72 72),Z7442⟩⟩,⟨⟨Z478,Z2203,Z3829,(R Z5132 u78 78)⟩,⟨(R (R Z930 u84 84) u86 86),(R u16 Z2455 16),(R Z4146 u78 78),(R (R (R Z5460 u22 22) u86 86) u120 120)⟩,⟨Z1398,Z2959,(R (R Z4761 u72 72) u78 78),Z6160⟩,⟨Z1745,Z3206,(R Z4892 u72 72),Z7587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z1930 109),Z3272,(R (R Z4922 u22 22) u86 86)⟩,⟨(R u107 Z556 107),Z2242,Z3884,(R (R Z5186 u78 78) u112 112)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R u113 Z2552 113),(R (R (R Z4352 u22 22) u86 86) u112 112),(R Z5593 u112 112)⟩,⟨Z1516,(R u43 Z3005 43),(R (R (R Z4800 u22 22) u72 72) u86 86),Z6785⟩⟩,⟨⟨(R u65 Z117 65),Z2048,Z3488,(R Z5062 u78 78)⟩,⟨Z696,(R u109 Z2315 109),(R Z4020 u72 72),(R Z5254 u120 120)⟩,⟨Z1306,(R u49 Z2694 49),(R Z4604 u112 112),(R Z5733 u112 112)⟩,⟨(R u96 Z1599 96),Z3073,(R Z4835 u72 72),Z7244⟩⟩,⟨⟨Z309,(R (R (R Z2099 u72 72) u112 112) u120 120),Z3733,(R (R (R Z5099 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z790 16),(R u45 Z2337 45),(R (R Z4062 u22 22) u86 86),(R (R Z5359 u84 84) u120 120)⟩,⟨Z1330,(R u87 Z2833 87),Z4732,(R Z5869 u120 120)⟩,⟨(R u87 Z1618 87),(R u109 Z3143 109),(R Z4857 u72 72),(R Z7451 u92 92)⟩⟩,⟨⟨Z501,(R u43 Z2212 43),Z3859,(R (R Z5144 u78 78) u120 120)⟩,⟨Z991,(R u49 Z2495 49),(R Z4168 u78 78),(R (R Z5478 u22 22) u86 86)⟩,⟨(R Z1411 u92 92),Z2973,(R (R Z4766 u72 72) u78 78),Z6340⟩,⟨(R u43 Z1789 43),Z3232,(R (R Z4896 u72 72) u112 112),(R Z7691 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1992,Z3281,(R (R Z4955 u22 22) u86 86)⟩,⟨(R (R Z614 u80 80) u92 92),(R u43 Z2247 43),(R (R Z3978 u72 72) u78 78),(R Z5196 u84 84)⟩,⟨(R u87 Z1190 87),(R u49 Z2588 49),(R (R Z4364 u22 22) u86 86),(R Z5644 u112 112)⟩,⟨Z1526,(R u107 Z3031 107),(R (R (R Z4806 u22 22) u72 72) u86 86),Z6912⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z2054,Z3519,(R Z5072 u78 78)⟩,⟨(R Z772 u80 80),(R u109 Z2321 109),(R Z4028 u72 72),(R Z5293 u112 112)⟩,⟨Z1311,Z2734,(R Z4676 u112 112),(R Z5747 u120 120)⟩,⟨(R u96 (R u87 Z1603 87) 96),Z3078,(R Z4842 u72 72),Z7260⟩⟩,⟨⟨(R u65 Z437 65),(R u109 (R u107 Z2139 107) 109),Z3758,(R Z5116 u78 78)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2363 109),(R Z4122 u78 78),(R (R Z5414 u84 84) u120 120)⟩,⟨Z1352,Z2854,(R Z4745 u72 72),Z5996⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u109 Z3151 109),(R (R Z4872 u72 72) u120 120),(R Z7512 u92 92)⟩⟩,⟨⟨(R Z508 u78 78),(R u43 Z2225 43),Z3866,(R (R Z5161 u78 78) u120 120)⟩,⟨Z998,(R u113 Z2509 113),(R Z4180 u78 78),(R (R (R Z5494 u22 22) u86 86) u112 112)⟩,⟨Z1422,Z2985,(R Z4773 u72 72),Z6392⟩,⟨Z1833,Z3237,(R (R Z4900 u72 72) u120 120),(R Z7696 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7726,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1880,Z3263,(R Z4910 u78 78)⟩,⟨(R u43 Z532 43),(R u107 Z2233 107),Z3876,(R (R Z5179 u78 78) u120 120)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u113 Z2518 113),(R Z4236 u112 112),(R (R (R Z5502 u22 22) u86 86) u112 112)⟩,⟨Z1477,Z2993,(R (R (R (R Z4784 u22 22) u72 72) u84 84) u86 86),(R Z6560 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),Z2017,(R (R Z3311 u112 112) u120 120),Z4983⟩,⟨(R u45 Z634 45),(R u107 Z2276 107),(R (R (R Z3992 u22 22) u72 72) u86 86),(R (R (R Z5218 u22 22) u86 86) u120 120)⟩,⟨Z1281,Z2646,Z4464,(R Z5688 u112 112)⟩,⟨(R u96 Z1558 96),(R u107 Z3042 107),(R (R (R Z4812 u22 22) u72 72) u86 86),Z7126⟩⟩,⟨⟨(R u65 Z225 65),Z2060,Z3665,(R (R (R Z5090 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z778 16),(R u109 Z2328 109),(R Z4038 u72 72),(R Z5309 u120 120)⟩,⟨Z1318,(R (R Z2783 u86 86) u120 120),(R Z4702 u112 112),(R (R Z5853 u112 112) u120 120)⟩,⟨(R u96 Z1608 96),(R Z3104 u92 92),(R Z4848 u72 72),Z7436⟩⟩,⟨⟨Z471,Z2177,Z3769,(R Z5124 u78 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u107 Z2419 107) 109),(R Z4140 u78 78),(R (R (R Z5450 u22 22) u86 86) u120 120)⟩,⟨Z1360,Z2946,(R (R (R (R Z4753 u22 22) u72 72) u78 78) u86 86),(R Z6132 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3202,(R (R Z4889 u72 72) u112 112),(R Z7578 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7747 u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u45 Z1905 45),Z3267,(R Z4918 u78 78)⟩,⟨(R u107 Z548 107),(R u107 Z2239 107),Z3881,(R (R (R Z5183 u78 78) u112 112) u120 120)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u113 Z2549 113),Z4252,(R (R Z5506 u22 22) u86 86)⟩,⟨Z1513,Z2998,(R (R Z4790 u72 72) u84 84),Z6613⟩⟩,⟨⟨(R u1 Z91 1),Z2043,Z3452,(R (R (R Z5058 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z682 16),(R u45 Z2309 45),(R Z4004 u72 72),Z5239⟩,⟨Z1302,(R (R Z2677 u84 84) u120 120),(R Z4536 u112 112),(R Z5701 u112 112)⟩,⟨Z1585,Z3065,(R Z4831 u72 72),Z7201⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z2067,Z3710,(R (R (R Z5095 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z784 16),(R u45 Z2333 45),(R Z4046 u72 72),(R (R Z5347 u84 84) u112 112)⟩,⟨Z1323,Z2795,(R Z4720 u120 120),(R Z5866 u112 112)⟩,⟨(R u87 Z1615 87),(R u109 Z3134 109),(R (R Z4854 u72 72) u112 112),Z7443⟩⟩,⟨⟨Z488,Z2204,Z3830,(R (R Z5133 u78 78) u112 112)⟩,⟨(R (R Z932 u84 84) u86 86),Z2456,(R Z4148 u78 78),(R (R Z5461 u22 22) u86 86)⟩,⟨(R Z1407 u92 92),Z2962,(R (R Z4762 u72 72) u78 78),Z6204⟩,⟨Z1775,Z3207,(R Z4893 u72 72),(R Z7592 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1955,Z3275,Z4925⟩,⟨(R u107 Z557 107),(R u43 Z2243 43),Z3885,(R (R Z5187 u78 78) u120 120)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R u113 Z2555 113),(R (R (R Z4354 u22 22) u86 86) u120 120),Z5623⟩,⟨Z1518,(R u43 Z3009 43),(R (R (R Z4801 u22 22) u72 72) u86 86),Z6801⟩⟩,⟨⟨(R u65 Z127 65),Z2049,Z3498,(R Z5066 u78 78)⟩,⟨Z724,(R u109 Z2316 109),(R Z4022 u72 72),Z5261⟩,⟨Z1308,(R u113 Z2708 113),(R Z4632 u112 112),(R (R Z5743 u112 112) u120 120)⟩,⟨(R u96 (R u87 Z1600 87) 96),Z3074,(R Z4836 u72 72),Z7246⟩⟩,⟨⟨(R u87 Z340 87),(R (R (R Z2101 u72 72) u112 112) u120 120),Z3735,(R (R (R Z5100 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z792 16),(R u45 Z2339 45),(R Z4104 u112 112),(R Z5362 u84 84)⟩,⟨Z1339,Z2842,(R (R Z4733 u72 72) u78 78),(R Z5870 u120 120)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R u109 Z3145 109),(R Z4858 u72 72),(R Z7452 u92 92)⟩⟩,⟨⟨Z505,(R u43 Z2213 43),Z3860,(R Z5145 u78 78)⟩,⟨Z992,(R u49 Z2505 49),(R (R Z4170 u78 78) u112 112),(R (R (R Z5484 u22 22) u86 86) u120 120)⟩,⟨Z1415,Z2976,(R (R Z4767 u72 72) u78 78),Z6352⟩,⟨(R u43 Z1804 43),Z3234,(R (R Z4897 u72 72) u112 112),(R Z7692 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1994,Z3291,(R (R (R Z4961 u22 22) u86 86) u112 112)⟩,⟨(R Z615 u92 92),(R u43 Z2248 43),(R (R Z3980 u72 72) u78 78),(R Z5199 u84 84)⟩,⟨(R u87 Z1193 87),(R u113 Z2602 113),Z4426,(R Z5645 u112 112)⟩,⟨Z1529,(R u107 Z3033 107),(R (R (R (R Z4808 u22 22) u72 72) u86 86) u112 112),Z6991⟩⟩,⟨⟨(R u1 Z200 1),Z2056,Z3564,(R (R (R (R Z5073 u22 22) u78 78) u84 84) u86 86)⟩,⟨(R Z773 u80 80),(R u109 Z2324 109),(R (R Z4030 u72 72) u112 112),(R (R Z5303 u112 112) u120 120)⟩,⟨Z1312,Z2736,Z4692,(R Z5748 u120 120)⟩,⟨(R u96 Z1604 96),(R Z3100 u92 92),(R Z4843 u72 72),Z7400⟩⟩,⟨⟨(R u65 Z440 65),(R u109 (R u107 Z2140 107) 109),Z3759,(R Z5118 u78 78)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 (R u43 Z2383 43) 45),(R Z4124 u78 78),(R (R Z5437 u22 22) u86 86)⟩,⟨(R Z1354 u92 92),(R Z2865 u24 24),(R (R Z4747 u72 72) u120 120),Z6000⟩,⟨Z1678,Z3158,(R Z4873 u72 72),Z7517⟩⟩,⟨⟨(R Z510 u78 78),(R u107 Z2227 107),Z3868,(R (R Z5168 u78 78) u120 120)⟩,⟨Z1003,(R u113 Z2510 113),(R Z4184 u78 78),(R (R (R Z5495 u22 22) u86 86) u120 120)⟩,⟨Z1429,Z2987,(R Z4777 u72 72),(R Z6412 u92 92)⟩,⟨Z1862,Z3258,(R Z4901 u72 72),Z7703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7729,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1882,Z3264,(R Z4914 u78 78)⟩,⟨(R u107 Z542 107),(R u107 Z2236 107),Z3877,(R Z5180 u78 78)⟩,⟨(R u87 Z1083 87),(R u113 Z2519 113),(R Z4240 u120 120),(R (R (R Z5503 u22 22) u86 86) u120 120)⟩,⟨Z1489,Z2994,(R (R Z4786 u72 72) u84 84),Z6584⟩⟩,⟨⟨(R u65 Z69 65),Z2020,Z3321,(R (R Z5047 u112 112) u120 120)⟩,⟨(R u109 Z657 109),(R u107 Z2277 107),(R Z3998 u72 72),(R (R Z5219 u22 22) u86 86)⟩,⟨Z1283,Z2647,Z4470,(R (R Z5698 u112 112) u120 120)⟩,⟨(R (R Z1570 u78 78) u86 86),(R u107 Z3044 107),(R Z4827 u72 72),Z7127⟩⟩,⟨⟨(R u65 Z231 65),Z2063,Z3680,(R (R (R Z5091 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z779 16),(R u45 Z2330 45),(R Z4040 u72 72),Z5311⟩,⟨Z1320,Z2787,(R Z4704 u112 112),(R (R Z5863 u112 112) u120 120)⟩,⟨(R u87 Z1609 87),(R u45 Z3108 45),(R Z4850 u72 72),Z7438⟩⟩,⟨⟨Z472,Z2178,Z3773,(R Z5125 u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2420 107) 109),(R Z4142 u78 78),(R (R Z5455 u22 22) u86 86)⟩,⟨Z1365,Z2952,(R (R Z4755 u72 72) u78 78),Z6136⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3204,(R (R Z4890 u72 72) u120 120),Z7583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7760 u92 92),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1913,Z3269,(R Z4919 u78 78)⟩,⟨(R u107 Z551 107),(R u107 Z2240 107),Z3882,(R (R Z5184 u78 78) u112 112)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R u113 Z2550 113),(R (R Z4296 u84 84) u112 112),(R (R Z5507 u22 22) u86 86)⟩,⟨Z1514,Z2999,(R (R (R Z4795 u72 72) u84 84) u120 120),Z6620⟩⟩,⟨⟨(R u1 Z100 1),Z2044,Z3464,(R Z5060 u78 78)⟩,⟨(R u16 Z683 16),(R u45 Z2312 45),(R Z4006 u72 72),Z5251⟩,⟨Z1304,(R (R Z2679 u84 84) u120 120),(R Z4538 u120 120),(R Z5704 u120 120)⟩,⟨Z1588,Z3067,(R Z4832 u72 72),(R Z7238 u92 92)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z2069,Z3713,(R (R (R (R Z5097 u22 22) u78 78) u86 86) u112 112)⟩,⟨(R u16 Z786 16),(R u45 Z2335 45),(R Z4048 u72 72),(R Z5352 u84 84)⟩,⟨Z1325,(R u87 Z2828 87),Z4724,(R Z5867 u112 112)⟩,⟨(R u87 Z1616 87),(R u109 Z3137 109),(R (R Z4855 u72 72) u120 120),(R Z7444 u92 92)⟩⟩,⟨⟨Z499,Z2205,Z3854,(R (R Z5134 u78 78) u120 120)⟩,⟨(R Z959 u23 23),(R u49 Z2490 49),(R Z4164 u78 78),(R (R (R Z5476 u22 22) u86 86) u112 112)⟩,⟨(R Z1408 u92 92),Z2963,(R (R (R Z4764 u72 72) u78 78) u120 120),Z6316⟩,⟨Z1780,Z3210,(R (R (R Z4894 u72 72) u112 112) u120 120),(R Z7688 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1959,Z3276,(R Z4933 u120 120)⟩,⟨(R (R Z612 u80 80) u92 92),(R u43 Z2244 43),(R Z3954 u112 112),(R (R Z5189 u78 78) u120 120)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R u113 Z2557 113),(R (R (R Z4356 u22 22) u86 86) u120 120),(R Z5638 u112 112)⟩,⟨Z1519,(R u43 Z3018 43),(R (R (R Z4802 u22 22) u72 72) u86 86),(R Z6843 u92 92)⟩⟩,⟨⟨Z151,Z2051,Z3500,(R Z5067 u78 78)⟩,⟨(R u16 Z732 16),(R u109 Z2317 109),(R Z4024 u72 72),(R Z5263 u112 112)⟩,⟨Z1309,(R u113 Z2712 113),Z4648,(R Z5745 u112 112)⟩,⟨(R u96 Z1601 96),Z3075,(R Z4837 u72 72),Z7247⟩⟩,⟨⟨(R u87 Z343 87),(R u45 (R u43 Z2103 43) 45),Z3739,(R (R (R Z5101 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z795 16),(R u109 Z2360 109),Z4116,(R Z5364 u84 84)⟩,⟨Z1341,Z2851,(R (R (R Z4736 u22 22) u72 72) u86 86),(R Z5871 u120 120)⟩,⟨(R u96 Z1655 96),(R u109 Z3147 109),(R Z4868 u72 72),Z7459⟩⟩,⟨⟨(R Z506 u78 78),(R u43 Z2216 43),Z3861,(R Z5147 u78 78)⟩,⟨Z993,(R u113 Z2506 113),(R (R Z4172 u78 78) u112 112),(R (R (R Z5489 u22 22) u86 86) u112 112)⟩,⟨Z1416,Z2978,(R (R (R Z4769 u22 22) u72 72) u86 86),Z6368⟩,⟨(R u107 Z1815 107),Z3235,(R (R Z4898 u72 72) u120 120),(R Z7693 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1995,(R u96 Z3294 96),(R (R (R Z4962 u22 22) u86 86) u120 120)⟩,⟨(R (R Z616 u80 80) u92 92),(R u43 Z2252 43),(R Z3982 u72 72),(R (R Z5210 u22 22) u86 86)⟩,⟨Z1254,(R u113 Z2605 113),(R Z4450 u112 112),(R Z5646 u112 112)⟩,⟨Z1538,(R u107 Z3035 107),(R (R (R (R Z4809 u22 22) u72 72) u86 86) u120 120),(R Z6996 u92 92)⟩⟩,⟨⟨(R u1 Z206 1),Z2057,Z3574,(R (R Z5079 u78 78) u84 84)⟩,⟨(R Z774 u80 80),(R u109 Z2325 109),(R (R Z4032 u72 72) u112 112),(R Z5305 u112 112)⟩,⟨Z1314,Z2748,(R (R Z4694 u112 112) u120 120),Z5750⟩,⟨(R u96 Z1605 96),(R Z3101 u92 92),(R (R Z4844 u72 72) u112 112),Z7418⟩⟩,⟨⟨(R u65 Z446 65),(R u109 (R u107 Z2141 107) 109),Z3761,(R Z5121 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2393 43) 45),(R (R (R Z4130 u22 22) u78 78) u86 86),(R (R (R Z5438 u22 22) u86 86) u112 112)⟩,⟨(R Z1355 u92 92),(R u113 Z2928 113),(R Z4750 u72 72),Z6020⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3179,(R (R Z4879 u72 72) u120 120),Z7520⟩⟩,⟨⟨(R Z511 u78 78),(R u107 Z2228 107),Z3873,(R Z5172 u78 78)⟩,⟨Z1004,(R u113 Z2513 113),(R Z4188 u78 78),(R (R (R (R Z5499 u22 22) u86 86) u112 112) u120 120)⟩,⟨Z1433,Z2988,(R Z4778 u72 72),Z6440⟩,⟨Z1869,Z3260,(R Z4902 u72 72),Z7708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7732,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1890,Z3265,(R Z4915 u78 78)⟩,⟨(R u107 Z545 107),(R u107 Z2237 107),Z3878,(R Z5181 u78 78)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u113 Z2520 113),Z4244,(R (R (R Z5504 u22 22) u86 86) u120 120)⟩,⟨Z1490,Z2995,(R (R Z4787 u72 72) u84 84),Z6592⟩⟩,⟨⟨(R u65 Z70 65),Z2021,Z3322,(R Z5049 u112 112)⟩,⟨(R u109 Z659 109),(R u107 Z2278 107),(R Z4000 u72 72),(R (R Z5220 u22 22) u86 86)⟩,⟨Z1293,Z2648,(R Z4496 u112 112),(R Z5699 u112 112)⟩,⟨Z1572,Z3047,(R Z4829 u72 72),Z7160⟩⟩,⟨⟨Z247,Z2064,Z3684,(R (R (R Z5093 u22 22) u78 78) u86 86)⟩,⟨(R u16 Z781 16),(R u45 Z2331 45),(R Z4042 u72 72),(R (R (R (R Z5322 u22 22) u84 84) u86 86) u112 112)⟩,⟨Z1321,Z2790,(R Z4708 u112 112),(R (R Z5864 u112 112) u120 120)⟩,⟨Z1610,(R u45 Z3115 45),(R Z4852 u72 72),Z7439⟩⟩,⟨⟨Z477,Z2202,Z3826,(R Z5126 u78 78)⟩,⟨(R Z905 u22 22),(R u109 (R u107 Z2421 107) 109),(R Z4144 u78 78),(R (R (R Z5459 u22 22) u86 86) u112 112)⟩,⟨Z1383,Z2958,(R (R Z4757 u72 72) u78 78),Z6140⟩,⟨Z1731,Z3205,(R Z4891 u72 72),Z7586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7762 u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u109 Z1918 109),Z3270,(R Z4920 u78 78)⟩,⟨(R u107 Z554 107),(R u107 Z2241 107),Z3883,(R (R Z5185 u78 78) u112 112)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R u113 Z2551 113),(R (R (R Z4350 u22 22) u86 86) u112 112),(R (R Z5508 u22 22) u86 86)⟩,⟨Z1515,(R u43 Z3002 43),(R (R Z4798 u72 72) u84 84),Z6680⟩⟩,⟨⟨(R u65 Z115 65),Z2046,Z3465,(R Z5061 u78 78)⟩,⟨(R u16 Z685 16),(R u109 Z2313 109),(R Z4008 u72 72),(R Z5253 u112 112)⟩,⟨Z1305,(R (R Z2680 u84 84) u120 120),Z4546,Z5705⟩,⟨Z1591,Z3070,(R (R Z4834 u72 72) u120 120),Z7243⟩⟩,⟨⟨Z300,Z2076,Z3719,(R (R (R (R Z5098 u22 22) u78 78) u86 86) u120 120)⟩,⟨(R u16 Z788 16),(R u45 Z2336 45),(R Z4052 u78 78),(R Z5356 u84 84)⟩,⟨Z1327,(R u87 Z2831 87),Z4728,(R Z5868 u112 112)⟩,⟨Z1617,(R u109 Z3141 109),(R Z4856 u72 72),(R Z7448 u92 92)⟩⟩,⟨⟨Z500,(R u43 Z2210 43),Z3858,(R Z5142 u78 78)⟩,⟨(R u87 Z979 87),(R u49 Z2491 49),(R Z4166 u78 78),(R (R (R Z5477 u22 22) u86 86) u120 120)⟩,⟨(R Z1409 u92 92),Z2965,(R (R Z4765 u72 72) u78 78),Z6320⟩,⟨Z1784,Z3211,(R (R Z4895 u72 72) u112 112),(R Z7690 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1991,Z3278,(R (R Z4954 u22 22) u86 86)⟩,⟨(R Z613 u80 80),(R u43 Z2245 43),(R Z3976 u72 72),(R Z5191 u78 78)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R u113 Z2558 113),(R (R Z4362 u22 22) u86 86),(R (R Z5643 u112 112) u120 120)⟩,⟨Z1525,(R u107 Z3028 107),(R (R (R Z4804 u22 22) u72 72) u86 86),Z6858⟩⟩,⟨⟨Z182,Z2052,Z3517,(R (R Z5069 u78 78) u120 120)⟩,⟨Z750,(R u109 Z2320 109),(R Z4026 u72 72),(R Z5264 u120 120)⟩,⟨Z1310,(R u113 Z2713 113),(R Z4656 u112 112),(R Z5746 u112 112)⟩,⟨(R u96 Z1602 96),Z3077,(R Z4838 u72 72),(R Z7256 u92 92)⟩⟩,⟨⟨(R u87 Z346 87),(R u109 (R u107 Z2129 107) 109),Z3756,(R Z5115 u78 78)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2361 109),Z4120,(R (R Z5410 u84 84) u112 112)⟩,⟨Z1343,Z2852,(R Z4740 u72 72),Z5872⟩,⟨(R u96 (R u88 Z1666 88) 96),(R u109 Z3150 109),(R Z4870 u72 72),Z7463⟩⟩,⟨⟨(R Z507 u78 78),(R u43 Z2222 43),Z3863,(R Z5159 u78 78)⟩,⟨Z997,(R u113 Z2508 113),(R (R Z4176 u78 78) u120 120),(R (R (R Z5490 u22 22) u86 86) u120 120)⟩,⟨Z1417,Z2984,(R Z4772 u72 72),Z6372⟩,⟨(R u107 Z1819 107),Z3236,(R (R Z4899 u72 72) u120 120),(R Z7695 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1999,(R u96 Z3297 96),(R (R Z4964 u22 22) u86 86)⟩,⟨(R (R Z617 u80 80) u92 92),(R u107 Z2271 107),(R Z3984 u72 72),(R (R Z5215 u22 22) u86 86)⟩,⟨Z1255,(R u113 Z2613 113),(R Z4452 u112 112),(R Z5648 u120 120)⟩,⟨(R u96 Z1546 96),(R u107 Z3037 107),(R (R (R Z4810 u22 22) u72 72) u86 86),Z7004⟩⟩,⟨⟨(R u1 Z213 1),Z2058,Z3591,(R (R (R Z5084 u78 78) u84 84) u120 120)⟩,⟨(R Z775 u80 80),(R u109 Z2326 109),(R (R Z4034 u72 72) u120 120),(R Z5306 u112 112)⟩,⟨Z1315,(R Z2781 u120 120),(R (R Z4696 u112 112) u120 120),(R Z5792 u120 120)⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z3102 u92 92),(R (R Z4845 u72 72) u120 120),(R Z7434 u92 92)⟩⟩,⟨⟨Z459,Z2175,Z3762,(R (R Z5122 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2394 43) 45),(R (R (R Z4132 u22 22) u78 78) u86 86),(R (R (R Z5439 u22 22) u86 86) u120 120)⟩,⟨(R Z1356 u92 92),(R u113 Z2934 113),(R (R Z4751 u72 72) u78 78),Z6116⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3181,(R Z4883 u72 72),Z7521⟩⟩,⟨⟨(R u43 Z522 43),(R u107 Z2229 107),Z3874,(R (R Z5173 u78 78) u112 112)⟩,⟨Z1009,(R u113 Z2515 113),Z4224,(R (R (R Z5500 u22 22) u86 86) u112 112)⟩,⟨Z1466,Z2989,(R (R Z4780 u72 72) u120 120),(R Z6536 u92 92)⟩,⟨Z1873,Z3261,(R (R Z4905 u78 78) u84 84),Z7722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12386 ok12386)
