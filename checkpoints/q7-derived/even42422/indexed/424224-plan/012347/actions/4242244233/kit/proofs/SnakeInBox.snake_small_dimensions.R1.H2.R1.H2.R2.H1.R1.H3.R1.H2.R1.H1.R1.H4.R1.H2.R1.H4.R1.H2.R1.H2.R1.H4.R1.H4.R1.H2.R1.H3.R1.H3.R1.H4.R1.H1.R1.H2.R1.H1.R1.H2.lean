import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26966 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218465) (lf 3589) (lf 3589)) (node (lf 6587436581) (lf 57390) (lf 6587436581) (lf 6587436581)) (node (lf 52792967) (lf 8175711867140104) (lf 52792967) (lf 52792967)) (lf 60136109)) (node (node (lf 27015844485) (lf 51175464) (lf 27015844485) (lf 27015844485)) (node (lf 8468585999) (lf 15348101308424) (lf 8468585999) (lf 8468585999)) (node (lf 32132404879) (lf 9019312975142926) (lf 32132404879) (lf 32132404879)) (lf 66973415)) (node (node (lf 4464137) (lf 23125317656) (lf 4464137) (lf 4464137)) (node (lf 49638067) (lf 16795915315236) (lf 49638067) (lf 49638067)) (node (lf 56988313) (lf 9020278000614436) (lf 56988313) (lf 56988313)) (lf 17346912865)) (node (node (lf 14863981684872) (lf 33855430684) (lf 14863981684872) (lf 14863981684872)) (node (lf 8202775085) (lf 17622165946428) (lf 8202775085) (lf 8202775085)) (node (lf 124611) (lf 8597929704060976) (lf 124611) (lf 124611)) (lf 219439))) (node (node (node (lf 83603) (lf 218023) (lf 83603) (lf 83603)) (node (lf 5370334616419582986) (lf 25012237366) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 61182661) (lf 9017388561344524) (lf 61182661) (lf 61182661)) (lf 34288291535)) (node (node (lf 44898955) (lf 53577292) (lf 44898955) (lf 44898955)) (node (lf 90673) (lf 15348102357004) (lf 90673) (lf 90673)) (node (lf 108179) (lf 9018626585676820) (lf 108179) (lf 108179)) (lf 33355323)) (node (node (lf 12114126772360) (lf 41434140) (lf 12114126772360) (lf 12114126772360)) (node (lf 93751) (lf 16795915839526) (lf 93751) (lf 93751)) (node (lf 128723) (lf 6908253855309862) (lf 128723) (lf 128723)) (lf 203021)) (node (node (lf 81439) (lf 33864349726) (lf 81439) (lf 81439)) (node (lf 33872508084) (lf 5005819820644360) (lf 33872508084) (lf 33872508084)) (node (lf 117413) (lf 9023166097707058) (lf 117413) (lf 117413)) (lf 220471))) (node (node (node (lf 39131781) (lf 210303) (lf 39131781) (lf 39131781)) (node (lf 8199099941) (lf 34140126266) (lf 8199099941) (lf 8199099941)) (node (lf 54367883) (lf 9018900389843980) (lf 54367883) (lf 54367883)) (lf 124531)) (node (node (lf 23257750155) (lf 28505325652) (lf 23257750155) (lf 23257750155)) (node (lf 46487696) (lf 14525348215822) (lf 46487696) (lf 46487696)) (node (lf 61017) (lf 9023574388038676) (lf 61017) (lf 61017)) (lf 67500795)) (node (node (lf 4974933053048890372) (lf 23580) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25683644055) (lf 14525088692272) (lf 25683644055) (lf 25683644055)) (node (lf 32815645) (lf 8389845784776742) (lf 32815645) (lf 32815645)) (lf 218397)) (node (node (lf 25442841) (lf 55617576) (lf 25442841) (lf 25442841)) (node (lf 34275686047) (lf 5992631513925640) (lf 34275686047) (lf 34275686047)) (node (lf 60657319) (lf 9023998784497774) (lf 60657319) (lf 60657319)) (lf 213321))) (node (node (node (lf 43851399) (lf 42807320) (lf 43851399) (lf 43851399)) (node (lf 45438605) (lf 34146942036) (lf 45438605) (lf 45438605)) (node (lf 58038981) (lf 9020687096252428) (lf 58038981) (lf 58038981)) (lf 66448101)) (node (node (lf 4866635141830415366) (lf 37772304) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8527424074368146) (lf 17622155460628) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 114327) (lf 6697147352768548) (lf 114327) (lf 114327)) (lf 6886012573489609790)) (node (node (lf 40185491) (lf 54041628) (lf 40185491) (lf 40185491)) (node (lf 25685227179) (lf 15349722937394) (lf 25685227179) (lf 25685227179)) (node (lf 51779) (lf 8386822664648746) (lf 51779) (lf 51779)) (lf 214313)) (node (node (lf 5263726380768838660) (lf 25009615916) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5840189336398889988) (lf 6626362533106696) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 29152811) (lf 214357)))) (node (node (node (node (lf 69253) (lf 202083) (lf 69253) (lf 69253)) (node (lf 14105727527) (lf 24474840116) (lf 14105727527) (lf 14105727527)) (node (lf 102985) (lf 8386955540200456) (lf 102985) (lf 102985)) (lf 31466821804)) (node (node (lf 13763258682500) (lf 83502) (lf 13763258682500) (lf 13763258682500)) (node (lf 6319525391) (lf 15971274248200) (lf 6319525391) (lf 6319525391)) (node (lf 54368913) (lf 8386818906552334) (lf 54368913) (lf 54368913)) (lf 131831)) (node (node (lf 6581131785) (lf 25004373016) (lf 6581131785) (lf 6581131785)) (node (lf 32932981427) (lf 17614231354916) (lf 32932981427) (lf 32932981427)) (node (lf 42571) (lf 8600951750447140) (lf 42571) (lf 42571)) (lf 201987)) (node (node (lf 15482395) (lf 41439262) (lf 15482395) (lf 15482395)) (node (lf 16793237037) (lf 16795922131006) (lf 16793237037) (lf 16793237037)) (node (lf 30724709) (lf 8176266991667248) (lf 30724709) (lf 30724709)) (lf 207153))) (node (node (node (lf 9703941) (lf 205173) (lf 9703941) (lf 9703941)) (node (lf 5372024291182003210) (lf 28501911606) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 61190857) (lf 6625950753114124) (lf 61190857) (lf 61190857)) (lf 34154075342)) (node (node (lf 44906123) (lf 55674452) (lf 44906123) (lf 44906123)) (node (lf 6589010449) (lf 14525347691532) (lf 6589010449) (lf 6589010449)) (node (lf 6128138514200037396) (lf 8174888844025876) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66451131)) (node (node (lf 40708755) (lf 24441802780) (lf 40708755) (lf 40708755)) (node (lf 10915272581735462) (lf 15348110221354) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 128667) (lf 9019316196368422) (lf 128667) (lf 128667)) (lf 206095)) (node (node (lf 25677344399) (lf 23592) (lf 25677344399) (lf 25677344399)) (node (lf 8471211567) (lf 6624300948789256) (lf 8471211567) (lf 8471211567)) (node (lf 118375) (lf 9020281221839932) (lf 118375) (lf 118375)) (lf 219451))) (node (node (node (lf 51718789) (lf 217471) (lf 51718789) (lf 51718789)) (node (lf 6588484109) (lf 52486216) (lf 6588484109) (lf 6588484109)) (node (lf 22827234530372) (lf 8174887770284044) (lf 22827234530372) (lf 22827234530372)) (lf 64874163)) (node (node (lf 27560059533) (lf 11839088900112) (lf 27560059533) (lf 27560059533)) (node (lf 7933291059) (lf 17620543275022) (lf 7933291059) (lf 7933291059)) (node (lf 36375) (lf 6274247689784356) (lf 36375) (lf 36375)) (lf 67500765)) (node (node (lf 24333593221) (lf 12805997094940) (lf 24333593221) (lf 24333593221)) (node (lf 93849) (lf 14526162438192) (lf 93849) (lf 93849)) (node (lf 33880910028) (lf 9023576803957798) (lf 33880910028) (lf 33880910028)) (lf 200993)) (node (node (lf 18979) (lf 66649128) (lf 18979) (lf 18979)) (node (lf 17480431529118) (lf 8174062599686152) (lf 17480431529118) (lf 17480431529118)) (lf 15194180137) (lf 211277))) (node (node (node (lf 6977933276680327) (lf 83484) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46488205) (lf 66123888) (lf 46488205) (lf 46488205)) (node (lf 14918915599) (lf 5851894829828110) (lf 14918915599) (lf 14918915599)) (lf 64342709)) (node (node (lf 27821153927) (lf 26881331216) (lf 27821153927) (lf 27821153927)) (node (lf 8201201173) (lf 15347303339044) (lf 8201201173) (lf 8201201173)) (node (lf 8670640303869078) (lf 8597103459721252) (lf 8670640303869078) (lf 8670640303869078)) (lf 34560925375)) (node (node (lf 41758355) (lf 66123804) (lf 41758355) (lf 41758355)) (node (lf 33738290867) (lf 16383602121778) (lf 33738290867) (lf 33738290867)) (node (lf 118501) (lf 9020691122784298) (lf 118501) (lf 118501)) (lf 197931)) (node (node (lf 12392634598532) (lf 45137964) (lf 12392634598532) (lf 12392634598532)) (node (lf 28641168005) (lf 9018899852973064) (lf 28641168005) (lf 28641168005)) (lf 120523) (lf 210263)))) (node (node (node (node (lf 99973) (lf 207209) (lf 99973) (lf 99973)) (node (lf 14103628297) (lf 27427641396) (lf 14103628297) (lf 14103628297)) (node (lf 11547632701049864) (lf 9023160460562440) (lf 11547632701049864) (lf 11547632701049864)) (lf 17075330663)) (node (node (lf 71179) (lf 51210292) (lf 71179) (lf 71179)) (node (lf 14910510607) (lf 17622152314888) (lf 14910510607) (lf 14910510607)) (node (lf 27702431888) (lf 6274108103346196) (lf 27702431888) (lf 27702431888)) (lf 125657)) (node (node (lf 38084237) (lf 28494047256) (lf 38084237) (lf 38084237)) (node (lf 49638037) (lf 14523743888422) (lf 49638037) (lf 49638037)) (node (lf 6237280849675981850) (lf 6204154091426854) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 220075)) (node (node (lf 49100435) (lf 24469072926) (lf 49100435) (lf 49100435)) (node (lf 16793233949) (lf 16798746208360) (lf 16793233949) (lf 16793233949)) (node (lf 30722597) (lf 9023578146135088) (lf 30722597) (lf 30722597)) (lf 207155))) (node (node (node (lf 18094597) (lf 199555) (lf 18094597) (lf 18094597)) (node (lf 16105367230114) (lf 34139077686) (lf 16105367230114) (lf 16105367230114)) (node (lf 8177644761352328) (lf 6626088192068620) (lf 8177644761352328) (lf 8177644761352328)) (lf 17343766065)) (node (node (lf 6047408653) (lf 83568) (lf 6047408653) (lf 6047408653)) (node (lf 15179471377) (lf 16795909023756) (lf 15179471377) (lf 15179471377)) (node (lf 32939281045) (lf 9019451219403796) (lf 32939281045) (lf 32939281045)) (lf 65922747)) (node (node (lf 7400970914441363) (lf 25186332) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50163379) (lf 14525355555882) (lf 50163379) (lf 50163379)) (node (lf 25475661) (lf 9019453635322918) (lf 25475661) (lf 25475661)) (lf 211225)) (node (node (lf 15281266961550) (lf 47212584) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062196783) (lf 5850382196022280) (lf 17062196783) (lf 17062196783)) (node (lf 62771943) (lf 8600954971672636) (lf 62771943) (lf 62771943)) (lf 209815))) (node (node (node (lf 3936775) (lf 21915252752) (lf 3936775) (lf 3936775)) (node (lf 10559441249519628) (lf 34144844876) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 22827234527244) (lf 6697968765270028) (lf 22827234527244) (lf 22827234527244)) (lf 16807945813)) (node (node (lf 14041896524426) (lf 37763088) (lf 14041896524426) (lf 14041896524426)) (node (lf 5516420955041973266) (lf 14523470733332) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 114393) (lf 8596416264948772) (lf 114393) (lf 114393)) (lf 66448061)) (node (node (lf 12389946041476) (lf 47737884) (lf 12389946041476) (lf 12389946041476)) (node (lf 8471737907) (lf 16383601597488) (lf 8471737907) (lf 8471737907)) (node (lf 48671) (lf 6908254392180778) (lf 48671) (lf 48671)) (lf 204069)) (node (node (lf 84643) (lf 27678252072) (lf 84643) (lf 84643)) (node (lf 35395) (lf 5992768952880136) (lf 35395) (lf 35395)) (lf 6489131342348980264) (lf 210255))) (node (node (node (lf 4757210232804084740) (lf 28505319452) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6626779844921484) (lf 14518904167432) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 11759152057322510) (lf 8174063404992526) (lf 11759152057322510) (lf 11759152057322510)) (lf 8883330578753716)) (node (node (lf 10877042234502) (lf 37797904) (lf 10877042234502) (lf 10877042234502)) (node (lf 15717393941) (lf 15348377084964) (lf 15717393941) (lf 15717393941)) (node (lf 23374361) (lf 8597240898675748) (lf 23374361) (lf 23374361)) (lf 9024756340341950)) (node (node (lf 78361) (lf 14596199980060) (lf 78361) (lf 78361)) (node (lf 33738815147) (lf 17622163324978) (lf 33738815147) (lf 33738815147)) (node (lf 117411) (lf 6626917657633840) (lf 117411) (lf 117411)) (lf 207147)) (node (node (lf 8034429470852228) (lf 47212590) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8036082504795268) (lf 8174887233413128) (lf 8036082504795268) (lf 8036082504795268)) (lf 62772907) (lf 212315)))) (node (node (node (node (lf 99975) (lf 211313) (lf 99975) (lf 99975)) (node (lf 10421727417093128) (lf 47243316) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 61182663) (lf 8172551308057612) (lf 61182663) (lf 61182663)) (lf 17074789935)) (node (node (lf 11279883) (lf 51213370) (lf 11279883) (lf 11279883)) (node (lf 14914706959) (lf 14522126453772) (lf 14914706959) (lf 14914706959)) (node (lf 43603) (lf 9018489146722324) (lf 43603) (lf 43603)) (lf 17625267687640)) (node (node (lf 23794621065) (lf 34131213336) (lf 23794621065) (lf 23794621065)) (node (lf 64318101) (lf 14526159816742) (lf 64318101) (lf 64318101)) (node (lf 128733) (lf 9018903879504934) (lf 128733) (lf 128733)) (lf 206089)) (node (node (lf 16005653) (lf 27690310686) (lf 16005653) (lf 16005653)) (node (lf 34006726325) (lf 17624185241710) (lf 34006726325) (lf 34006726325)) (node (lf 61196997) (lf 8386823738390578) (lf 61196997) (lf 61196997)) (lf 213303))) (node (node (node (lf 37032581) (lf 213919) (lf 37032581) (lf 37032581)) (node (lf 88621) (lf 28502960186) (lf 88621) (lf 88621)) (node (lf 5948486421909898250) (lf 6626363069977612) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 25303962931248)) (node (node (lf 4830534739116168196) (lf 66668158) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 5480321169996402704) (lf 14522126978062) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 8599858840176788) (lf 9020138414176276) (lf 8599858840176788) (lf 8599858840176788)) (lf 16807934525)) (node (node (lf 11416121877) (lf 23097530396) (lf 11416121877) (lf 11416121877)) (node (lf 50163351) (lf 16795916888106) (lf 50163351) (lf 50163351)) (node (lf 32815701) (lf 8386822127777830) (lf 32815701) (lf 32815701)) (lf 211229)) (node (node (lf 25443869) (lf 48788520) (lf 25443869) (lf 25443869)) (node (lf 17062194719) (lf 9016975707610120) (lf 17062194719) (lf 17062194719)) (node (lf 64872167) (lf 9023580025183294) (lf 64872167) (lf 64872167)) (lf 202053))) (node (node (node (lf 39654023) (lf 42803216) (lf 39654023) (lf 39654023)) (node (lf 25412589221) (lf 34145369166) (lf 25412589221) (lf 25412589221)) (node (lf 105157) (lf 8597924872222732) (lf 105157) (lf 105157)) (lf 6705727163172169780)) (node (node (lf 10615529999) (lf 21244165136) (lf 10615529999) (lf 10615529999)) (node (lf 32664022707) (lf 15971277393940) (lf 32664022707) (lf 32664022707)) (node (lf 108231) (lf 6696735035905060) (lf 108231) (lf 108231)) (lf 17347436095)) (node (node (lf 14592727393412) (lf 14593515615260) (lf 14592727393412) (lf 14592727393412)) (node (lf 16524273195) (lf 17622162800688) (lf 16524273195) (lf 16524273195)) (node (lf 12393708112099416) (lf 9019454172193834) (lf 12393708112099416) (lf 12393708112099416)) (lf 200999)) (node (node (lf 84517) (lf 45112364) (lf 84517) (lf 84517)) (node (lf 104131) (lf 8174200038640648) (lf 104131) (lf 104131)) (lf 61198025) (lf 218447))) (node (node (node (lf 4758337233298133508) (lf 51199006) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14911036971) (lf 14522125405192) (lf 14911036971) (lf 14911036971)) (node (lf 62758599) (lf 6626363338413070) (lf 62758599) (lf 62758599)) (lf 126695)) (node (node (lf 74257) (lf 39860248) (lf 74257) (lf 74257)) (node (lf 15717386773) (lf 14526159292452) (lf 15717386773) (lf 15717386773)) (node (lf 56994505) (lf 8175715625236516) (lf 56994505) (lf 56994505)) (lf 131713)) (node (node (lf 40185481) (lf 17483234322460) (lf 40185481) (lf 40185481)) (node (lf 8809175004828826) (lf 16383604743228) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 118435) (lf 6697973597108272) (lf 118435) (lf 118435)) (lf 219437)) (node (node (lf 30917873314) (lf 53516334) (lf 30917873314) (lf 30917873314)) (node (lf 20746823) (lf 6626912288924680) (lf 20746823) (lf 20746823)) (lf 66442925) (lf 211297))))) (node (node (node (node (node (lf 5639) (lf 220075) (lf 5639) (lf 5639)) (node (lf 5513169417) (lf 66123822) (lf 5513169417) (lf 5513169417)) (node (lf 60661447) (lf 8386818101245960) (lf 60661447) (lf 60661447)) (lf 66427565)) (node (node (lf 27017941637) (lf 45172268) (lf 27017941637) (lf 27017941637)) (node (lf 14914708015) (lf 14523736024072) (lf 14914708015) (lf 14914708015)) (node (lf 32132402831) (lf 6626913094231054) (lf 32132402831) (lf 32132402831)) (lf 66973367)) (node (node (lf 6581132809) (lf 39869464) (lf 6581132809) (lf 6581132809)) (node (lf 47539877) (lf 16797525927972) (lf 47539877) (lf 47539877)) (node (lf 111257) (lf 8176265381054500) (lf 111257) (lf 111257)) (lf 67501821)) (node (node (lf 79387) (lf 34124390428) (lf 79387) (lf 79387)) (node (lf 8202775069) (lf 15971288404030) (lf 8202775069) (lf 8202775069)) (node (lf 100003) (lf 9020142172272688) (lf 100003) (lf 100003)) (lf 220463))) (node (node (node (lf 99987) (lf 219505) (lf 99987) (lf 99987)) (node (lf 5372024291182269986) (lf 26891292726) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 52791945) (lf 5851894561392652) (lf 52791945) (lf 52791945)) (lf 17486886587598)) (node (node (lf 53287563) (lf 54085198) (lf 53287563) (lf 53287563)) (node (lf 6589012521) (lf 14523737072652) (lf 6589012521) (lf 6589012521)) (node (lf 109141) (lf 6204151675507732) (lf 109141) (lf 109141)) (lf 66976507)) (node (node (lf 75283) (lf 14589757504540) (lf 75283) (lf 75283)) (node (lf 8470160935) (lf 17620549566502) (lf 8470160935) (lf 8470160935)) (node (lf 108187) (lf 8174891259944998) (lf 108187) (lf 108187)) (lf 204045)) (node (node (lf 16530959) (lf 34132786206) (lf 16530959) (lf 16530959)) (node (lf 33872508076) (lf 5850244757067784) (lf 33872508076) (lf 33872508076)) (node (lf 64342725) (lf 9023578414570546) (lf 64342725) (lf 64342725)) (lf 210235))) (node (node (node (lf 43326085) (lf 211867) (lf 43326085) (lf 43326085)) (node (lf 6051088909) (lf 17342305189946) (lf 6051088909) (lf 6051088909)) (node (lf 8247326714725514) (lf 6626775386841100) (lf 8247326714725514) (lf 8247326714725514)) (lf 30729779)) (node (node (lf 27552717451) (lf 33874049120) (lf 27552717451) (lf 27552717451)) (node (lf 90768) (lf 14526153525262) (lf 90768) (lf 90768)) (node (lf 45591) (lf 9023986704902164) (lf 45591) (lf 45591)) (lf 66451189)) (node (node (lf 4974933053049678340) (lf 25189404) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8668436843023510) (lf 15349722413104) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 58043085) (lf 8600952018882598) (lf 58043085) (lf 58043085)) (lf 220445)) (node (node (lf 25442833) (lf 49192) (lf 25442833) (lf 25442833)) (node (lf 34275683999) (lf 6203737748031496) (lf 34275683999) (lf 34275683999)) (lf 8671741968485542) (lf 214345))) (node (node (node (lf 52240007) (lf 51195928) (lf 52240007) (lf 52240007)) (node (lf 25413638821) (lf 57440) (lf 25413638821) (lf 25413638821)) (node (lf 53840525) (lf 9023573314296844) (lf 53840525) (lf 53840525)) (lf 66448085)) (node (node (lf 21378702987) (lf 24196966416) (lf 21378702987) (lf 21378702987)) (node (lf 8527424342803602) (lf 14522132745252) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126663) (lf 6908253586874404) (lf 126663) (lf 126663)) (lf 6885977045520137278)) (node (node (lf 41759383) (lf 55617564) (lf 41759383) (lf 41759383)) (node (lf 25685227163) (lf 14525357653042) (lf 25685227163) (lf 25685227163)) (node (lf 54887) (lf 9020141366966314) (lf 54887) (lf 54887)) (lf 216361)) (node (node (lf 5263726381305709572) (lf 26888671276) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5840189336935760900) (lf 6696731277808648) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 28087851) (lf 217429)))) (node (node (node (node (lf 71301) (lf 204131) (lf 71301) (lf 71301)) (node (lf 14103629321) (lf 25011713076) (lf 14103629321) (lf 14103629321)) (node (lf 14112033289) (lf 9020274242518024) (lf 14112033289) (lf 14112033289)) (lf 33884313772)) (node (node (lf 13764332424324) (lf 99886) (lf 13764332424324) (lf 13764332424324)) (node (lf 14910510631) (lf 15972884860936) (lf 14910510631) (lf 14910510631)) (node (lf 54366865) (lf 9020137608869902) (lf 54366865) (lf 54366865)) (lf 126697)) (node (node (lf 12853773) (lf 26883428376) (lf 12853773) (lf 12853773)) (node (lf 32930883237) (lf 17622159654948) (lf 32930883237) (lf 32930883237)) (node (lf 63051) (lf 9023164218658852) (lf 63051) (lf 63051)) (lf 203659)) (node (node (lf 41760403) (lf 23126890526) (lf 41760403) (lf 41760403)) (node (lf 16793237021) (lf 15971289976900) (lf 16793237021) (lf 16793237021)) (node (lf 27576901) (lf 9020691928090672) (lf 27576901) (lf 27576901)) (lf 197939))) (node (node (node (lf 18092549) (lf 207221) (lf 18092549) (lf 18092549)) (node (lf 25144153739) (lf 47759414) (lf 25144153739) (lf 25144153739)) (node (lf 56988297) (lf 8174063136557068) (lf 56988297) (lf 56988297)) (lf 34154073294)) (node (node (lf 53302923) (lf 49187) (lf 53302923) (lf 53302923)) (node (lf 15179472425) (lf 15349981412364) (lf 15179472425) (lf 15179472425)) (node (lf 6128983214411523092) (lf 9019313780449300) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66975475)) (node (node (lf 47000211) (lf 24979722268) (lf 47000211) (lf 47000211)) (node (lf 10915272581735446) (lf 14523744937002) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8811378329097370) (lf 6626916315456550) (lf 8811378329097370) (lf 8811378329097370)) (lf 202005)) (node (node (lf 15277104901262) (lf 27669322792) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471211551) (lf 8172413332232200) (lf 8471211551) (lf 8471211551)) (node (lf 29151847) (lf 8176268602279996) (lf 29151847) (lf 29151847)) (lf 198973))) (node (node (node (lf 51726981) (lf 219519) (lf 51726981) (lf 51726981)) (node (lf 8200149517) (lf 28507678796) (lf 8200149517) (lf 8200149517)) (node (lf 22825220474892) (lf 8385994004389900) (lf 22825220474892) (lf 22825220474892)) (lf 65922739)) (node (node (lf 11839114384516) (lf 19339425808) (lf 11839114384516) (lf 11839114384516)) (node (lf 15450533427) (lf 14521860114452) (lf 15450533427) (lf 15450533427)) (node (lf 60951) (lf 6626091413294116) (lf 60951) (lf 60951)) (lf 67500733)) (node (node (lf 28628560517) (lf 47212572) (lf 28628560517) (lf 28628560517)) (node (lf 92825) (lf 15966568228400) (lf 92825) (lf 92825)) (node (lf 49759) (lf 9023989120821286) (lf 49759) (lf 49759)) (lf 198949)) (node (node (lf 20003) (lf 14595394670632) (lf 20003) (lf 20003)) (node (lf 34141467806) (lf 8385168833792008) (lf 34141467806) (lf 34141467806)) (lf 15194165801) (lf 212301))) (node (node (node (lf 70153) (lf 34332) (lf 70153) (lf 70153)) (node (lf 49633957) (lf 66649200) (lf 49633957) (lf 49633957)) (node (lf 11759152057324614) (lf 5992632319232014) (lf 11759152057324614) (lf 11759152057324614)) (lf 64334517)) (node (node (lf 27824824975) (lf 27418204176) (lf 27824824975) (lf 27824824975)) (node (lf 15719492147) (lf 14523474927652) (lf 15719492147) (lf 15719492147)) (node (lf 111193) (lf 9019315927932964) (lf 111193) (lf 111193)) (lf 34291441343)) (node (node (lf 41758343) (lf 66649116) (lf 41758343) (lf 41758343)) (node (lf 25416259227) (lf 16795918985266) (lf 25416259227) (lf 25416259227)) (node (lf 120549) (lf 9023165023965226) (lf 120549) (lf 120549)) (lf 199979)) (node (node (lf 15692245060258) (lf 45146156) (lf 15692245060258) (lf 15692245060258)) (node (lf 30791801541) (lf 6274931126460424) (lf 30791801541) (lf 30791801541)) (lf 120491) (lf 214359)))) (node (node (node (node (lf 71303) (lf 209257) (lf 71303) (lf 71303)) (node (lf 14105727497) (lf 27696077876) (lf 14105727497) (lf 14105727497)) (node (lf 11547632701048840) (lf 9023985094289416) (lf 11547632701048840) (lf 11547632701048840)) (lf 17075330639)) (node (node (lf 3938827) (lf 47793718) (lf 3938827) (lf 3938827)) (node (lf 8468057615) (lf 14519710525452) (lf 8468057615) (lf 8468057615)) (node (lf 54106256) (lf 6625951826855956) (lf 54106256) (lf 54106256)) (lf 131817)) (node (node (lf 23794622089) (lf 39895064) (lf 23794622089) (lf 23794622089)) (node (lf 64322229) (lf 14525086070822) (lf 64322229) (lf 64322229)) (node (lf 114397) (lf 6626366559638566) (lf 114397) (lf 114397)) (lf 198921)) (node (node (lf 49100427) (lf 25005945886) (lf 49100427) (lf 49100427)) (node (lf 16793229853) (lf 17623379935336) (lf 16793229853) (lf 16793229853)) (node (lf 26511909) (lf 9023990462998576) (lf 26511909) (lf 26511909)) (lf 211253))) (node (node (node (lf 9710085) (lf 201607) (lf 9710085) (lf 9710085)) (node (lf 16103487915146) (lf 26892341306) (lf 16103487915146) (lf 16103487915146)) (node (lf 104011) (lf 8174200575511564) (lf 104011) (lf 104011)) (lf 17343762993)) (node (node (lf 10342375949) (lf 99952) (lf 10342375949) (lf 10342375949)) (node (lf 15179469329) (lf 17620542750732) (lf 15179469329) (lf 15179469329)) (node (lf 8600134121530564) (lf 6697969839011860) (lf 8600134121530564) (lf 8600134121530564)) (lf 65918651)) (node (node (lf 76309) (lf 29380636) (lf 76309) (lf 76309)) (node (lf 48064167) (lf 14526160865322) (lf 48064167) (lf 48064167)) (node (lf 32817757) (lf 6697972254930982) (lf 32817757) (lf 32817757)) (lf 213273)) (node (node (lf 7824008685366414) (lf 13768073439272) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062196767) (lf 6202225919532040) (lf 17062196767) (lf 17062196767)) (node (lf 64869095) (lf 9023167439884348) (lf 64869095) (lf 64869095)) (lf 222127))) (node (node (node (lf 10228231) (lf 26210220048) (lf 10228231) (lf 10228231)) (node (lf 23801976485) (lf 28508203086) (lf 23801976485) (lf 23801976485)) (node (lf 105163) (lf 6909074999375884) (lf 105163) (lf 105163)) (lf 16807938645)) (node (node (lf 14041895736452) (lf 19356727312) (lf 14041895736452) (lf 14041895736452)) (node (lf 25146780339) (lf 14523739169812) (lf 25146780339) (lf 25146780339)) (node (lf 111303) (lf 9018628733160484) (lf 111303) (lf 111303)) (lf 66435773)) (node (node (lf 14588969297028) (lf 24452819996) (lf 14588969297028) (lf 14588969297028)) (node (lf 8471737899) (lf 16795918460976) (lf 8471737899) (lf 8471737899)) (node (lf 114383) (lf 8174891796815914) (lf 114383) (lf 114383)) (lf 207141)) (node (node (lf 85667) (lf 17482429013032) (lf 85667) (lf 85667)) (node (lf 38467) (lf 6203875186985992) (lf 38467) (lf 38467)) (lf 12673603213496360) (lf 213327))) (node (node (node (lf 4758336132710927364) (lf 51167260) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 6589011495) (lf 14519709476872) (lf 6589011495) (lf 6589011495)) (node (lf 6020685853350202382) (lf 6626088460504078) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33353271)) (node (node (lf 7258857692533894) (lf 37806096) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8201194005) (lf 14525085546532) (lf 8201194005) (lf 8201194005)) (node (lf 25473609) (lf 9019453366887460) (lf 25473609) (lf 25473609)) (lf 9024756338244798)) (node (node (lf 6564361) (lf 27674057756) (lf 6564361) (lf 6564361)) (node (lf 6697975103968410) (lf 14525360274492) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 120551) (lf 8175030041076784) (lf 120551) (lf 120551)) (lf 208171)) (node (node (lf 7394316839) (lf 47737902) (lf 7394316839) (lf 7394316839)) (node (lf 8036632260609156) (lf 8385993467518984) (lf 8036632260609156) (lf 8036632260609156)) (lf 65918635) (lf 217435)))) (node (node (node (node (lf 75403) (lf 213361) (lf 75403) (lf 75403)) (node (lf 10421727417092104) (lf 33870116916) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 52792969) (lf 9016976244481036) (lf 52792969) (lf 52792969)) (lf 6597710796861000750)) (node (node (lf 19682827) (lf 52512328) (lf 19682827) (lf 19682827)) (node (lf 5444222897855681574) (lf 14522663326732) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 109267) (lf 6203876797598740) (lf 109267) (lf 109267)) (lf 128635)) (node (node (lf 38083209) (lf 7472851201331224) (lf 38083209) (lf 38083209)) (node (lf 32932981397) (lf 15971282112550) (lf 32932981397) (lf 32932981397)) (node (lf 113307) (lf 6274935152992294) (lf 113307) (lf 113307)) (lf 208137)) (node (node (lf 16005645) (lf 28495620126) (lf 16005645) (lf 16005645)) (node (lf 34006726317) (lf 17624188387438) (lf 34006726317) (lf 34006726317)) (node (lf 61196965) (lf 8597929972496434) (lf 61196965) (lf 61196965)) (lf 214327))) (node (node (node (lf 39129733) (lf 215421) (lf 39129733) (lf 39129733)) (node (lf 6588487205) (lf 48807994) (lf 6588487205) (lf 6588487205)) (node (lf 54368971) (lf 6696731814679564) (lf 54368971) (lf 54368971)) (lf 25305976986672)) (node (node (lf 4830535838627795972) (lf 66684542) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 10703752284622864) (lf 14522663851022) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 8600133718083732) (lf 9020275853130772) (lf 8600133718083732) (lf 8600133718083732)) (lf 13378874296035420)) (node (node (lf 11422413333) (lf 12392604915740) (lf 11422413333) (lf 11422413333)) (node (lf 48058007) (lf 17620550615082) (lf 48058007) (lf 48058007)) (node (lf 24422941) (lf 8597928361883686) (lf 24422941) (lf 24422941)) (lf 212253)) (node (node (lf 25443865) (lf 52465704) (lf 25443865) (lf 25443865)) (node (lf 17062190623) (lf 6202638236395528) (lf 17062190623) (lf 17062190623)) (node (lf 62770887) (lf 9023992342046782) (lf 62770887) (lf 62770887)) (lf 204101))) (node (node (node (lf 43848327) (lf 51191824) (lf 43848327) (lf 43848327)) (node (lf 23264578189) (lf 55623764) (lf 23264578189) (lf 23264578189)) (node (lf 53840525) (lf 9020137340434444) (lf 53840525) (lf 53840525)) (lf 13097123361892404)) (node (node (lf 10615537167) (lf 37769232) (lf 10615537167) (lf 10615537167)) (node (lf 6556824359486610) (lf 16383594257428) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 126675) (lf 8174478674646052) (lf 126675) (lf 126675)) (lf 6886012574028586078)) (node (node (lf 14592728181380) (lf 24989692956) (lf 14592728181380) (lf 14592728181380)) (node (lf 5660817894048293914) (lf 12943174170674) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 52837) (lf 6697972791801898) (lf 52837) (lf 52837)) (lf 202023)) (node (node (lf 7125357093) (lf 24204306476) (lf 7125357093) (lf 7125357093)) (node (lf 100933) (lf 8385306272746504) (lf 100933) (lf 100933)) (lf 61197001) (lf 221519))) (node (node (node (lf 20573393543) (lf 17587240) (lf 20573393543) (lf 20573393543)) (node (lf 8468586023) (lf 15346759126024) (lf 8468586023) (lf 8468586023)) (node (lf 54365839) (lf 8174475721856014) (lf 54365839) (lf 54365839)) (lf 126647)) (node (node (lf 2285640201) (lf 14588952197144) (lf 2285640201) (lf 2285640201)) (node (lf 10840916898629652) (lf 15971281588260) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 111317) (lf 8386821859342372) (lf 111317) (lf 111317)) (lf 17347443313)) (node (node (lf 40184457) (lf 29409308) (lf 40184457) (lf 40184457)) (node (lf 8809037429298330) (lf 16795921606716) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 124651) (lf 6909079831214128) (lf 124651) (lf 124651)) (lf 210223)) (node (node (lf 30913938566) (lf 54041646) (lf 30913938566) (lf 30913938566)) (node (lf 27038279) (lf 8175024672367624) (lf 27038279) (lf 27038279)) (lf 61708973) (lf 213345))))) (node (node (node (node (node (lf 9735) (lf 221537) (lf 9735) (lf 9735)) (node (lf 14103629349) (lf 66649134) (lf 14103629349) (lf 14103629349)) (node (lf 54365831) (lf 8597924335351816) (lf 54365831) (lf 54365831)) (lf 33884326092)) (node (node (lf 27017945737) (lf 51206188) (lf 27017945737) (lf 27017945737)) (node (lf 14911036943) (lf 14525078206472) (lf 14911036943) (lf 14911036943)) (node (lf 8389164117101710) (lf 6697969033705486) (lf 8389164117101710) (lf 8389164117101710)) (lf 64868023)) (node (node (lf 12853775) (lf 24199063576) (lf 12853775) (lf 12853775)) (node (lf 47539861) (lf 17614231348772) (lf 47539861) (lf 47539861)) (node (lf 47691) (lf 9020690317477924) (lf 47691) (lf 47691)) (lf 67501308)) (node (node (lf 8141339) (lf 17488603052060) (lf 8141339) (lf 8141339)) (node (lf 16793237045) (lf 16383605267518) (lf 16793237045) (lf 16793237045)) (node (lf 8530729332999330) (lf 8386960908909616) (lf 8530729332999330) (lf 8530729332999330)) (lf 198961))) (node (node (node (lf 6836920372497540) (lf 221553) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5372023466279846922) (lf 27428165686) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31329718981) (lf 5992632050796556) (lf 31329718981) (lf 31329718981)) (lf 34154075366)) (node (node (lf 44899979) (lf 54101582) (lf 44899979) (lf 44899979)) (node (lf 6589012497) (lf 14525079255052) (lf 6589012497) (lf 6589012497)) (node (lf 15725791765) (lf 9018901463585812) (lf 15725791765) (lf 15725791765)) (lf 66451187)) (node (node (lf 13380115) (lf 12079132) (lf 13380115) (lf 13380115)) (node (lf 8470154775) (lf 17622160179238) (lf 8470154775) (lf 8470154775)) (node (lf 128715) (lf 8385997494050854) (lf 128715) (lf 128715)) (lf 206093)) (node (node (lf 5155429569463331854) (lf 45111336) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33872505004) (lf 5990982246471688) (lf 33872505004) (lf 33872505004)) (node (lf 64342693) (lf 9023990731434034) (lf 64342693) (lf 64342693)) (lf 212283))) (node (node (node (lf 51714693) (lf 213375) (lf 51714693) (lf 51714693)) (node (lf 8199099917) (lf 28506630216) (lf 8199099917) (lf 8199099917)) (node (lf 105037) (lf 6697144131543052) (lf 105037) (lf 105037)) (lf 64875251)) (node (node (lf 23257750149) (lf 20438855696) (lf 23257750149) (lf 23257750149)) (node (lf 46487696) (lf 16383592684558) (lf 46487696) (lf 46487696)) (node (lf 42567) (lf 5992772710976548) (lf 42567) (lf 42567)) (lf 66451133)) (node (node (lf 28628560531) (lf 33855396892) (lf 28628560531) (lf 28628560531)) (node (lf 48065177) (lf 14525357128752) (lf 48065177) (lf 48065177)) (node (lf 66435797) (lf 9023164487094310) (lf 66435797) (lf 66435797)) (lf 217375)) (node (node (lf 25440785) (lf 57384) (lf 25440785) (lf 25440785)) (node (lf 25684438174) (lf 6274106492733448) (lf 25684438174) (lf 25684438174)) (lf 119401) (lf 218441))) (node (node (node (lf 43855495) (lf 26221245468) (lf 43855495) (lf 43855495)) (node (lf 46488229) (lf 66123872) (lf 46488229) (lf 46488229)) (node (lf 58038925) (lf 9023985631160332) (lf 58038925) (lf 58038925)) (lf 66448053)) (node (node (lf 27821153931) (lf 24465402896) (lf 27821153931) (lf 27821153931)) (node (lf 92725) (lf 15346766466084) (lf 92725) (lf 92725)) (node (lf 102039) (lf 8174890991509540) (lf 102039) (lf 102039)) (lf 34560931567)) (node (node (lf 40185479) (lf 49180) (lf 40185479) (lf 40185479)) (node (lf 33738816187) (lf 14526162962482) (lf 33738816187) (lf 33738816187)) (node (lf 58987) (lf 9020278805920810) (lf 58987) (lf 58987)) (lf 219433)) (node (node (lf 24338844293) (lf 27693980716) (lf 24338844293) (lf 24338844293)) (node (lf 28642218693) (lf 8174474916549640) (lf 28642218693) (lf 28642218693)) (lf 122603) (lf 218453)))) (node (node (node (node (lf 75397) (lf 201065) (lf 75397) (lf 75397)) (node (lf 6587435529) (lf 12806007059508) (lf 6587435529) (lf 6587435529)) (node (lf 11547632701049924) (lf 8389841758244872) (lf 11547632701049924) (lf 11547632701049924)) (lf 33882740908)) (node (node (lf 13764334260870) (lf 51175470) (lf 13764334260870) (lf 13764334260870)) (node (lf 8468059663) (lf 16795907975176) (lf 8468059663) (lf 8468059663)) (node (lf 53842577) (lf 5851895635134484) (lf 53842577) (lf 53842577)) (lf 131829)) (node (node (lf 12853769) (lf 27420301336) (lf 12853769) (lf 12853769)) (node (lf 32930883221) (lf 14522670142502) (lf 32930883221) (lf 32930883221)) (node (lf 38427) (lf 9023576535522340) (lf 38427) (lf 38427)) (lf 206083)) (node (node (lf 41760395) (lf 41442334) (lf 41760395) (lf 41760395)) (node (lf 8201198109) (lf 17620557430852) (lf 8201198109) (lf 8201198109)) (node (lf 27576869) (lf 8600953361059888) (lf 27576869) (lf 27576869)) (lf 199987))) (node (node (node (lf 5511685) (lf 203659) (lf 5511685) (lf 5511685)) (node (lf 31590275755) (lf 47767606) (lf 31590275755) (lf 31590275755)) (node (lf 61182601) (lf 9018488072980492) (lf 61182601) (lf 61182601)) (lf 17343766121)) (node (node (lf 7118946179815563) (lf 83552) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 15179472401) (lf 14526153000972) (lf 15179472401) (lf 15179472401)) (node (lf 6128983214008076308) (lf 6626913899537428) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 66975467)) (node (node (lf 47001235) (lf 20508) (lf 47001235) (lf 47001235)) (node (lf 10915271640894486) (lf 14525087119402) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 113245) (lf 6697285060158502) (lf 113245) (lf 113245)) (lf 205077)) (node (node (lf 15281266963606) (lf 29383720) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062196791) (lf 9016838268655624) (lf 17062196791) (lf 17062196791)) (node (lf 27577895) (lf 9020693538703420) (lf 27577895) (lf 27577895)) (lf 205117))) (node (node (node (lf 6907426824589445) (lf 221567) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8199096845) (lf 53526604) (lf 8199096845) (lf 8199096845)) (node (lf 22827234530316) (lf 9019312706707468) (lf 22827234530316) (lf 22827234530316)) (lf 8813030826419378)) (node (node (lf 14038137640068) (lf 12526286288912) (lf 14038137640068) (lf 14038137640068)) (node (lf 5516420955310679586) (lf 14522128550932) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6165082517612825622) (lf 8174203796737060) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34560391869)) (node (node (lf 28635902613) (lf 24184383516) (lf 28635902613) (lf 28635902613)) (node (lf 47802520) (lf 15971284734000) (lf 47802520) (lf 47802520)) (node (lf 48719) (lf 6626779413372970) (lf 48719) (lf 48719)) (lf 199973)) (node (node (lf 22051) (lf 26872942632) (lf 22051) (lf 22051)) (node (lf 34141465758) (lf 8596275067897864) (lf 34141465758) (lf 34141465758)) (lf 12674084653025352) (lf 216397))) (node (node (node (lf 9808650761) (lf 99868) (lf 9808650761) (lf 9808650761)) (node (lf 45435533) (lf 34157427836) (lf 45435533) (lf 45435533)) (node (lf 11758050531118094) (lf 6203738553337870) (lf 11758050531118094) (lf 11758050531118094)) (lf 34021427925)) (node (node (lf 27824823947) (lf 27686640656) (lf 27824823947) (lf 27824823947)) (node (lf 7126927893) (lf 15348108648484) (lf 7126927893) (lf 7126927893)) (node (lf 25473621) (lf 6626916047021092) (lf 25473621) (lf 25473621)) (lf 34290392767)) (node (node (lf 48053911) (lf 14595394670620) (lf 48053911) (lf 48053911)) (node (lf 25684698795) (lf 16797529598002) (lf 25684698795) (lf 25684698795)) (node (lf 124645) (lf 9023577340828714) (lf 124645) (lf 124645)) (lf 203051)) (node (node (lf 15691169481860) (lf 33868019756) (lf 15691169481860) (lf 15691169481860)) (node (lf 28642216581) (lf 6626774849970184) (lf 28642216581) (lf 28642216581)) (lf 65920747) (lf 218455)))) (node (node (node (node (lf 75399) (lf 205711) (lf 75399) (lf 75399)) (node (lf 10421727417093156) (lf 28501387316) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 52793029) (lf 6202226456402956) (lf 52793029) (lf 52793029)) (lf 17075330607)) (node (node (lf 7084555) (lf 51211318) (lf 7084555) (lf 7084555)) (node (lf 14914706983) (lf 14521858017292) (lf 14914706983) (lf 14914706983)) (node (lf 54104208) (lf 8174064210298900) (lf 54104208) (lf 54104208)) (lf 131801)) (node (node (lf 38084233) (lf 39903256) (lf 38084233) (lf 38084233)) (node (lf 47532693) (lf 15349719791654) (lf 47532693) (lf 47532693)) (node (lf 113363) (lf 6696735304340518) (lf 113363) (lf 113363)) (lf 200969)) (node (node (lf 16005659) (lf 26885001246) (lf 16005659) (lf 16005659)) (node (lf 11122461266434076) (lf 17623383081064) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 119525) (lf 6697973865543730) (lf 119525) (lf 119525)) (lf 219445))) (node (node (node (lf 18098693) (lf 211325) (lf 18098693) (lf 18098693)) (node (lf 8245948021818506) (lf 27429214266) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20748875) (lf 9018625511934988) (lf 20748875) (lf 20748875)) (lf 25305976986728)) (node (node (lf 10346576397) (lf 66143868) (lf 10346576397) (lf 10346576397)) (node (lf 10699422554935312) (lf 14519711049742) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 7755433910044820) (lf 8175713477752852) (lf 7755433910044820) (lf 7755433910044820)) (lf 129661)) (node (node (lf 11422411283) (lf 33855393820) (lf 11422411283) (lf 11422411283)) (node (lf 48064151) (lf 15971283161130) (lf 48064151) (lf 48064151)) (node (lf 25475613) (lf 6909078489036838) (lf 25475613) (lf 25475613)) (lf 217369)) (node (node (lf 8141337) (lf 14592710305832) (lf 8141337) (lf 8141337)) (node (lf 8470158879) (lf 6624438387743752) (lf 8470158879) (lf 8470158879)) (node (lf 61198023) (lf 9023579756747836) (lf 61198023) (lf 61198023)) (lf 198981))) (node (node (node (lf 10231303) (lf 13421542128656) (lf 10231303) (lf 10231303)) (node (lf 23801976461) (lf 54050894) (lf 23801976461) (lf 23801976461)) (node (lf 53843653) (lf 8175712404011020) (lf 53843653) (lf 53843653)) (lf 16807930421)) (node (node (lf 14041896524420) (lf 17474107488272) (lf 14041896524420) (lf 14041896524420)) (node (lf 32664021683) (lf 14525081352212) (lf 32664021683) (lf 32664021683)) (node (lf 126681) (lf 6204153822991396) (lf 126681) (lf 126681)) (lf 9024618900863164)) (node (node (lf 14592728181394) (lf 17341768297500) (lf 14592728181394) (lf 14592728181394)) (node (lf 8202774059) (lf 16797529073712) (lf 8202774059) (lf 8202774059)) (node (lf 130783) (lf 9019316733239338) (lf 130783) (lf 130783)) (lf 208165)) (node (node (lf 87715) (lf 28483561512) (lf 87715) (lf 87715)) (node (lf 101059) (lf 6274243931687944) (lf 101059) (lf 101059)) (lf 12674084653010984) (lf 215375))) (node (node (node (lf 4758337232222555140) (lf 33874049052) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8468586027) (lf 14521856968712) (lf 8468586027) (lf 8468586027)) (node (lf 62758603) (lf 8174200843947022) (lf 62758603) (lf 62758603)) (lf 126707)) (node (node (lf 14175577117830) (lf 33860679696) (lf 14175577117830) (lf 14175577117830)) (node (lf 15719492133) (lf 15349719267364) (lf 15719492133) (lf 15719492133)) (node (lf 25473561) (lf 6697971986495524) (lf 25473561) (lf 25473561)) (lf 9024755801373886)) (node (node (lf 9857674860046344) (lf 17482429013020) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8809175004832938) (lf 14526165583932) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 124647) (lf 8597242509288496) (lf 124647) (lf 124647)) (lf 212269)) (node (node (lf 5299825134215644166) (lf 48788526) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632797480068) (lf 8597099701624840) (lf 8036632797480068) (lf 8036632797480068)) (lf 61707947) (lf 218459)))) (node (node (node (node (lf 83595) (lf 215409) (lf 83595) (lf 83595)) (node (lf 87595) (lf 34138553396) (lf 87595) (lf 87595)) (node (lf 31325523593) (lf 6624851241478156) (lf 31325523593) (lf 31325523593)) (lf 6597218146260130862)) (node (node (lf 37558923) (lf 52528712) (lf 37558923) (lf 37558923)) (node (lf 5444222897855679502) (lf 15347297047564) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 108227) (lf 6274245542300692) (lf 108227) (lf 108227)) (lf 33356411)) (node (node (lf 46473869) (lf 21216902172) (lf 46473869) (lf 46473869)) (node (lf 32930876053) (lf 15972892725286) (lf 32930876053) (lf 32930876053)) (node (lf 114387) (lf 6626778876502054) (lf 114387) (lf 114387)) (lf 198925)) (node (node (lf 8194894349) (lf 41467934) (lf 8194894349) (lf 8194894349)) (node (lf 34006723245) (lf 17624990548084) (lf 34006723245) (lf 34006723245)) (node (lf 125669) (lf 9020142440708146) (lf 125669) (lf 125669)) (lf 217399))) (node (node (node (lf 43324037) (lf 217469) (lf 43324037) (lf 43324037)) (node (lf 8200149547) (lf 48816186) (lf 8200149547) (lf 8200149547)) (node (lf 53843595) (lf 8174475453420556) (lf 53843595) (lf 53843595)) (lf 12956660217204784)) (node (node (lf 4830535840238408708) (lf 14595423774792) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 46487696) (lf 14523737596942) (lf 46487696) (lf 46487696)) (node (lf 45651) (lf 8600949602963476) (lf 45651) (lf 45651)) (lf 6849983639570135100)) (node (node (lf 11422415381) (lf 45111324) (lf 11422415381) (lf 11422415381)) (node (lf 64843431) (lf 14523746509872) (lf 64843431) (lf 64843431)) (node (lf 32815693) (lf 9020140830095398) (lf 32815693) (lf 32815693)) (lf 215325)) (node (node (lf 25443857) (lf 53516328) (lf 25443857) (lf 25443857)) (node (lf 25684700831) (lf 6624850704607240) (lf 25684700831) (lf 25684700831)) (node (lf 62770855) (lf 9023580830489668) (lf 62770855) (lf 62770855)) (lf 206149))) (node (node (node (lf 52236935) (lf 26212326424) (lf 52236935) (lf 52236935)) (node (lf 45438629) (lf 55631956) (lf 45438629) (lf 45438629)) (node (lf 113357) (lf 9020274779388940) (lf 113357) (lf 113357)) (lf 66448115)) (node (node (lf 4865508142411944966) (lf 11839089432592) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8527424343074466) (lf 16795911120916) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 108183) (lf 9018903611069476) (lf 108183) (lf 108183)) (lf 6886012574028577854)) (node (node (lf 14430743) (lf 52465692) (lf 14430743) (lf 14430743)) (node (lf 5660817894048289818) (lf 14525089216562) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 54885) (lf 6909079025907754) (lf 54885) (lf 54885)) (lf 207143)) (node (node (lf 5262036981152760836) (lf 6556823253969964) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11428729413) (lf 9018624975064072) (lf 11428729413) (lf 11428729413)) (lf 31333140680) (lf 211285))) (node (node (node (lf 27017941639) (lf 24201947176) (lf 27017941639) (lf 27017941639)) (node (lf 6589009423) (lf 14522662278152) (lf 6589009423) (lf 6589009423)) (node (lf 62758543) (lf 6626775655276558) (lf 62758543) (lf 62758543)) (lf 66973427)) (node (node (lf 4464141) (lf 21246262296) (lf 4464141) (lf 4464141)) (node (lf 10844766129644564) (lf 15972892200996) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 56994457) (lf 8597928093448228) (lf 56994457) (lf 56994457)) (lf 17347443297)) (node (node (lf 56963733) (lf 33855422492) (lf 56963733) (lf 56963733)) (node (lf 8809174868251802) (lf 16797532219452) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 120515) (lf 8175717235849264) (lf 120515) (lf 120515)) (lf 215343)) (node (node (lf 15829951136902) (lf 55617582) (lf 15829951136902) (lf 15829951136902)) (node (lf 54366919) (lf 8597237140579336) (lf 54366919) (lf 54366919)) (lf 66439885) (lf 215393))))) (node (node (node (node (node (lf 4650039322884967428) (lf 197987) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436553) (lf 34124390446) (lf 6587436553) (lf 6587436553)) (node (lf 8106588688450694) (lf 9020136803563528) (lf 8106588688450694) (lf 8106588688450694)) (lf 33884326060)) (node (node (lf 10464723799172) (lf 26220194862) (lf 10464723799172) (lf 10464723799172)) (node (lf 8468059687) (lf 14526151952392) (lf 8468059687) (lf 8468059687)) (node (lf 54368969) (lf 8175712672446478) (lf 54368969) (lf 54368969)) (lf 126709)) (node (node (lf 4463113) (lf 24467500056) (lf 4463113) (lf 4463113)) (node (lf 64318131) (lf 17620549042212) (lf 64318131) (lf 64318131)) (node (lf 63069) (lf 8389845516341284) (lf 63069) (lf 63069)) (lf 199939)) (node (node (lf 15481371) (lf 21218480158) (lf 15481371) (lf 15481371)) (node (lf 8202770973) (lf 16385215880254) (lf 8202770973) (lf 8202770973)) (node (lf 117349) (lf 9020279611227184) (lf 117349) (lf 117349)) (lf 201009))) (node (node (node (lf 3412485) (lf 202101) (lf 3412485) (lf 3412485)) (node (lf 5372024290913567754) (lf 27696602166) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31325522569) (lf 6203738284902412) (lf 31325522569) (lf 31325522569)) (lf 32139496654)) (node (node (lf 53288587) (lf 55658068) (lf 53288587) (lf 53288587)) (node (lf 15179472429) (lf 15349712975884) (lf 15179472429) (lf 15179472429)) (node (lf 6128983214411523140) (lf 6626776460582932) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66451179)) (node (node (lf 39660179) (lf 24172843036) (lf 39660179) (lf 39660179)) (node (lf 10911423350197270) (lf 14523476500522) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 104091) (lf 8597103728156710) (lf 104091) (lf 104091)) (lf 197903)) (node (node (lf 25677346447) (lf 24441805864) (lf 25677346447) (lf 25677346447)) (node (lf 97855) (lf 6202088480577544) (lf 97855) (lf 97855)) (node (lf 60132005) (lf 8386962519522364) (lf 60132005) (lf 60132005)) (lf 215355))) (node (node (node (lf 43330181) (lf 215423) (lf 43330181) (lf 43330181)) (node (lf 8200149541) (lf 52478024) (lf 8200149541) (lf 8200149541)) (node (lf 10354461197) (lf 6908250365648908) (lf 10354461197) (lf 10354461197)) (lf 64349875)) (node (node (lf 27552717445) (lf 19337852944) (lf 27552717445) (lf 27552717445)) (node (lf 91699) (lf 16795909548046) (lf 91699) (lf 91699)) (node (lf 60999) (lf 6203878945082404) (lf 60999) (lf 60999)) (lf 67500789)) (node (node (lf 28635900563) (lf 34124356636) (lf 28635900563) (lf 28635900563)) (node (lf 93877) (lf 15349990849584) (lf 93877) (lf 93877)) (node (lf 66435789) (lf 8601364335746086) (lf 66435789) (lf 66435789)) (lf 218399)) (node (node (lf 19795243184144) (lf 66123816) (lf 19795243184144) (lf 19795243184144)) (node (lf 34141467830) (lf 6625950216243208) (lf 34141467830) (lf 34141467830)) (lf 15194181161) (lf 203083))) (node (node (node (lf 52252295) (lf 17948) (lf 52252295) (lf 52252295)) (node (lf 49636013) (lf 66649184) (lf 49636013) (lf 49636013)) (node (lf 106063) (lf 6202639041701902) (lf 106063) (lf 106063)) (lf 64342741)) (node (node (lf 21378702983) (lf 25002275856) (lf 21378702983) (lf 21378702983)) (node (lf 8201201189) (lf 14522669618212) (lf 8201201189) (lf 8201201189)) (node (lf 126615) (lf 8385997225615396) (lf 126615) (lf 126615)) (lf 34560931519)) (node (node (lf 48050839) (lf 57372) (lf 48050839) (lf 48050839)) (node (lf 25416263323) (lf 15971285258290) (lf 25416263323) (lf 25416263323)) (node (lf 6381115388755739682) (lf 8176266186360874) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 220457)) (node (node (lf 30783396517) (lf 28499290156) (lf 30783396517) (lf 30783396517)) (node (lf 30791799493) (lf 8385581150655496) (lf 30791799493) (lf 30791799493)) (lf 128747) (lf 221525)))) (node (node (node (node (lf 83589) (lf 202089) (lf 83589) (lf 83589)) (node (lf 14105727525) (lf 26890768436) (lf 14105727525) (lf 14105727525)) (node (lf 5912387942937561096) (lf 8600947992350728) (lf 5912387942937561096) (lf 5912387942937561096)) (lf 122479)) (node (node (lf 13764334260868) (lf 47269428) (lf 13764334260868) (lf 13764334260868)) (node (lf 14914706987) (lf 17620541702152) (lf 14914706987) (lf 14914706987)) (node (lf 54106312) (lf 6203739358644244) (lf 54106312) (lf 54106312)) (lf 125673)) (node (node (lf 19499129481) (lf 27688737816) (lf 19499129481) (lf 19499129481)) (node (lf 49638053) (lf 14523475451942) (lf 49638053) (lf 49638053)) (node (lf 63003) (lf 9023988852385828) (lf 63003) (lf 63003)) (lf 207763)) (node (node (lf 49102491) (lf 24200636446) (lf 49102491) (lf 49102491)) (node (lf 16793233965) (lf 17622168043588) (lf 16793233965) (lf 16793233965)) (node (lf 30722629) (lf 9023165829271600) (lf 30722629) (lf 30722629)) (lf 202035))) (node (node (node (lf 9705989) (lf 215971) (lf 9705989) (lf 9705989)) (node (lf 12804953031818) (lf 33870641206) (lf 12804953031818) (lf 12804953031818)) (node (lf 31329718921) (lf 6203875723856908) (lf 31329718921) (lf 31329718921)) (lf 15195755057)) (node (node (lf 72205) (lf 99936) (lf 72205) (lf 72205)) (node (lf 15179471401) (lf 16383592160268) (lf 15179471401) (lf 15179471401)) (node (lf 32941386389) (lf 8597238751192084) (lf 32941386389) (lf 32941386389)) (lf 66975419)) (node (node (lf 47003283) (lf 26862440476) (lf 47003283) (lf 47003283)) (node (lf 10915272581729302) (lf 15349720840234) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25475669) (lf 8175028698899494) (lf 25475669) (lf 25475669)) (lf 206101)) (node (node (lf 15281266963598) (lf 34124356648) (lf 15281266963598) (lf 15281266963598)) (node (lf 8471207455) (lf 5780013451320328) (lf 8471207455) (lf 8471207455)) (node (lf 29150759) (lf 8389848737566780) (lf 29150759) (lf 29150759)) (lf 207165))) (node (node (node (lf 69127) (lf 13420736819216) (lf 69127) (lf 69127)) (node (lf 10559441249522700) (lf 53534796) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 11687544079550476) (lf 9019450145661964) (lf 11687544079550476) (lf 11687544079550476)) (lf 125557)) (node (node (lf 7189451020506244) (lf 12801165244432) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 5516420680164066322) (lf 14522665423892) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 111315) (lf 8385310030842916) (lf 111315) (lf 111315)) (lf 66448093)) (node (node (lf 28635900549) (lf 12806265531420) (lf 28635900549) (lf 28635900549)) (node (lf 95803) (lf 15972895346736) (lf 95803) (lf 95803)) (node (lf 65119) (lf 6697148158074922) (lf 65119) (lf 65119)) (lf 202021)) (node (node (lf 26147) (lf 27409815592) (lf 26147) (lf 26147)) (node (lf 17480431529118) (lf 9018487536109576) (lf 17480431529118) (lf 17480431529118)) (lf 12674084653025320) (lf 218445))) (node (node (node (lf 9808654857) (lf 28496930844) (lf 9808654857) (lf 9808654857)) (node (lf 49633933) (lf 14518635730952) (lf 49633933) (lf 49633933)) (node (lf 11759152057324558) (lf 6625951021549582) (lf 11759152057324558) (lf 11759152057324558)) (lf 34021419701)) (node (node (lf 27824823943) (lf 28491950096) (lf 27824823943) (lf 27824823943)) (node (lf 15717393957) (lf 14523743364132) (lf 15717393957) (lf 15717393957)) (node (lf 23374409) (lf 8175028430464036) (lf 23374409) (lf 23374409)) (lf 9024756340350174)) (node (node (lf 48049799) (lf 14595931543580) (lf 48049799) (lf 48049799)) (node (lf 25684694683) (lf 17620552712242) (lf 25684694683) (lf 25684694683)) (node (lf 117443) (lf 9023989657692202) (lf 117443) (lf 117443)) (lf 204075)) (node (node (lf 15692243223684) (lf 34136456236) (lf 15692243223684) (lf 15692243223684)) (node (lf 8036632798268098) (lf 6697143594672136) (lf 8036632798268098) (lf 8036632798268098)) (lf 62772939) (lf 210267)))) (node (node (node (node (lf 83591) (lf 209263) (lf 83591) (lf 83591)) (node (lf 5335924437551695880) (lf 47235124) (lf 5335924437551695880) (lf 5335924437551695880)) (node (lf 31325523653) (lf 6624438924614668) (lf 31325523653) (lf 31325523653)) (lf 15195741743)) (node (node (lf 11278859) (lf 48842298) (lf 11278859) (lf 11278859)) (node (lf 14910508559) (lf 15346491738124) (lf 14910508559) (lf 14910508559)) (node (lf 53579920) (lf 8596276678510612) (lf 53579920) (lf 53579920)) (lf 119513)) (node (node (lf 46473871) (lf 33862776856) (lf 46473871) (lf 46473871)) (node (lf 64318117) (lf 14525354507302) (lf 64318117) (lf 64318117)) (node (lf 113355) (lf 8174478943081510) (lf 113355) (lf 113355)) (lf 201993)) (node (node (lf 7612941) (lf 27421874206) (lf 7612941) (lf 7612941)) (node (lf 25416264365) (lf 16799551514734) (lf 25416264365) (lf 25416264365)) (node (lf 64344805) (lf 8175717504284722) (lf 64344805) (lf 64344805)) (lf 210231))) (node (node (node (lf 18106885) (lf 212349) (lf 18106885) (lf 18106885)) (node (lf 16105366963338) (lf 27697650746) (lf 16105366963338) (lf 16105366963338)) (node (lf 20223499) (lf 6204150601765900) (lf 20223499) (lf 20223499)) (lf 12956660217204784)) (node (node (lf 4829408839209325572) (lf 66160252) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 10703752285149224) (lf 14521858541582) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 8600134121530516) (lf 8597925945964564) (lf 8600134121530516) (lf 8600134121530516)) (lf 17346914877)) (node (node (lf 7121154581) (lf 34124353564) (lf 7121154581) (lf 7121154581)) (node (lf 50163367) (lf 16383600024618) (lf 50163367) (lf 50163367)) (node (lf 24422989) (lf 8175715893671974) (lf 24422989) (lf 24422989)) (lf 218393)) (node (node (lf 8141329) (lf 47737896) (lf 8141329) (lf 8141329)) (node (lf 17062194735) (lf 8172550771186696) (lf 17062194735) (lf 17062194735)) (node (lf 61197991) (lf 9023992073611324) (lf 61197991) (lf 61197991)) (lf 200005))) (node (node (node (lf 37556871) (lf 13425300239376) (lf 37556871) (lf 37556871)) (node (lf 46488235) (lf 54059086) (lf 46488235) (lf 46488235)) (node (lf 53843597) (lf 8386818638116876) (lf 53843597) (lf 53843597)) (lf 13096641922902068)) (node (node (lf 73231) (lf 10877015178256) (lf 73231) (lf 73231)) (node (lf 32662447763) (lf 14525349788692) (lf 32662447763) (lf 32662447763)) (node (lf 111255) (lf 6626366291203108) (lf 111255) (lf 111255)) (lf 130687)) (node (node (lf 7471476828873860) (lf 48788508) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8471209515) (lf 17620552187952) (lf 8471209515) (lf 8471209515)) (node (lf 114335) (lf 6626916852327466) (lf 114335) (lf 114335)) (lf 197927)) (node (node (lf 91811) (lf 34124390440) (lf 91811) (lf 91811)) (node (lf 102083) (lf 6626087655197704) (lf 102083) (lf 102083)) (lf 12674084652486696) (lf 216399))) (node (node (node (lf 4758337233298133510) (lf 42810398) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6589011471) (lf 15346490689544) (lf 6589011471) (lf 6589011471)) (node (lf 54367887) (lf 9018625780370446) (lf 54367887) (lf 54367887)) (lf 130807)) (node (node (lf 14177456166022) (lf 34129116176) (lf 14177456166022) (lf 14177456166022)) (node (lf 15719492117) (lf 14525353983012) (lf 15719492117) (lf 15719492117)) (node (lf 23368217) (lf 6909078220601380) (lf 23368217) (lf 23368217)) (lf 8989227831901374)) (node (node (lf 40185493) (lf 28479367196) (lf 40185493) (lf 40185493)) (node (lf 8809175004832922) (lf 15971287879740) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 118467) (lf 9019454977500208) (lf 118467) (lf 118467)) (lf 216365)) (node (node (lf 24471487622) (lf 52465710) (lf 24471487622) (lf 24471487622)) (node (lf 101959) (lf 9019312169836552) (lf 101959) (lf 101959)) (lf 66442957) (lf 207763)))) (node (node (node (node (lf 99979) (lf 216433) (lf 99979) (lf 99979)) (node (lf 7931189803) (lf 17341499883572) (lf 7931189803) (lf 7931189803)) (node (lf 56988357) (lf 6906326220285964) (lf 56988357) (lf 56988357)) (lf 34288293583)) (node (node (lf 40704651) (lf 53560908) (lf 40704651) (lf 40704651)) (node (lf 5444222897720151054) (lf 14523468636172) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 124627) (lf 6626089265810452) (lf 124627) (lf 124627)) (lf 32831035)) (node (node (lf 46473865) (lf 21218475036) (lf 46473865) (lf 46473865)) (node (lf 8597930391455892) (lf 16383598976038) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 108235) (lf 6697147621204006) (lf 108235) (lf 108235)) (lf 199949)) (node (node (lf 5119330265992800268) (lf 41476126) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25416001708) (lf 17624993693812) (lf 25416001708) (lf 25416001708)) (node (lf 117445) (lf 9020279879662642) (lf 117445) (lf 117445)) (lf 219447))) (node (node (node (lf 51712645) (lf 219517) (lf 51712645) (lf 51712645)) (node (lf 6588487181) (lf 33871689786) (lf 6588487181) (lf 6588487181)) (node (lf 61710027) (lf 8385581687526412) (lf 61710027) (lf 61710027)) (lf 25305976983600)) (node (node (lf 4830535840239196676) (lf 17344202864712) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 90796) (lf 14525079779342) (lf 90796) (lf 90796)) (node (lf 45639) (lf 9023162071175188) (lf 45639) (lf 45639)) (lf 13378874296023100)) (node (node (lf 4973805503337735172) (lf 14591636559900) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25683650215) (lf 15348380230704) (lf 25683650215) (lf 25683650215)) (node (lf 24418845) (lf 9020278269049894) (lf 24418845) (lf 24418845)) (lf 217373)) (node (node (lf 7614993) (lf 54041640) (lf 7614993) (lf 7614993)) (node (lf 34275686071) (lf 5851894024521736) (lf 34275686071) (lf 34275686071)) (node (lf 64868007) (lf 9023997979191400) (lf 64868007) (lf 64868007)) (lf 209221))) (node (node (node (lf 39657095) (lf 13424765463576) (lf 39657095) (lf 39657095)) (node (lf 49633963) (lf 33878505556) (lf 49633963) (lf 49633963)) (node (lf 105101) (lf 8176262159829004) (lf 105101) (lf 105101)) (lf 64349877)) (node (node (lf 4866634042318787590) (lf 23123220496) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 8527149196461202) (lf 17620544847892) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 114375) (lf 6626778608066596) (lf 114375) (lf 114375)) (lf 6886012574026480702)) (node (node (lf 14433815) (lf 53516316) (lf 14433815) (lf 14433815)) (node (lf 25685227187) (lf 12943177316402) (lf 25685227187) (lf 25685227187)) (node (lf 58981) (lf 8175716430542890) (lf 58981) (lf 58981)) (lf 211241)) (node (node (lf 5263725831013024772) (lf 24472742956) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5840188786643076100) (lf 6204150064894984) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 120427) (lf 212309))) (node (node (node (lf 20573393541) (lf 83496) (lf 20573393541) (lf 20573393541)) (node (lf 14911036967) (lf 14523467587592) (lf 14911036967) (lf 14911036967)) (node (lf 27836386959) (lf 8597100506931214) (lf 27836386959) (lf 27836386959)) (lf 64874167)) (node (node (lf 6581132813) (lf 39866392) (lf 6581132813) (lf 6581132813)) (node (lf 10844766129637396) (lf 16383598451748) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 111305) (lf 9020140561659940) (lf 111305) (lf 111305)) (lf 17347437153)) (node (node (lf 56963721) (lf 34124382236) (lf 56963721) (lf 56963721)) (node (lf 96829) (lf 17620555333692) (lf 96829) (lf 96829)) (node (lf 120483) (lf 8386823469955120) (lf 120483) (lf 120483)) (lf 216367)) (node (node (lf 15829951136902) (lf 49198) (lf 15829951136902) (lf 15829951136902)) (node (lf 60658375) (lf 9019449608791048) (lf 60658375) (lf 60658375)) (lf 66439853) (lf 217441))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36e87624ec418f0638049254c932254496725987ca1f38c11208c7f22084eff4108efe14e5d6341790393ecc9f67584e1b0038fee3864cdf3378fb177acb2a2c2496f24d8a8a25b5cbf2aa9cbd4f2d3d20dc93c9779c9ca0c057b74018fc95e5d81a5e5840a5ed4fa34218fa1778cd521cc8cca36a5d0b35487327425d030ea9d01773c76e77153cb4f29315758c9367585dc3261898219747cb24d87c9731c93673153cb4f49dce73993c940fd04240f53cb4f493ca75d9db14f2c31e76c934a4ef93b20f9874e4f78ce60b19de27798a962ab83860d591be06b81d677093c9779d3de37f93d5778d34a4ec85564f55ddf0e191bd776cd521e09dd1775c7ce2595dd32aa8e0633b8de1773ddca76c505724d8a8a3379055772c7822aa9ccd758ccc675857df5f79a3e10199c175dcaae7334fb324d8a8a75d4f073d98f053cdca9e3cf8f36401905e3ec908e2378a163715dc70f9865d770cc323709dbf14e9dbb4249db74108efd76cc3824805daf24d9d7576acaae0b6831e0d95da721d8a55768c66618f5ce72ab9ce572fc77e72f5d9f03f80f60125d9b1959d971ad8f32764d0723d25d8f34e9cf13cbd0863cb4fd34218fd22665d8b33e8d022c2496f27e896d761d0923ebd0423eb5d833378a8a36a5d7f1649ba575ecaae1e09b9575dc29a25b5d732798ab175bc93e2955d6b2db8bb9756dd5a36e5d672cd83d5758ca8a25b5d5f2b58bb9756dcfe2ac5d572948da9754c5ea6795d4f1959d4b4178f35751ccf233a8b09413d05a4135d433568d562c25d3f24f8d563264e5f24d8e5d74ec5226bf5d372aa8d5e1e08ded74cc9362a1896d74bc93625b47cb1f2896574acb2a3035d2724d8965400d0064005d232f29ca9747c25616d5d1b0b5811f20089d1046c11a004811d745cb62744cb2a2ee5d0f1649b39334ccbe3348b09742c5a61bb5d070c681c60d54f433d98f41740cbd61195cff3fc9cfb421908173dc31e2ab9b961bb82d20b685bd73cca9e339877236e5cef6ea8d7941bd07241b507741d9cea2554fc33f08d7a4179075209c8263e0cfbe41c8f8173ad05e3f05ce71de82da6e55ce341b9cdf41c9089736cb623775bab6ea906d735ccba3308b093a3d0063a34e7741c8e75734cd3a35e5ccf0b19b95732c31a0d643bf01b83bd731ca861f28969306c1423064eaf03a8eae4188e25730cbe23125cbf3579c7b3418de12e0cb122e743fb0e98b820fe5c4b0e99c4a19e89d22e09c79712c3a60fc9bbb33c9c491b5c3aa1b59bba1195cbb02081a572dcc5e15b4e6f4018e6d72cc0826e4819572bcf163a55cab2ca8c11729cbd605084c211a5c932db9c91728cb7a3125c9f0548a5506acb3a36a41a3068801606a5c9b27f89d1725cbd61185c9303083fd723cbc214881321125c8b2db9bf93d6d02a3d65c870e191f1720cb623125c7f04c85121125c7b03383f571dc14a1195c733b48e9571bc3ae1838c8e16f4f7b3fb8f7971adbee3a548af22b88ca2955c670b88699718c8020125c5f04b8179716c7a225287c16e3cbc26e35c570ce9c5304981fe05b5c4f27c89d10fec0ce0fe5c4b2e089d1258c092258501f416901d711cbca3035c430c983220125c3f0e686a63d54e3f4198e3d70eca8e36a5c37085856970ccaf63125c2f07f856970ac50615b5c273ab9062708cf0a15a4e0f383800d707cb4230341e30d481e11fac7aa23187e9706c7a22c7894a1f1505727c896d230c8c222a8a553c5d0623c5428332c82823879055705cf1e4168ed9704c3361ca5c0f085816d702c7aa1fa5c0703389d1700cb622ee5bff1e887c632c8f773dd905340a90516fec0c20fd5bf70fb83f20098ae611b5bf32d283a218b83d56fbd0623ab4eb70e880962d383dd385ce163ad5beb1eb80c62418b762035be73029be32f38bd22955bdf3ab90623c25bdb3ac8ed74198ed53d5c33a04b848a1ca84423b48f556f5ced238e5bd31ea80962d387e16f3c7aa0258b4e1f94e5f27d8971387ce1e3974ed34188ed16f2ceb23c6d0663c6400b0e7800a027859e19083f9392cfee3925bc73908f734168f716f0cc8e1705bbf0e880962d383d965ac0860654e9f4168e9d64acbea0558469404ce164048acd306cbe21194c173058ad630658130e680aa14483e95f9d7e664a85ee67c57e717a85f265a57cf0298b5a0fa57c75f197ce5f7851e5f957cf13c84ea60457c75ef97ce14197c56eec1562955bb70528bd611b484b10484025e444ab05084aa065482f212882e27455572f88c4d554d55255589d16eccd663588b092f7c31a01249631ea89622d187e92f6cbde2f68a552ebd0723ef4bab2eb8ab62ea5baf3f0905e39e5bab41c8ff5388ce223ec4de73578de5315cbe211b4c533158ae63145ba70c387061ad46eb2fa8a551b5c6d605484691b9c6ea29486e530ecb562f08c396e8c2d20c583656e7cbee2fe8b096e6cbf22ff8b096e5c31e0d65b9304f81462955b8f0e6851e1a984456e2c25616f5b870e483bd) (ReplayFast.packedGroup 6 0x3e88d3a3098db626388e1787cbca3045e1b1e18359785cfae4248dc1209c7ba29b88262545e1302287e1384ca9e0ae8ce6384909636d5e0f2359d8636d5e0b341878637b5def2268f9a39f5dd71e09dcd774c02a0a85dcf3578de176acfae3a2411f02f811d75ccc2a36f5d632858db52f6c31e0d949032f689022215d5b76c8da9236c7f22365d3f3628a55747dd862355d1b1ee8952743c892741cf9a3f15cdf23a8a55736c9522eb8ff62ac481b29b87ba2068951733ce224115ccb0b4804936ecd3a36e5ca70d5831e1e35c9730b88e171fc2d20985c3f2cc87e16ffc1420695bf70258b4e0f857cf3518ddd49ec86a23550872858d7d41cc0921f8506730a876e37050632298a5517ec5fa49e505f045807601f8971416c07601f89690b7c2de02ec0ba27447d71f59d25410c892235902f3e88f91259c936259502b2c79bfd002c3a60024f570e68f55409cce6773501713a9c3d0efcb260ef500f2ab9d19401c3a67254fef0ea9bf53fac3aa7254fe70e59c7d212c40e2124f6710597cd167c39e167459b0e78599168c39e16843eb0e583e9112c39a11244430e68441113c39a11344470e68445114c39a11447bf1e887bd1f0c7a21f047c71e887c50f1c3920f148db2a688d9255c932255494f24c894d256c9322564ab32a58ab136eca9e36e434b2a8834936fca9e36f4db72a78db5371ca9e37148e72a688e5238ca9a23848d72a688d5237ca9a23743c30e483c10eec3920ee4ecf3d98ecd3f6d0063f64e134018e113a0d0063a04f8b4018f89003d05a0034e574168e5538bd05a38b4e0f4198e0d3dbd0663db4e9b4198e993e6d0423e64eef4108eed3b1d0423b1499b41789993b0d05e3b04f8f41c8f8d3e5d0723e54eeb41c8ee93f5d0863f54f474218f453bdd0863bd4f633d8902d3f8cf624094f7f3d88f7d394cfee3944e333fb8e31396d02a3964fdf4188fdd393d0623934acf4058acd3f7d00e2b34a233f98a213f6cfea2884fd73f78a213e3cfe2288499b3f58999384cfda26648733e38871003ce120035c8f2a59d71722c60e323825a19a85bd1f2c9f22a187c971dc2c60d64dc32a78dc1336ca8a336510b2aa9109706ca027375bfb2ab9cc96f0c3ae7475bb701a9c196e8c39a7235b970ea9c756e2c3a66fe4c1b0ea8c1964ac3aa6ed53df0eb9bc14f6cb7a5554de72aa8de5315c3aa31543e30e883e10f7c3a20f747df1ea87dd1f9c7aa1f94c9b24f8c99098c94209843d70e883d50f6c3a20f643d30e883d10ffc3a60ff445f0ea845d0fdc3a60fd43f30e983f10fbc3a60fb497724d897525ac93625a497324d8971221c7b222147e31ea87e1203c7ae203446f0ea846d118c3aa118446b0ea8469119c3aa119490b2a9890937bcaaa37b4ddf2aa8ddd170c3ae17045c70eb85c516fc3ae16f45b70eb85b516ec3ae16e53d70eb9b890d8caae0d843572ab83550d6caae0d64de32aa8de137acaaa37a53d31de9da94f3cd467744cfb33e9d3d4f2c3aa72953c70e99c894f0c3aa64a53bf2ab9ba14edc2c20c043672ab83654ecc7fe274531773986990abc02a0ab52033ef80490d7caae0d751bf01c810d336c9363369dd5442cd0273651070b689d13f2caa61fe89d117ed3d217e89f624d93ca4f6910644283820e1837248091be4c58aae0b18fbe1a586923f2874a4ed93be4f18722737828a0a5804a0739d1a0d58d1233b8cea0c793de16e93c237e9d0d3f2c9e60e092020dc93162a593ca4f68a821a586924ed93be1c893d63809d727338ff24f090860c38d3e1648f461ad87524ec4fbf2ab9d0520ec83a2744f8325296a535eccaa35e45fb3e093ce4f293da4f489da2a589fe24c8a820e083860dc920246f93162ab82c6737869209993be1a593b61c88caa2558fbe3f29072401908a3ca85fa16493c27729b964f7874e34e8dfa77b4f833e093cd3e1cc7a7588f853e7d0063e74d7b24c8a821c88d793e0d3d20e08f8141dcb362ee4f8348093d24f193ca4f69e0a27789322a083724c59cce4f0871634f86963e093b635ecd7a09e9075733caae2a59dca7339ce64f7874e4ef8d3a3399d59782d3da37e93de1a593b609e8f821c889322778a822558fca4018f2a17e83724c59dca1a493c216493bd3e0ccaa1a593b5206cf822065e0707181ce0125e0334c9df72e28c71777c6221a65d670e89d6576ccd4e3528b09757d05e3e14e873d98e85737c2c60428301724c6221cf50834218a9e4208db93c7d05a3c753cb4f49db24f49cde3518e064f29df62aa8cee3779c7a777934a4f593b2155857e4ef82c628193c24419c9204283021a59d1e1cf93b61c185926b85c934d293be4ec83e64f5855615f91064f18b9672489d22dd88f20fe8c4e7579a45724ca465a6961e7248355737d3de4f493ca4f09cde4f55dff3508a9e1d69def3398db9737cdfe1a486964ef93b63399dfa77b8f4b7378f4977ecd421d69d7d77dc3724c54cdf27e8cdd71ecaae1e19c7977cc15e2265def3508a9e)) (q (ReplayFast.packedGroup 6 0x83cc66e83bcb6e0fc60e332185a154be0e2550954e123952d838e0e2576849657a60eb107a0e7124934982cc05e82c60e3124849a5a160df2cda0db01e83d9835cea638c80e1834ce323a960cf2b98c11832ce4e07060c718b8da915cc47e15c60632c8a061830c37a4b26067819951610695f9819c41e8195c570169c5582fc85a04451fb47e933982ed0f20dc90d982dc05e049a0b380c83c5828e0a282bd69e4b2837647c569f0da837248955035769502108969d82acb6e0ff60a70dc94cd828caae827d33a49091fb0e091f9826d4760dc92ad806e01a4d160971d99441824c6021a1608f0cb9c51822ce963b49ba1821dc720f160832dba07f02d83fd81ed28281dd3fe0dc931981ccaae81c87761d8932581ccaaa2ab93461d7948181bc3724b4606b0e0922d819c42653b606301783c5817cb7a0fc605b21682413d7ce4a3d7605703083ed814d3261dd9481813c3824a0562b57a96861009629812cb6e80b604702d83f54ebc0b60fb53a702d935f2db83f54d5caa62aa93564d78aa62aa935630b93a54d5cc2a30993554e8caa62aa93ae4d68c324e845770858575810c1fa05b603f204891d80edc6a7fe6037279948980cd9aa05b602f0fd80322c2602b392816d809c3724c460231dc875a4c9601f0cb816d7fdc0a67fd601b1d59481805cb7a0fd60130e19339803c8be7b541e72a98aae04e81e5802cbc211241e708781e5801cc5e2d58ba1800c1f20665fff19b87997fec0aa14b9ff54c3d30e1dc935d7fdcb5e0fa5ff353383724b55fef2fd8b097fac3724e15fe70528c55079c0ae0795fe301783b9265caa62ab865305280c207b464f19489961935fdf27f8a060455fdb01887be6f181717f5c4767f4c0526e15fcf2f584ae6e55eff2d59efd15cc12e15c5eff2c69efe7f05fcb2f28b7a7f1c8fa3135fc30179b853b5c8466f445732f084f215c8ed61125fbf02a8b5a6f7c4fa15c9bde0fa5fbb04b84e61125fb730c8dbd7eccc8e16f5f3301c821e7cc5faf2f28c097eac90a7e9c22a24b5fa327d8a8a3319d25213c84e2cc807e1f95f9f2ca8b3a34c5f9b2799f972998ab17e4d2161f2921975ccd4275c5f8f0309f217e2cc267e18db6260898e2ac9e2a2355f8742490963eb9002235897e2ac5f8327e80fe0a583017dfc9e60ad5f7b01f8b3221387e17ddcbd62d084ba3045f7312d80860695f6f12e9f417dad03e3ff5f4f2a28a8e70257a75e9841e10484265df57a77d3842210297a57d3df4e5e15a5f675849a62657f75fd847a12399b55fdd9ca1209aa55ead7f6108840a5ea57f769784065fd5f67004802a0a95f63102841266f402f00b803276259c36a799c21209af17d7c07a7d6cb420f65f5717799857d4cbe21185f4f105998d7d2c0360ac41976e49f020655f4774982b17d0cb420f55f3f02082b17ceca7e05a833d78fcb7a78f5f372988ab1076c1de07680497ccc13a0665f2f023809625a5f2b2bb8afa3135f272b58c4d7c8c3fe3408b7a37b5f1f05a98597c6ca162355f137499f1274b5f1774b9d260959f1302482a17c3ca3228d86f17c2dbba0ff5cc727c9cc57c1cbd22215d1f1db9d1d7c0c0820228969747cc321fc886a7478dc5781deea7818bdf7ba83620d782d62f75e9f0219e9d7bfcba27becfe23aa5ef735082b57bcc31e0d75eef26b89ca2185eeb0c582d20d65ee717586557b8cf7e1ef5c7f0c59c7d7b7ce324085edb77e8f4a77f5ed723e89257b4c0720665ecf21a88dd0c8c32216f5ccb0b59cc97b2cd3e35f5ec72bd8c117b0c5921d5870a6ca5ebf3f6907d66ace9e390584b6129ebe66a9a9a126986d7afc476124848e61c59ab1208486621584b61299be613848a66a584b7af984a12599ad7afc47e11e98510abc0120ab5ebb2d283e17adcc2a6dc5eb30249c09746ca6e21a9d1973fcdc273f8ab1214c85220c89d17abcb6a2d989d17aaca5e2555ea70e684760ef5d53120848e6aa5d4f7539ea67549b397a9c5d617799fd753da1e7539b6d7a8cce60adc2b62ac5e9f2d084da0f856fb07583551e7caae2aa879d5b6c7ba25456c332393d5581c13213b8441578d5e25be95ea17796c1578d6065b685ea578560717585ce5815e9b1309d01753c5ce6d2509b3d09099420ddfe1d682ba1648ce6753908d3b5ced63c342b74208ff10aac2b600682a921cd01221c5e9723e89297a4cd3a35e4fdf3f78f697a3cbe21195c1f2f59c1d7a2c7b22955d731d89d71742c31e7425e872ce9e832f28b0979fcd5e1bb4a1b28688993dfcf7e3aa5e7b6c5894a6555e773108c3e2c25e7374b9d260a59e6f2cf87e1206c27a2065e6b0c681da0d55e233098d3a73e9e2236f81ae1d38361799c80e2745e6340b8899797cce6266908d796cb461f75e5704e8195794cd5e37b5e4f2858899792c86a3f55e4733a8c99790c7f249e5cdb29789da1ee9cd978fc0c20ff5e3b3818d4678dccee3775e3316c8c9936ecce636e5e2f2d39c0978acfae3ff5e271fe8925788dcfa) (ReplayFast.packedGroup 6 0xd2463b18ea1958bdc0a201381f603a5f8f0c78d5e74d95da1bc5f237c89f8e0b5836576bc9fa76b409b27c80992f9cbe611a62f31c0843e6ab62ef89c96dd8afcfa273ea2bd8bac3e614e61c38708db58b9c0260fd62e3016833a05b614318ba1418b7c41e7f062db02a84fa0fa62d702d81158b4dbba79962cf2f984618b2ca9a2989e498b1c2520a862bb24d893e3385ca70b19ca68ae62c33418ded8afc8e2237898e75862bb0b183618adcd5e37762b34a5942e0dc931d5b0c5e617a85ce64d9a4e5b09a358abc8161ef62ab1b68c558a9c4ba0f442af02f80c627482fa27d82ad8a8c5b616e802a2ba83fd8a7c27a1c698392facbea119629b5308dfe52e62975018e0250062935168e02517617f5188dfe51651271a491252edcbb62ec9d417aad48230994791f5ccce27d87d578cc9da7aa494f276894d33fccfe78c48ab22aa17d5b6c9de5b640fb28080f9886c316845419724d8195788cdf67885e732a29e717dfcdfe7df5d1f3399d1d206c9de2065cf78869cf55e9cdfe5e9628f2ec8d318a2ccc61f24eff47b8dfe4794e8b3bf8e898a1dc8e48562832e5a10d89fe17a138627b2ce8ce189dcd3a35f6273250893e16f4dbf370898e36f626f48b8e0248a626b50e8dfe50c54db89a94da38094d589acdfe37e94d1899c9f674c5da72769da51d7c75e510626321e81597a2c93a7a2625f1229aa9769cc9e7aa494f297894d25acaa676947db1f6896975bcb0a6ec9d6d896c70e51d62570dc90d1894c806274624f1c69f39892c6fe1cd9f3a17e5e173099e1649e614f298a14d891d4261c1946d890c70e17e623f30992c188ec272255623700780420a862336e481a525ddd2e25d89f26f4622f246948d88ac08e0ac6227280829602662237da8c79887c40e7fd621b0eb83aa1b962172cf9c09884c3724af620f4ed8049882c91652a5dc70af876a77162072cf8b3a74962031d7940987fd2ae87ec38248461f70dc92b9725c2be0d24fc31fc9c9529cca723f061f302b8049114c52211461ef2b7804987acb1a0f161e71688abe0f1505b2c983c5026c7d24169f027cb8099878cf623aa61df23c89d1224ca7a35f8a1622460971dca095876d89a5fb81f664061d7341877e79461d33858e4177cddf213861cf2fa8885872c66a27461c72b48c4d870c98e49e5c631eb9c6186fce3e38a4fc309d8fc186ec47667f40f321a80f13abc3960298ead86dc1b67935dab06d834a76a9e4d86cc86a3e88fd6262c98a49e61af23e824186aca3e24261732b4a171220c88229557b32bb87ae2be87b25ec61a712b8c15570d61657085da5b85e2f0259e2d868cbd611b619f2cf87dd866c62a865c08e0f7619302383d1863c256170618b2b88afe30461870fb83f20329bb97b1cada7b153574d59735228c3a20ea84e1225c89628288a170fc84270f6183095860a16f48ef23b8a5585fcb3e2f48c0985ecb420f761772f58c0985ccae6302616f02b810d85ac4da305616719f85c5858c4ca305615f3418de9856c4d230561572688a55854cada2bd8c09853c86a30ca14b7e18dc1851c14206761432d283dd84fdac66aa848e66e5c4f2a987fa713613b10f9aa9789de2621842b734e82b584dcb3e7ac613324287fa24b612f10f86b9259c9f2259612b4168301793cc2e7b34a0f2839e4d849c5c21a161231eb893a274611f2989c8d060c18206280494edc9fa0a293b5846c99e26e8301098c2c209840d30b280d1779daf66c0894a65350e32699de5437d08a76486b503cc93229b8f8d03bd0de4388049000c0ee00080f1761cdc27619ecd03ec2ca03e83015b6ca6e5b6602f0e9a02d812c3a68125fbf1049fbd7e2cdfe7e25ecb29e9ec9209c9de20960a32f5a0a14e8c23e16253574d593a17eec47e7ee50673399065845c2d20d55fd71069fd5606caaa6065caf2979cad7dcc1427dc611301e83d1786c2da7865d0b1de9d090efc3920ef500712b90057c6c4ae3fa4cdb27c8cd936fcc267c68dbd843dc8e3ff903e31f5c4f24d9c4d6a0c7f22354903295814e240504321a9041683c31e2ab8d522a38a55667c31e0d548db21a88d9606c93a1eb8a0633b89d15e9cd427e24fc332a8fc225557975e99796105842266757e311b84e15eccc4a24257a76069a821019a0d212d7a65f8884a666841a5ec610b0dc90a5840c93a1eb8d22691cd0e27446df1b78a555f8d7a65f899ca1019a45819e06637fa1022c2610727d8969840d17683f8aaa24e8cee1eb8a0627482c682e60ff431838243660a312b8c11819d15e2c25e9b7eb8c0a2f38ddd72bc9da2ac55db0529e8d574d5da72b965e12395d172bc47a83f55db5a195da12096511fac08a2cf87e96f7c8b26f4563b1a5a0a157ec01200581ed572c1427a655170eb83aa1bd4f6702a9bdd0e5c3963d954f772b85a153bd4f657295fa10594ed53dd63a53d840a545563b101842258e5503819950183fc47657a60fb00781a57d6c0867d660f72cd80860f65c7371c9fe1))) (q (q (ReplayFast.packedGroup 6 0x27f8861011ca6221a8d3a7e240230118022427a10a42a509f429802200f8032688909d432cce645b50af3098ce636d50a700890a6432838642b516f3099d61008c02244ed0a644c48232e58821445ca86841402382e914a1ec893a6839e5e45b9ce644a91764458ce6008a3f22469139797ccee7ca9d3545bd16e37e9175688c1ea8dc51870e191dd45fc3e61519a2145edf3678a9e4143acd3e2a6886a7af50e71e182da0d850a7439a0fe457509f427838242950e743a90b645780470e190d9008c0224398a8229d8045454c7167b250f31ea917a7e8917d008ca6600850eb452915e1ea90ea45b9fa22be8b022c18aee2b790da4549cfa46090f2281a4820b1912a77fa3a9454d15e4548afa2c08b062bb8ade3fc9cae460e06645950eb4579182450891a44e89e643a90d943cc37243c518345790da0c3871643a8d3e4578afa2c08b062bb8ade25ea2ca41a91668199ec943aca6634f8a060dc90f292082c644aa3aa1d69ea1008ca6a297802103bc2ba7979dfd011c7aa4619fa246040231ea8022011803e00c80ee7e890e9922c7864f35e8b3549e89921c9f633589717a2caae0c79e89913c9fa913648333d8aae0b6a12191fca2628a9ead91ecbd66e5647752c8c2e50260a7829934591cca8a74948732c4881671647f71fc87f621c644b2a6886a3f5a44991be14234c646b5e3840e6656467309a1e5918c76e853645f4248fae790645b3318da9915cc526c8645323c8c51913c29a25c5ccf7339279912cf922265ebf7af9ec9911c2c61e38359910c78685761c72f2a1c67875ebb7cb9eb98b4dc068b4643f33d89d190ec85a24b4f4b3398d4277e8f4a37146eb1ba86f9186cc8e18664370ae902570ecd4a70e9ec58abc0568ab643368e98fa1449a9990bcaaa817a18690aca4278d5a5b0f99a5968dda2268e86aa68d642719ba05d908c2f62588861907dbc268d5d97765864d7b7c2fa0bb89d1340c3f28178d025f35a5b16487526964f4f3d39d4a193482703782722094bab028881603a9ede2ea641b1af860216e48af1b186ca22b64172108bb970fc8b670f6413274867a7c25c5b01a9c59903c0b20bc810d838c24a838640b01f9e6d901c9c634c4ce32bd8ce10a0c94a01a824a32185e20a04f7f2c987c23df83bd8fae3ea5b664037868a5278263ff73289d18fecfa63ea8bae7529dc225561e78799cad769cbae76963f73c18fb58fcdc8e30c8ff23e89cfa758dd626a0495309c89518fbc9363ec9fa202488c279b63eb3ee8fa279063e733b9dcd8f8c31e295623b29da2398f7ccee775409b0a780998f6ccd689963d729483558f4ca8a2955daf3359dad84bc7624229d9284b63cf7ab8bb98d2c2c63efa34a76763cb28a89d18f1cb3234c63c32b48b623388d312d2c9fe3f2463b2d286398abcb168ab634f0c78d5e1e086f1604cb5e2f085168d34fe76fb8ed26048ac63f963bf2ca8c098eedb6a6b1851669e63b72769d198ecc55630b85398ebd84a13885f98ead81a45d63a74f08bd67278469066c13e06663a36f584498e7c93e170639b0b183558e5c14e07a63936f18179080c20207e974d8e3c2ca02e638b0ff82f26ee63875d9820e60a63834fa931a1d593e50b3c2ce0b1878923bc34e23b4b672d99eae20ba37f27d87e5726cbba33d9c998dec31a0d563772d88bca8194cbf03d810a0bc9e6516acb0a6ec8cbe16a9e45712e18619d9c498dcc2c666761c33e89cfa870636f2a0872635f636b01d82b18d9dce27b263636ea9f35437c5924379dfd84bc30e1c3a12d8d7dc7a2949e198b0c0ce0fd61e78af8ff1830e2c23419fca1a1603b33b8de953dcaba2b294f60f160133748c5132dcb1e32d5b3753694c65338df653259e32cc87e53ddc4723044cb72529c5a3dd8cb5676c9ae19d995d65bceda3a78f1e87944c7131861e0f5595f0fe83fe03289d1656c40280e83c146cd1b2656a0c2468595b0db837247851b3490a01246c592f0098016044592312ea0dd17bc5ee6cd995a17a85ce65745ef64885ee67e85e267645ef17485ee67859236489926175992d656db3665685de65b5b3717c85e61769b3512ac23201c84a9217c2fe21781198d6cc8616763572c885f201983c1834c05683480e98d4cb1a0f0634f0fa80061125ea337e9ea136fdcfa3e88c268af834636f634b08aa3470c583558d0c2ca07383558cfd2260e191898ced1c60e1942d40ac94a32190298cdcd462408ddd8ccc24a09f632f101841a694632b8c69e2624b63278c9a32a64c85d2679632b17985ce658632767f99721769b398c8d80e2059b598c7c7fe218461b18693d58c6c9fe24b487f21f89098c5d1c2159940103ec01200a82b203e631316d9bc209683018c3cc268af52df2978a6229a92dd834e0d20ef630b86183f22db95018c1c14a11b4de71e0831e7738de627395da0d961ef0e8a1ee0f7630301e8b360f762ff052845d8bec94224d82b174fcda674f612b27e829684a619732385b90c4c3120af8756) (ReplayFast.packedGroup 6 0x59c827e55d83562c3964e0a1841e08280729208e963aa9bee3f888b658683a602d804a060992e46b88120d1a006598a42659b4b0f03e823e16148b72d6a2d909fc3b20f080fa059967222d80ae05d966a2c3827e102810e58686924eb427f019a4823a88e5a2c383b20f080fa059967222d80ae04382e209fa1f254d832e88e965a179924e8cc860e595427f019a4823a88e5a05996720eb965609285da43e827e18983325964b0f0ec83c203e816659c88b601ca23a16184e122dc226087828788e84e1059c0fa059822a05983c211c806605d966a2c685f20f18ea639280fa55d8286593823682395350a1c16607c83c211c806605d966a2c685f20f18ea639280fa08c9536049a01d059c3c211c806605d966a2c685f20f18e966fb816659988b6586817659a8b5a102828655da2da161964d0a1c0fa01f80ae0a148b703e807e02d82872118111059c3c211c806605d966a2c685f20f18ea63de8ea239680fa2529bb67168812222893605991dd05dc0fa0f0847224d884e599806e2c9817622d959e347967225291de17c83c63a98f7a3879bb6716888a2048167046992e0b882860599ed254d48b705d80fa0bd885a046417703e83c20ec817622d823e13848b703e81be567893621396662c9806e08f885a08a9d12593957688e8b6e2d89672586966e17c995906fc93625082f601d82a505dc23603ec8b65938cb622d964e16194fa55d80a259d88b659380520f0847229189ba07c823a54d83560499c2a101961a2dba0ee83c83f61999662595834603e81760f18b0e2c9a41659941771778d1e59c40fb04989363a58ea63938e4a06f817605b88ce22291fa247868a03e5c2b53e80520f08472920a41a3a9567759a967653e88b659383c2134820e54d567753e805222d964e108a4823a98e3292380ea028957632dc22e1614ba313e856922dd4fa22da48e59a8ba22d888127444ba353e88b6923966a2048052106a4823a59bee59ba21e5868b6e74448b753e8052106a4823a98e32150a2d655d88b654d821203a80a65869efe7f2966a59b8cb670a48b753e841a014a4823a98e328b595760888ba259a88b659d9ed670ad66a53e9c2a59b56777b5966e32dcc6259d48b70f0847222d4ba310680529208ea638ca2d655d8eaa3f88e966fb8b1a801966e32d961a0298b5a0e580ea1568ba17bfd64e0f0847254d9fca59b8c5e7bf48b722288b678a966570ac052106a4823a68f0e3a59bee0f084728879c2a586a0f2598621f13fa21d923c936204881659988b286764830f084726e18b222c6967234796697a0cb627a0641b3928e3205b80e20da93118fcc66e4eb43c315f83c18f1c69e82b615b22fa1598afc30243c43c3593a3c60f0967288ec62688e43c359385fa12495360f0841e100841a59a961a4e994f90f0e2be0f063ab252959d8afc5ca17ca2be56743c324d87ea599a3aa2c8a3c60f08e963a88f16414a48235aa41a1808622595a3f2567648324d87ea599a4821808622595959e321894a32c648324d87ea599a41b8af959e25294298fce0ae1a787458f1d65a12385f959dcd2659d5e8324f893a2ca9e818eac93601b805e59987ea54d62df2f28c4d8b5c0a208180e98afc0828be623b368a23987cc07224e894204ea1f1855c99e85562a33ae8e52070623b2cea2b9873cad22b58c4923fcaa626c88fe29561c32f28c4986ccaba1135bdb2f0851611146e32f085167fd9bda11246df1b886dd853c67e8a8614b489a10b478837e4b25e7f0c79e7d796c7de796a3c583fde7678e4cb704e822223e80c207a406b01a8cb57e3c7827e3608f016a08d40ac5e240a5e2b01b9e2942fc47a42f42832c782813d2c75a3d24f7f01b8f7d254c9e225460e3124a2dd1f1cb261f15c1f12e9c1d82bc5e2838609f198a4197e2c9e288e5c5b2c79c597d6c07a8b557b35ec80217cac07a8505ee31369f597afc1568734beb0558be91f5ca861f55ea36e28ae66e55e7b2a6a1b1746c9de7465e7327e9e711f1c06e1f15e5f31e9f6a72b479f1e7995d358c2c67e09e0533fcd6233f5e2b2c99ee20ef5d6302da015703c08e18a83d1184c6121b3825e4f759db17685e268747db2a187d9452de7a6c94ce32b58ce100fc3aa005803e0528bdd450c01611a435f8bf845e0c6835d44ec9ba295410728081060c0511b3938e39443c32e70350f382ba09d42fc4f22f086aa1114d7b2768d792bedb822be9b7942ec7aa1eb822a2184b072a29e892bec94a6604aef74d89ce75e4023457a0ba008913a7979175008c02244e4adf27399d9008c02282e914245290ba2c08b062b78afa2bb918142eca6221a90ba4438ce685290be43c510f42f9ce644350bb1d390be2989ef275d90ba06b89ea2ac8ff28af90f3309911942fca6230c90a634e9d62853a3f21d3876e7bc81ae8afa1e63fc90f27cd89fe27aa48275d90bd758ca62260898e688cab278a927945bc1ae8af50ab0428861429ca6221a9f868708db63fc89822ac509f)) (q (ReplayFast.packedGroup 6 0x28ac218084e211f893618385a62e08402107841a589964258d94f20ce884e49f894a58c4b8311f93492b0c47e04b96d258895de059840271c456f169856e002847e04b85ca0168ac2181860e18096f257996f60598b228214ac311f812e5b496ba0598eda3a78abf172861e18995de16696d5169c00a11f812e17295a656d8166181860e3b6959656e8e9e818459b2c883c515bc00a11f812e2b08b6e16695a656d95b213c81663178ed23c2856e1078606565459b11f812e172805a405833a169869e2af81661668ee25b18e4a714957a2c3c66e8154abf24f89422e045a71bf843a1728a462908abe3d586f616984f213ba0565624ac329186fe002843a1728a422b08b0e1a786f61698f5613c84ee0ff80c25624b835b4a1665c24b0f11f812e16696d20598ee2392a2e2084a0465414ac31bf800a569859f10e854205786068eb459b24f894219985c5002c00a1aa8a461bf8a4210e858e1bd8abe11f812e172859e566859a13c84ee56d9fca55a4abf11f812e172833a4958f56154a2e21abcf5e1ca459f172847e00286aa04b84e6166c4423b782833d69c11002c47e04b85ca0a086ae002805e16695aa56b862656e8b220f18e963a68ed23c3816656da42656684021399c35166c00a017847e04b839a172824a16681663b68ee23a78f1e0ee83c610784022af8ac22c8859e38686420278b821898b0d2e0d62682a96ed2c3d72282a9641166c00a2c3805e11f812e1728b52017847e04b841e1009636347859a5904b0f002805e0a086ae11f812e1728b0e5b9862616697112c3c00a9098b0d2d4c1767f84b0f017847e04b85ca5bc86265cb859b2c883c605dc1763a943c324f893a7a1400b11f812e0f0859a2c38bc20598eda3b8812e0e685ca24d861e18b95aa5bd805a092800a5ba88b278b400b3218f1e1e88b1e38690122d480092c3c2821ab861e5b9a4265bc459b0f082821ab869e11f812e57b866e1e3859a13c84ee57f9e3e55b459b83c95f636b866e166a05e57f459b2f081663178b563b98f6230d43c30a0847e04b83c257195e6565862601696021a3859a16895fd166c05a1ab95ee1a7847e04b859a1399fba2b18b0e4068b8257d91127a04b83104878e374960e3198b812c3c05a11f812e38f910d2b2c41257d43c30a086ae1a7861e56a868e1879626016847e04b83c2168c59a05943c313996e60e896f27a096ee104878e374935a31996fd0a0c47e04b82820f085a2187862e56a96265bd84e682b9c1611045a357195e656584e618984425808eda3c7a0ad0f0c47e04b85ca0ec805e168824a0f042830a0847e04b85ca0f0805a09285a22b295e63b686263c7a0ae5804acb581956e7f2816657f45a353d996e11343c311f812e17295aa565862601795ba2c883c63a58ed20f0816656d42830a0861e56a428311f812e0168282092805a11f812e17285a22b2844e166c1763b844c718795090f0ced23c5844e11096062b284e616685a2190824a55a9e3e56642833c88177392910d059c4f280240fb03e95ce059807a05d861e85e416703e95ce05d861e05984d6759416703e95ce05d84d659a80fa573817618789b22679bf6218a23a864967256794fa03e95ce05d861e6fd96662058166593842624d894a4e5417705d80fa7b895cd05dc166593965a54d849605d80fa57382820a1c3ca17e428324d89420a082a65969536567833a05d80fa573893618b96720a196666f3884624d80fa573965a56795360ce8176181965618b96720a1966678b888a0168166593849617294fa084817e3908e560b9a3310a1c94a4b14283059964e5969536125817617280fa57389ba26782e20a0959e016833a18196568cc8e5a3919c5255d8302016816659380fa57383a224e894202b804a048910d0a0c17603e862a57341772918a4224f894205d86f21bd866216f41770a0894203e95ce24da22a54d965a24f8942170965605d96621a8959e0ce85d24a4417724f89421709656596816659380fa57381760a0953619b961a0a1807a02394fa567840e0ce85d2493428703ea17a573417705d95360a0c0fa7a795cd05dc0fa573817653e827f01ea17905dc15e24f89421709656596816603e95ce09f961a05d8282023a27e7034283059964e5968496057959e0ce9276493a27e109801282a966909fd65a24f8942170965605d8166593840e09f966a03580fa57389b22678eb65998862205936509fc0fa57389362cd827e347a19a599936a8ea967109fc0fa3ad95cd06fc8126f3416703e95ce132816505dc0fa57385d2175959e18e9671059c0fa5739bf259c816603e9c0e573416703e95ce2918a4224d959e6ef9666252816659a8b3683d9d661319536181965a59586f60ce82824ac871249f416756780fa5739bbe599894a05989ba267830226c899e0598b8a21894fa599881624d82e648d416703e95ce7d780fa13295cd03ec16656781be03e416705d966a2c680fa0f083b2291893a25089ba0198166) (ReplayFast.packedGroup 6 0x3a881267886020058626577845e8f1960106fcb2a2f595fe24d8c0e3658da2583960231881bd15bc05a027849209295fe57d84c7317938906fc94a4ea405b18781be092809e00280fa01684ba4d2405b26c89b611c84966ef95aa5bc96ee2d0856e5ba805a31783da2e1807a7a8950a55f82122ea41bf06f800a03e9c1e1878a4228aa0c506fc00a03e9f762229c1e15b8b6e648824a02789363658d8e131962654295aa5bc96f6084804e88780a63ac8eba3db8e326ed81bd131c00a03e84ba09284964d2424b00280fa13188b6131824a100800a03e85a6579887312f85f9169c24a169840202795fe2908a2a1bf8d26347960e5808daa3188d6e53446af3478da9131c49611c824a103840200280fa24d84c6167959616994ea2af860218995de580884e2ca8bd657c86ae40a8d6a30344c77d784c5092c24a21c893a125861e5894acb085817d24ec87200280fa22dc4ba17e4873092800a03e8a4224d8a2a5718492107841a58d94f221396322f58b2a21c888a8ef8c123498d1e12f8da921cc5ca571959a0168b260f18ea63de9bb63479641092c00a03e824a2db81770ea893e24e81751abc88a2f584be72a424b09286a21a393ad1a8c6a2107841a54446a353a842657d424b00280fa092856f0ea893e24e8bd62d08b09092c24a00280fa24d8b6e15b842618b861e5c896ee125833a12e9bbe49f894a5c5456f092800a03e856e13184960ce862e54684ba24d9bbe49f894a543456f2b4800a0f380f90a0d01e2e6424b00280fa09282822b48b6e56c842653983cf01e839f12e83d90a0c00a03e824a0ea893e24ea046539842656c8b362f58b09092c3aa24f893a565841e56c8b6e05dcbd677a409f0278176565824a100841a5669d62539424b00280fa027859e05d9596124824a55a85ca0ee8ea23a68f5a3c3856e566839e0f3869e1cb9c1256a424b02781765658492167800a03e85ca5769fe67f2869e1cb959a56a84020a04177027800a03e81767f2824a0ea95da7f9872e7a0832e1a89625092c1760ce809e00280fa0ea95da7f99e8216784721a79fca09286a349685a71008ac90f0cd1a18f424b172824a57182830ee82823a8424b7f286ad05dc09e09286fe125833a16986a205d956e55c841a2dea0465384177027859e00280fa7148e423a783aa7a081760f08b7a1abd5c6107963505dc5ca18f8176571866681746a31698496027859e00280fa17286a27148e423918e9e3d69fe257183ce1a787291a8c5ca55b95720ee83ce3a8869e3d68729169c00a03e809e16783aa169840249645a7125956e7148e423859e8257d83cb10488b5092c09e167800a03e824a0f285a612f95e5169c47217284020ee8e9a3c3856e12f957d15bc4fa70b43cb092809e00280fa12f83c90f3cb7a8b98c550f2c3aa5898b7a0f0863e19983f1092c09e00280fa092839e571849217e439f2dea2e67a3424b027859e00280fa0ea824a10084120e7424b0ea824a839839f7a095f5092c5ca2d6824a18086260e7a0ea55b439f15b8b5a8b68eb23a68f1a83895de580a0ae1a79f51092d5e655f84920ee9c6a8b6409f00280fa2f883aa30d860618b861e0f3a42616996ba5bd95aa5bb96260e7824a01684122d6809e55f812613e80aa8b68eb243d8e0d027c05a0ea8be230d96ee24e8936250814a5769fe60f2869e012a0ae02780ae3c884c63de8e32084887206fc0ea06f96e9169c3ce00280fa12586a216986ae0ea8be230d95b22d6841255a81fe13e8f6612e91ba3199f7656f891280445a7125862e0ea8be230d89360ce86ae16984ba49c927e13e894a6ef9585169d58e5c884fa16946a30f3a42600280fa18b860656686a21abc4ba57646a30ce84961a8869e0169642588957282b9c523928f211a8c4ba7d443cf187862e181800a03e83aa2f88c361728a4629089b626e86ee7f983ce1a18e1a1258e1e58b959a5889572016833a1a886ae7144e1f1258a4229186ee3958e1e56984ba1a886464ee4e5756097062e0841287488b5387c33a387957a1a886464a74e1f13d833a01684967148e463928f5a3c4872a70b86a210496cd386d6ba5bd95aa5bb96e655f8e1a58943cf2f883aa24f893a2de8b0a0f39f51386c24a191841222d9bca8d64c3724f893a2d88b362c24b835b995ae71595812b0c33a1ca4abf124849657945a32f28b3a3638c0d05de1ea0f18b225c8400b002860205d459f017805a565456f2c68b125804177167800b00295a615b81765ae833a016847e04b815e085a2e23908f723a795a610e85ca1688abe246888a22c96ca6ed96d674596ce2c583c618b95dd2afc43a1508abe5b39e820e884e28624abf3a785ca2afa1ea5774abf2f2893e24e83a22d08b0a2de962213985a71049249168cbca150893e24e919242884e20f39e822c2918e5b38b7a104962105dc05a11f812e05d8abd15bc00a11f812e15b96d216895a515bc60611f812e15b959657f85a301685a115bc542057843a15b85ca)))) (q (q (q (ReplayFast.packedGroup 6 0x6a998921229af9495daf6623848a6a8524711f84966af523748d9ac6125988148dc47e11e98b513dc4f669f84ea68c44f713984f66b2520384f920286e9b05480dd5211e99d547ec9a690151f70e0837648e51bb46e9a5e123849661651bb62d99fe1249b0546bc03a83e40f32a680f1443d10e5a195421229651443d10e597849654e510f11f847a55350fb00d801a06950f713e9a2542ac9368f450a31069b1d0acd1f649183764bb40432ba8d0a849401f00780420ac502b00a80120ac50171ee88953f6cdfe7cd4f7b117a2fe05483553d9ca8a6fd9eba91c4f6311d84926204f5f6759aaa12198993d5cbca7204f4f0059f493c8d85a675847e66e407701d82a13c7e4027f283613c6cb2a8f34f17499926a37d926d3c3caea70c4f0b40c8c753b9ccee06f8de13b7ddfe1c5a3653abd3127fa9259356ca3628c866e3564e5b1f88971395cd5e1be4e477cb83d1387d1b243c89c626a90a9118c4662fa84620c98a551d7e3821d787521da93251d7c75e4c84e1b6e49cb9383e33e0e0a149373c78279f4d6f05281e9356c6661be4d572c684226e14d372f085161124c370049c092eacad28334b9b105851623446e304b840612186e12d9e1f64ca4abf2aa8aa631448f332e8c99234c04e3ab481b8a593fd1e7c6921e241e327d89d102fc0be078424b38082491d5df120aa462716483c1167c01277443c31d483e676543130bd8241092e3627b241bf1e7824a2af8d563518d5e1d086262e681be0c4864216e8dce1c585926ca87521908d5e2949c768e0431306f8dce189879e1a48a52515837271d932106fcb9a1898d4635787421e7824a2af871606f869251583120dc93210c4d1261a4912a2818cee3558d5a3518d362908a322aa82c6274945a8a48d7a5148ac22c28b6a1ff9b665118b964db41bf2e686262818cee3518d5e1d0879e0928abe1c58d563568a422aa864216485ba0c482c61d583c23759b321679a5606f94011d5ca0633b82c61649b3a1908a523809c763568d5e2908aaa375859e2d943131e7824a2af87163578d5619085ba35187422e685925af9b3a5ad830e2a08a4a34d8baa0dc87567b091b2457915a75f8dd63d48f466cc8e8e3f6906a0c481ae23494aa245891224294c6523949a1fb8806316881a23c9d412eacd5e35585ba6ce933a380933d027c09e5eb4b9b1898a063518d5e1d0879e0928abe1c58d563568a522908aaa8aca33a0b19e1a71da3423ef835616e9412375846e4d89f0a4f883e66899a7208b84f268d48f333b8d3628c94b627d88f237c8d7d2e0c27a09b92212d9d4564ff85926cc81be6954b530b1a3424804abf3578abe51e4ac327d88f12afcd5e505879e2af8d5e0dc94752afcd5e2af947523cc8f23338d312afc24a1e787220928e021e783860e08d463578a522908aaa1d093264739212786a3420b19c7628194424dc9f0a3739a7a0f993e91e7c79e47c8ac24b38abe1e791f24a5824a35792ae1c28d461d086924a885926ce8b2f38092c92afc79e47c92960928d5e4ab8d461d08a523738ac21a48abd2b0cd5e355869216e4abf4a89ec271d924122de17a8eb479f0b8862729490f2786869915dcb662ee427709d92c5092c24a35192d1092c79e2af82c6294824a1898d46357947e1c187422af88b63558d5a34da44216e945e1649b322b0874e6e985765014ac32af83c21e74abf35194ca351893b0dc934123ccb322cb9d251e7c79e351922d22dc79e3758d46294922e22d9c764d048b7351884f0dc94c91e7c38235194c9189cd4650d461f2949e1a169c69243c459f6ee879d15dc1be3d3409f0279a6d141dd9e0c044bf23c880d0f0ca5271d43bb144852269c424b373835906fc52e14599068c19aad05dd7da1059af9027c422665405b250a39d002c4be15d805a00280fa027861e0f0409f172824a016859e06f81760ee8ea63928ea23d6800a03e809e2e096e664a869e704409f172824a016859e06f81760ee8ea23d6809e00280fa189850214195b65bc958a0ce85a5189c09e26d8a4237b8626092884e1908a4626ea0560d9930d213c68e4d3462718985ca092805a16781be05d83ba3a68f0e027884e58f96361419cb5213c4f60929351189cd2615d461f24f89421b68662171457712f85ca092805a16781be05d800a03e861e172824a016859e06f81760ee8e9a3c3809e189857656d4627172824a016859e06f81760ee8e9a3c38ea23d6809e189869e2b096f215dcc6215d462700280fa2f5846e048805a16785ca09281be2d48175187c3ba3a98e4a3a88f5a5bf95be0ce9c5256485a71ca856f1a7992912fc24a06f800a15b80f905dc05a02795fe05d95f63179596092800a03e85a612f95e60ce9265169c1be092934905dc05a027959606f824a00280fa05d8b6e571856e579833a57f84fe492456f12f934906fc05a167824a027800a03e84721248abe56595fe15b85a606f95f1169c1762db95c624d884e53a821288780a63ac8eba3c68e32) (ReplayFast.packedGroup 6 0x2a28cf627d8cc61b589d27c494760c593fe712824e52696765be94a9093dfa23ad8fb2167938633189f633d8a8a457a28a244824e0b794aa2038d2630c8b765e546d71cd831e3548aae24d8a8a27d8fb27e88cc61b589667c49f160248c0634482d21bd9e6e71393955add6da3ee9cfa75c93fd59ce10a5984e233888c2a30993f5388d4ae30c9401284deaa51b47cb59894ca50b933a5338d3a1f294b6284949a388967251582da33d9ce671393fe51d94aa59dc98a5314e23284949a50b94ca5338d3a1f294b627d8936523967251582da73993fe51d87421d88e2252a896a38294c630aa1c26da56734ff876e36e908e752966f90d9385284ca120df891a4784a1353394c6382942e5328d3a1f294b627d89362ab948e0df91e228494560b68cf673989d24ff874230aa4526da4a1353194ce2448a1252a566b24494a9284c9ee3398a11599dcfa41991c1284cc261fc8a11598d2264ce96520b194ce50b9eda51d93fe1db94c630a90664249db666781ae597d386596c5568ba41b330c81b276156577b691c9594c692515564f32a8a82734564309c996558fc2da1e18d0682456373179a1958cdaee17699d50a4c292041562f00881d65ec56235f681f663e4ddb7e0a20d065c1a22a181951ecdc1a0a29c611ebcaae1eb87b2008a122075890a3768361581cd3a8db449f05a849d566c47e1ae55733b68449525ca7629f949535bcd4235b551708b9ed52b7c9ba2b754eb3579571355c05235548f333a88f145ec4ca6fc495329d8951437cb1a838429727e82951fdc08a70f47a71e987f5432caaa8cd505f37f90c9403c2fa90848ef2a988ed396cb2a8dd4d6f1d690dd359c5ca5b04a7327991791f2c9e229c463773186361f2487b0c9887a75b4d0b07f97712b6cfca31347db0a787d92b0dc7e141496b2a98d0a894482f23d89d1141c2c63ef85051eac7ae1ec94e91bcc69628185ba865a3126f08ada042a266396457720b85751b9dfa21ea8fb23318a8a27d89362aa8cee4f39e3a3518e062b08d3236a8bca44286e623c8b0a88d82ee20b9d151b9c6be6f042df24d82de41742970a587d90c8c6e60c886f1093ccc61f5824d241cc325e548ff0c78aae23f424f093959923fccf623f40c7031890635b46ef25a8d666ec9d4689446eb1f489710a3ccf627d89360a341572c181551b5c9f624d8d522a28cc62959f161bb86fa1ba87361b541570c789362ab8d5205588c27e84e2330ca45e7ed49673318a8a24d8aae0c78d525818daa1cd9be225948870b18fbe2ab831e35495b28d08a563888885055cd520c7873254581550a3dc4a1a141572ab8a8a0c789363548a563ec9fa202489f61cc828e79b9be28819d46403804a055860a49c561b1f38971093cd4e3ec8cc627d89367c4a2360939db27519eae34c56072ab831e354a3ed580dc7a1a653df4f79f1557ccbf65f84a9b2a69e4957bca460d955cf30ca1e5571c9ae2738d3123fd3d223f89d156cc1d68dc55af2749bba8b0559f0f99a91566ca8e301873e36a55933009fed563cd0269e558b11980160f6558748d9b05560d7ce2fc9d8955ed8fa74e9a992f6ddd61e089ce2f655776339946144993555cc7820c786f932fccbe46c556f00a82c2799556b33b9dd643c554f09ea3e92bdcaea2bd55437509e3554ec3e6907993554dca460d5551b34c8b8a10a550f27f8d31542dc9215f99452bdcaf63134c7b2e58c79240ca92240550730b9a8153ede6a0778049262c86a29f8c2a2a7830e75c8d4226254f71e09ef153ccefa52d50874548c2e53c48df31d903240d8fa241b908623754f379e9069262d08a4248f8e3eb8989539ccee530df9e7a654bf339a4614eee13224946ef2928a4e1bb51872428a2e2928da93c0c16a226499384b9d7114ec53a1a494e514ecefa539853a264a24251482c61a794ba17e838647793fa3de854e3c0843e1a785ca164873e8bc9a9a16d822e8d14f031a59429264c53a5399496514830e301899252f8d3e4fe869650a86264e04efb0dc9335388cafe01249931c594bd14ed2c614e9471239cdfe419453b52594e20dc853a739933514ec53a29a94524fe933677294be4ee94c21db8dba423909675290024e083e67708ab114ed4524fe933677694c230185fa4618ce61dba3724e081ae07583e615194a630c853a3c08efa76d8e2275290924098dc62648a1623954eb2428021063c18606354e70e09221379cde68d354e348883824b153bb52f8e0252e53977af86dd384cd3a33982be1dc9cf2422908e41b9d4a35d9ee635f4a137838a12384482327b80de20848ff03189b229588fe8e5536b2ab85be16da272325a3e12e0d84a138934909dcb8209d91f14d9d41650d87164a5535b60399fe1089b654d3d2ba0e092154c3c2da1a650fb43e9f3d4bbca361bd52b36c99a1e10698254a7c9367c0a23132fc2fe32f45e356595de17896014a4e0564eb824149fc01200981a549ddac214298f149ccd521bd415b28b8a360565267)) (q (ReplayFast.packedGroup 6 0x3069b69649d9fe6c18b2a1fd8c127879b5a2f59b6a2c99ac6480a08a7f556eb19b9b513aacb1a10680523a98eaa38c8fe28b5a0066459ed66da486f67f9b062ca886e11c96e921bc7f66d68b2624b881210680520579fd23df9e2a3a58ea62979cae3b48e323fda2d63e599162269ed621b9b6a05995ca6b1592319e89d1641c85a5be58cf903811220d8856904581301c823682f56bf67f980e5bf97024d6840669e892624b8b6e34b8ade1fe96bd5f8d9fe62d980e0138b3e5ec96b62108b1a6d957b367f84868289ac52d5ce3205b800603a42836b1812e5ec991608a9ed66da8c5e2d581660a08ed95ecc12e0189c523908e3a3858ed20f2816669e9d626da57732d084ca836572f437841e3a98eaa3928fe2714a0066459b6a08a9ed51a0d6fe5c080ae1a0840a69e9b8a0fb86766ee46832f096fe5c083be3a59bee3b498121129a7a1479b8a8159b521a09bb95c8d516758991669e840a3f98e960ef5717018a3921ef501f109901e38ba00603aa2d66da80a66459fca69e571304b9fba1129a7a13b97115b4d8b66c1821201899fe46e841a0efa0d23a9800680a56b759896d26d98d565ad8ea55b4d6625bf97022caa0a26b196d205b8e423a79fd21019a7a2db8ade34588515b4c1f207d892664588fa4f196d15c4d3c6645570b04983ca02aa2a15c1d9fe2c980620ef90de0f184026d99a7a82086663479d4d5b2d8b60189b0667f91ba5b28ea63929c527e999155b2c3be43784025b29b65408cb6241d4573109821215c9ac62f588162c5a00640690223a68e32437a2f667f991612e9b955bec23e24b566304b81265989ac55bccb3e784509b2cf8b2a42656eb3048bd648056e707e99154c1d30662d56d74f19a795b4db6a1b8c6e269e56cf60399fe4d684065b2cb2a75a9a795b1c40a6d956c32db8ade5afcd1627456b7392820e05b567704981f605b567351593fe0f99385598dfce645555723e9555597d38653185564ff564f52694b61ee948d53ed1e253185664e154c353387725155307083980d41ed28241e92ad4bac07285b528f11c858946ad2ae4b5875a4a851974ab92821d492a1426e3226d94f6788f8f6541ec43e17e4f674c1928e30b92e93bbc48662d4e7b727846d36dd2824ab87624b548c333ba31a530489f3e887d71fb92791b5ca7a89d426f46a8c2a465424f6f58165065d42e09381b209b889e065426f50b890606c81960b8824e11c826e0aa89362a29fa233189f66fd80927c5a2c65788d822cf86d509bc24e06581b209b84727d087d51b5c8c21b5490750b824e06581b2382889f09b997211c93860ed880f70399fd1f5c80e649454b10399a506cc1960b8824e11c873e06c81df73990f106cdc66065d4ce093922650b819652681b2152933a0c281de52d827a7ce8e7239e9cfa73a96da523869251587723398dc224589051bbc3b615784a1077d49a0c281de5328fb20999f3a39c8e7e73e8f9a5949fa21ed816a29f9cf2285889d152d42e4e186925158ce67b6947675d95b236da371077c16a34ea36e41e8eee4e183b612885464ff41b346c824e11c8196068949a05a942e48994ce1bb94b606c873e1f5a1928a741b30b191e205a847275d9ce6667874e4ff94561528ce606c94aa077938615e83ee0f9985d1bbc6ee48982c64788196526915e45694ce093847227e8a8a3d987d60c79c760d5a12a739874e4ff945633981b252a94fa36fc28a3ec47d711c81a2526816a50b873e59846ef093847206581a2526816a1d28e0a62d419709394ce065933a1bb891a523891253194aa3098dbe40c93861578c791bbd1b2065c6ee50b9226533824e0b181961f5869251593863399eda51d9d7666795b236dc74e4ff81ae52a85460f98c3276f8dc11f5d42e52d91e2058827a2a3847253185621f58db651d830e35b965136dcaae35485825a0988672c994d1f5d4c60b1873e75d9ce6667874e4ff945606b8c2a419909276d965d065d2260b186ee50b915e45694ce0a581963ef8fb21a4828a515804a7b6a3420c79475065d2260a5824e11c89fa1bb82c6478819605887d6259873e62d47d7478816211c94c61588d9616098851bbd42e48994ce53286ee4ce87d652d964e41a9cfa76396511f5c24e11c874a50b92260a587d60f88e0a42646ef53394ca34e942e1bb94b67a4964e26089de41a948e73e8db6243890752a8c2653146ef48982c62ab824e11c874a50b915e45694ce24d89fa2a1967224687d61a4938639194560ed9eda67f94763498d1a344831e1bb999e74c89d28b493fe52a9bea0bd890559cd2260a589fa0b1824e11c874a50b91e205887d60f88196598c80e61441972ab8196795a3d5426d9fe203c3b64e147cb1a493211b5dbe2304424f093836a0939226533869253194564e193fe0b7cce6419909a771424f50b85fa1f296620b8933a53396721a6824e52d8c065269ce651d82de52a86d6245948d1b5c26e5ad94c50b7d6764ff424f0b8869a0b68aae5338936) (ReplayFast.packedGroup 6 0x15c8b4201e8a5e15c817e00088be62d88b26d680626c1888a0939b6a0679b662c583ce6b1812e05e971639088123859d6269e83ca645822a7a543cf05f85720e7cb420f3424f15c8b4205f807a00088be62d88b26d680626c1888a093839e6b1424f04b824e05e457300088be46e98b622c9b5a018817e6c1888a5c18ea63928ac909bc1fe7ef419f216902105fdb06603819e09b817d0a0c04e049a2f686f817109bc472000888a22c88be6d698b648d805608482826da95da645812605c8e423dca2ae09b9b650a0cbd600088be62d821222c9b5a01588ba22285726d99d2a0a09a7a8878eb238f8172048845e35486ad0a0cbd674a8b6e759a2e6778845d05fc19e603817e6c1426f2d88bca74581ab2438c4d05fc00222288b222f9b5a62d8056084817e3908e3a3928e163dc8ed23c4a2ae6d9826e69e80a6103a21e6da81aa6b197121398ac60fa426f22f98b622c9b5a0e8888a2db9d12204890e1ef80222ae8b1e5c49b6e6b18bd63349f6d06ac2122d8955664581aa69e840e2e841ab2d88b364f6890e2ee419f6039b06000888a67f805210688be62d91ba084817e3908e9e4378b567f44003000819e5dc99fe000819e09b98b615092ca08f96fa24988360a08c1606a91a646484866b19fce8288b3a33691de72b8ffe40f8c76307918506ac19e67f800209b98b606a84866b19fce5b941ab0a0800206796fa2119b5a21588366419b6608f892609b98b659881aa54596e506acc166da8682242887e28b8a4a06a8c111a0dfce1a09ac50a0c00206796fa2119b5a6419b66215826e62d805e598847212b9ac65c89b6a1a099166e88ee2392a04109bc4d208c81a1067c002067807a2d083da21b8812000819e3b59b5a1fd98b609b9b662c59b0611c84ba0a0486f000819e01e8b420f6800206787f662d826e6d9807a6c184ba6b1891e24b88ce07c822a64584ee5c29a7a7d6869689f47f71368236068426f067800283784da62d9f7a6d6806290e885a07c886d067d9fe6c180024b2819e62d91ba017826e204885a6d98b1a5cb426f4b28002067a40a5b29b59000c0021fd9ee262d8b421329e1e6da980e8589f762ea8c126b18bce2e99b662718812306826e07c8b9a69e83da00483f5306de2e7609bf509bc0021fd8b421329e1e271a1622ea8ba66da9e2626a97ce306826e4694c1b1fd9ee24c149c700087f62d084ca8588baa2e99b663048bd27dd9ac67b898b67879b6a60396fe5c09bd2247892e8c881f208b8b9a2429a7a26989c6657868e7d04ba735a907675983da6ef88121728cca0239b5a6db806a65c47f760399fe014800213898b61fd88125f89b5a2c996b611c84865ec9ec66b18b3a2ca9fce6db9b664d699168bd8e2a38d8e9a3f8a3528d585ca75399722e993d61998b5a69e47f700084e262d966260399fe014892e5b381f208b991602887f66d98b121219ac6828909a4974b13014a03235547f724b822e645891e23381f213898b65988b2a75aa0a269e9ac61448486070911a05b44e308e84d206840036039b061fd98b6084804e1388c1a2048eaa6d984267dd9ac6561812e05b8e4238b901e0008b162c482e66d69b6e25899713aac81262d9b064b28b8a2109f766d69ac6561812e05b8e4238e8f723b497120598bbe2ae9b6a1f08b6272b8ffe40f8c6a46989163134c1b6039b061fd98b6084804e1388b426f49b5a21b9b668c88b164078e423069e1e6da85733178571306c47212e816e04b9ac521bd8b66c19f766b1958604b816e38e8ed20599d166da47f77b884e3603886e1fd84e12d5db662c88d1e6db47f720481f26c199fe10680521fd98b646e96d26d688426d98b1a437901e3a98e422d547f76c199fe106805208899168b58e2a38d8e9a3f887f66d98b1a355a00611c8c1a48047f76c199fe10687f66499b5a11c83bd138c86e07c980e6c199fe10680523aa98b646e84e26d990de3a98e4a38c816e00180e203aa3220b98b3e41c9971138c86e3aa91ba62d980e6c199fe10680522478f7e7f083be2c89b5a6dba19e4d284e22f58cc68ef4f7f07c92ca3a98e4a38c967605b991600181d647d80e13aac1f26039b0667f841a5bc82226d699160288eaa6d9a32264b84728344eab02896f26d69b0667f841a649891e11c84c223383be6b18e9604c84ee832486f6039b0667f841a21b98b6084918d21bd80e4b281a211c892e20499fe6c1886e6d98eaa3554c3b2109bd1297c4720f649231399a79067d9fe6c18072057823690e9b661078c3a851819e6b19202048813a24899166da84ee787892e2cf88122974c3b08da43a6d9841e05784721309ac62489b6a7b5892e645881221184ee04c8a5f6d69ea63df9e2a3a58a5e72b8ed23fd844a3e58bc6226492390e9b662c6841e2488812211a0066d6901a3a69ea5248c4f290e9b66317841e248a40a2339b5a30ea1e27a9594f38b80e5651df6a7cd592f67f8b1a60380a26c1841a0149b5a8c8a2d68348e364808fe28018c1b))) (q (q (ReplayFast.packedGroup 6 0x132857d316dafe3169af90efc3be5a050e33188c666d742a305d82a25eb509b60e98a625298b12d5c86e2d5847e68984fe6b042832fb8bfa6e79d460a08b8541cccba70e48c322f88c1138c8be13850234088cfe78e8e15408c3ba8eb817a15c9812407c0ae406c3c63a6486f68e9a9a1459afd15cc57268e9f626be417b21b817a68e43bb32d83b9401cbfe5604fef7359d590eec3ba3a6d4022069e3a3a64ba72e998e519ece0247a451b2dba0ee2b7867906ec36a06e43472de83f600c80127f283a690999166d48bde14683464c6467b34b867937acdea83b426b09a957905fc17e66f97da1089af937acb6e4d780ce37a4cdb2de8cda7304db314c8db13f9dce611b43cf2b48ad60f383f53f8dfde91b485f3418d0107fc1fe2174fdf3f99c2112dc14212d99691b7ca561b781523154f7f0e0922920ec3824624413204892d02edc8685240b302c80b90f1c3c690c41133458d2e903883a044417705d84121039801098c262767486f05e886e66f4edb8199101149c5266184db336c940d0d4c35243c4ed70dc933d30ec09630e9e2e6f489f291b4eb34388eab0d590f13a9d4023a6d40a37f93fd39ec23e0274e4f4ff83864704e371a590f133fccfe4e24e174e2938637f939137ac0ca7264cff4e18e024e34cdb2dea05e0fd802672f8c55334ccee2b2467b19e95ad306c92e2eca3292e8ccfe1a6450f1438ba12e9d90e10298dd149d85210298a9143c526639850e63c4527149851a6894ba36429a661449ab52e7db5e6af85226434b5762b986214598712cbca061a6445b67d98de14c99e900bcfee0fb83f2116a2b62b4802d2aecb5a2c68b9e7be9fc1027caba0274acb377a2b68b34abb2ae840a105978d2b1d7c260185225da4abb67c98021019a6d078c93607849a72ae89a669c850e6b04abb6ad9b4e1459a65271e42a2aaa15e37a89aa86149a714a851e68943bb0ee9a72689852263943bb26983ba1459911269dac214b98f121ee05e68e486f10197d9217d62262148574b392ca1fdcdfe4b547c74b38b2e4b447a31818c991a0c026005811515edebe4e58e79154d2824968552468457315c840210499f115cd9961079a6d12ad4fa8a584aa155855a46d44ab4e28552479444b2baa3c1106caae8ff43cf00984650f1c3c663c84e663943c713b90f50efc00a552439b69d9a6a252993d07fc39a5d481fe5da439b081821260b4113044811a281a38d0e4d2ca4b48dfa4b542a3109840e69b42832698d3109ad27613c84ee644424f6af84f26d7424768e9f626be96825a1824d06ac0b601c8236633417f05f978e10999f105fc41e106980105ee46a10684025eb400f20487e1000c00222c8002222817e003817a13297726038b422f28c0e06a9b667b898b65989b5a8c88b160839fd906acb622e9417b003800267f817a035980e7589a7a1029b662169d15035cbca035935a5b38b6206a417b67f800e05f800222296fe5c088b222f88ba6d698b605c9ac6121868266a83bd05ccbca12b8fea1188d52357a1ce30340372048bb9003c0366d9817e003977213280022229ee26ef98b66d6a3225988b167f681f215e403705f800e2d084ca6da80022229d660f69bbe0239b5a65c87a200d9ac60e68bc205c9a7a2d7917a1819b6e6ce8b1e15c4173003817e1328b420f68012759868e82a40ab6538e4100dc00e05f84ca2d083da0058002707845e2a38d5245e8da9003d9fe003800205e803667f83ce05f9fce64595ca62d93a26d98002222980e4d681f60a088b28c8403700399fe000817a000817e67f83ce003803669e9b6a2229fce64580aa14b824662d966201781fa05c8e4238e8e163939ffa0708406233980e08f885a24a424722f800100dcb2a75a890e008803605edac612188be62d40372db83a62ca8bd64019d2a80ba0ee7358cfd003d9fe000888a0039b662c680366b1817a69e840a22f98b61a099aa7f0417b6da8bc205f800222288be62d96621a08e3a3b49ba2112991614796ea815403767f800e6d98b1a0f39b6a05f80027f3991600d9a7a1029ffa3ac8e9a0ef9fc26d688c662d403767f9b662c6800222296fe5c095ca74098b6009801600d8122017817a3908e9e6e1a1ea4d685ca0fd83ee2df866619d95ae8c982fe0a8400f67f83ce6da817e000888a0039ac62f0934a0919a7a8ee8406603826a62d96628e8868109ac23216242472ca9b6a000888a4f19d6a64588126e88eda3b88f72392868262d88c66d6806e2c987bd003c17e67f80022229fce64587f64e99a7a02a84aa62d9662017817a390800e22c9b59003cf723a783921e88b261f1800e0f18946091826a172a36a65c47f700099fe0f3817e2f59d2a2a383aa2ca9702603934a10196ce69e890e4018b6e008887a74043cf6da817e000888a11c84d212b98b66b196622f086823908e3a3a78ed21129ba28ee99164f19b6635583ce60346830179c5d15cdbb63218fdd0f3c226161424f217885a604811a345a38d05fc17e) (ReplayFast.packedGroup 6 0x939a9a6bc851e6bf424f109824d091c4ba91e407b2f29ca100bc07a161802d07fc4d2162411319d992102fc69205d407b044803200b807a80e857e3a6819e12b84ca02f8cfe19ba0f24eb8b9e1088ac501ec02e04487aa00c9b36385857e3a684ae1328c062fc807a2e780be108823e2b1407b83b866601e40bf67d98de14899ad00bc11200c8e9a09a80be2718cd219b802d067c85e5f340bf0448e9a09a813a2f587aa00c83a66cd8e1602f8b6e2caa0ee8129db219988f105dc0b6281a38904ecbd612e8b4256240bf0e6817e4eb866e11680be63e841e643407b0e98b6e2ca807a304411300c8b7a2f28c4a8178d06909861e37840bf02f9afe36c9af102fc50a1409b4d01edd4673589a500cc13a00c858602f403304e858601e813a00c88c20449d162f2807a2d8813a19e9fc621681fd04ec19e02f807a33f857e1328e7902fc03201e8cee33f857205d9c1e12a80ae0f1881901ec07a7b8811213883ba02f857280382a102fc3ba00c807a13893ce33b8d462aa81122f28b627458c4e1fe824604e80bd091d5ca7b882a20f1817a8c582450eec07a1389ee2067857208882a357283c64d4419f09b811101ec07a161807a08b807a15f84ca044823e09b809e43f807a00c857e132823e044826e0278bfe3018bca0678c4224782a227fa31e3278cc61ed925a52593824de93864df894e21a9d0d067c07a15f84ca08f811209b809e2ff8c0611c8bca313819e24589ae28189f60eea0662c08fee28d8ea909bcbca215407b01e8032044826e7b5811200c826e33b807a0f7a31a7e743df044803209b807a78788a20f7803233b81122f289268c68c420678d3233286ad0f7c11200c826e787807a90e81fe47083c612e817a46d407b00c81122f28cee09b807a23e822a313891e2b48b6227f852605d8a268c78cc62e09c0a7f99dd657e426f3518aaa2f28a8e3018daa3329f42118407b044803233b807a7878b427e7a3ae2818a4901ec11200c8b564f38cee3518aaa2f284722ff88a209b807a313891e0a88d9e3328a2615e86ae2e0407b04480322d5847209b8bfe2288c4223a8916090807a9029fa22288bfe11c80324f38d462aa81122f284ba1b785720ee8d9e067a06633e8a061a0a2a901ec03235181122f2a3ae0f1807a50083de819860623c426f589957e5a0954a5bb8c6609b4b578169d1519ed1e619e91e102fc0be3478d2e8f28da92aec36243c44638eb8a8e30185fa1248461292df5237990f128bcaaa37586dd289c9fe30e9f2a8c748572d88c4e2459d15149ccee54343db09685b50d4d4c24ce40bb0d480b90eed39e4ea939a86787ba0ee403300c85260449b3638583da289817602b8855289cbca2d888fa31143db3858f5615c40333858032149857205d8b4201e83da12e83c63a949a776c8c9a6e642a3008891e751950d00cc0320448bca2d89d162458c45067c2a234c8cba3b69cd500cc5260448bca6cd8e16067857205d83a22d0807a1ab83da3018cca1a5a31a34c810e00c9d45067c86e14981122699ee206781fd269c1122f28b623119d162438e16149a43a05e452726985261618226385857e132809d149c9a643d8a26385858a21b84d21328525269cf5604445272e981fa14946af15c817601e83dd0eed8a669a99ee2ae9b550a0cdfa45a41130a0a42a2aa81120ee84ba7dd9c1e136ca8e0e743bb0a081120ee992a3579e350eec7aa13682820448bd60ea83ba33f857205e8cee78d8bb68ad81be11b86961a043bb78e82810e7cbd60ee8fe90a0c6ae0a0811238585720e781750a0db36269811212b86ae41c8282289ce7a38542830ea9fce1ea9f7645e8281269c11212b858921bcefe47846af04486ae21b9c1e2a39c1e12e8b2a2f59f6e0f69de2450486f1ab9f7604446af28989a66cd886e3018b2a216891e08a8bba2da890a28b8a4a1ab4a272699b3621b8c0690e486f2698b2a04485fa21b8bb23858a2658a95ca1248b5628182f27ab4b571a09d01289d3a2269449357996821249549269c4da05e8e1521bdb362f583aa30490724609b9d136c11212b857d0eecd52118439b4388c590a8ccea3b69d45044d0220ee839a0a8901a6cd901e136822a04444db33b84ab01e8fe1044e42a2aa807a04443530e2a1490a8c39a0ee90222d0901a6cd82a290a8cee78d9e9a12a84da6cd8aaa34b81be1a5891a2ee83527ab44ab0e683ba12a44db05d8cfd12ace9a12a886d0e6c3ba408839a136901a407885701e8b420e883da85e9fde2fc869691ba16e04590ba75144db0e69e3a0ee817638542a32698e9905dc1760a89a390e6c3ba4068a2608a9e3a3858b56301902213683ba2d0a19a3478fb278b839a8a694b50e6dde6426839a103977a0cb8855289c3ba4069022289807a8c0869685b4a272d58bf230190222d0a19a3478d163ec9e2e3068aea24f8d4a2ee88f236a8606289885219a869a0b191b1306c3a24408c1a81951030e891663068b092d5c5fa0ee90227b88b563a650f7)) (q (ReplayFast.packedGroup 4 0x13f935100cc02e6c1980e64580320159b66109938a3179b6a3369ac613b9351015cb2a00c8b6e2ee89fe00b96fe5c088325b0403300b980e64580a26c19a7a10384fa4e280326d983ca3178b5a3ae9b6a0778e3211c819e22f9ee278799fe2cf80528c880e900cc02e6039b0669e840e64580320159d1505dcbca2d89fc500cc02e6c199166da850a2ca980e08180a25c096fe69e9ffa2d78eba0778e32394847205d80322f59d2a1368c1100cc02e6b1803204c88be06e41f72f584ae0f3a0a21368c0d079c1f613898b5038c41603841c300b980e07d841602983962348eba204a32239488b206ec1c2233891d038c02e00084e262d804e07d966214b80a67fd8eba38c8e5206e80e1077dc260fa419f11c980e62d91ba8bd9bbe8c8405720484fa081840e00b884205d9b5a3898e2a38c80566fb8f6e3c4a2da15a8ab611c87be2229d2105dc812210a2d60159b5900cc4fa6b192363f7402f00b8cb600c802e06781e681581761a4a3ae0779929079db8a2df80c24d784a905dc21e4ba869208792ea0e9a1f20798175067c19e00c802e7f29b362c389c5067c03200b9fca06780c24d7824605f8e15091c03200b9fca06780c24d782462c38e163a697c6) (ReplayFast.packedGroup 3 0xb80d66d980325c096fe0159a7a07d83466b140d700b980e00c991603a80d66da84e262d857e2ca802e5c096fe12b84ca6b18dea1b899fd035c03200b980e09b858a46d84ca03596bd03ac02e079405700b991600c80025c096fe13898b659881c21449ac67c684ae05c85fa16088ba05aa0a2871949a2cfa1ce24583728c88bda4ca403300b980e6c1821a00b9b0660380320159a7a7f29b6a03a9b6610984c503ac02e00c96d6015c03200b9b066038002103938a4e180566d98c5e6da88fa31483724d49312139a3de64a9ac5015c02e6039b06103803200b9b0605d9b6a))))) (ReplayFast.packedGroup 2 0x35d63e0b687863c74057576860253a40335db9762102975d000c03232d802e603803264597025bf80d66d980566da80e269e81f66b1852200b803200084e262d832e65c80ea17e848620340eb00c802e132935a4d44057))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,34409091132),(2,14524141822477),(3,15695472822345),(7,28501427861),(8,105667),(11,34409087548),(12,2142818482716334627848),(13,31333140553),(15,25546276491),(16,2134028233123330337938),(17,4477020381945421),(21,2356271973362939543183),(22,28368791731),(26,4370911999584277),(29,12389946041481),(30,66707111),(38,15146926041733),(39,4185966545633048617),(42,4848408125258337284),(44,8670640303837831),(46,39919633),(47,15283953414793),(49,16450709168271),(52,6977933679333511),(53,17548881783455),(59,605635974511324186832409),(60,14680278366460442),(62,55399466),(65,13833189533829),(68,7825802248416935),(70,26883465353),(71,4439367835581750919),(78,87717),(85,17414665104031),(86,15209858668683),(89,10492577332614666),(94,3392910798750775337),(95,4185967232827815977),(96,3500891359399975558),(99,3699788614818142854),(101,8949217221441565),(102,14039614823044),(104,27425579149),(106,15283953408649),(108,4582319454444091421),(111,66975412),(118,3735817413582200452),(120,16934843550870),(127,46473357),(128,6202088480580111),(146,2255782325351905339),(152,917783781660757141558409),(157,28494031381),(159,47270537),(160,17339219508833),(161,24336730668),(163,7825593401697430),(164,13836948417669),(165,28642194053),(170,28501422229),(171,4439367419224727175),(172,14589775357980),(173,1182883855496568156222),(179,25684423319),(183,2310319197164163615),(196,6202983604100236),(200,2310209191628093614250),(210,10066995192540174),(212,17479216185407),(213,21381065870),(214,25543128214),(215,13081710253727),(216,25543126158),(217,13078081645710),(228,34157429276),(231,8916931445348523),(239,3807665209339877436),(240,1126334332071099257370),(244,24204364420),(245,30648916133),(246,12806297577111),(248,15692245060228),(251,47795846),(252,60386471),(253,60378758),(254,52260007),(255,30917873286),(260,53551177),(262,1163698193149439382459524),(272,10488934797694474),(273,10492234943715371),(274,2365731541669761886388),(275,10492234943190538),(276,5372203513187933706),(279,25009673866),(281,31452124810),(282,16105367230090),(283,31455794826),(292,3807664864129742893),(295,5407032879118308381),(301,22994559117),(303,16454877548166),(312,90765),(317,4618382753749033519),(321,1995748864086720455825),(323,3429362083382720559),(326,31331034279),(329,17626475647177),(334,14581570246685),(338,2364179410627099641865),(340,37773852),(347,44899899),(349,2273154913239781682308),(358,10281883819592196),(359,24199113351),(360,34558303916),(361,93854),(362,4223477350927264418),(365,12806297577106),(366,16655125670067),(367,16654588274322),(368,16655125145234),(369,16655125669522),(376,4402949392941738532),(379,8597929985124405),(382,88108),(388,32932980379),(390,32931145365),(393,1126334332071501910554),(397,14664815966901),(398,64309909),(403,21311373730854),(404,14179207298191),(424,8177296181584425),(437,13378874565237308),(441,17557479582900),(442,8599858837792901),(443,5408299517184594444),(444,3843623706738107012),(469,4403268665779235474),(471,25012288575),(487,25684425881),(488,8813030826404517),(489,539329260602073164825610),(491,8986884503841937),(492,1007721549206760875955332),(496,11406619797654020),(497,66126364),(498,21246536734),(501,22979043434061),(502,14872049183365),(503,15696548434117),(504,15695473642116),(505,15696547383940),(506,55675533),(509,17472090849820),(520,11548249968366105),(521,1876493417822042649),(523,4439367835583327375),(526,10464713259536),(530,8174891275718697),(531,33855389213),(532,8671397023421078),(539,34129117712),(540,49632812),(542,4312068436301733926),(543,16386830994574),(544,4511425704499164299),(545,313731750881862328265608864388),(548,6857161458027104316),(549,44580505612),(551,28407882096205),(554,66164421),(555,4006599300421613197),(557,6627055125469316),(565,22967089927238),(566,22962928652814),(567,605617870815566746378254),(568,22967089925134),(569,13449172703538735),(571,4511354648153374351),(572,34022745778),(575,1182624661077190686616720),(576,1192346509959135426065551),(577,4584536069885687837),(578,16383071587470),(584,2364575797764530921003),(590,17338547094045),(596,23376048437785),(597,11970670340647444),(598,11970670339852308),(600,32936921749),(601,17626199062175),(602,8142461599575702),(603,17418832654996),(604,16796599290004),(605,8600133716494996),(610,1182883430601350471197),(612,1182883749594742413853),(613,29975465615),(614,7588219999861902358),(617,1197032073308422533634722),(643,44592568844),(644,17482444758586),(646,22827234506252),(648,7642403933415576602),(651,4602095831370792619),(663,30644963373),(668,4511171809679945),(678,7444245411029359130),(684,24206461155416),(686,25541291150),(687,122591),(688,1995749427243638925457),(690,9024755801348267),(691,7173748923172946978),(694,2273263211287635661462),(695,30928359063),(699,34288006815),(701,63823566),(702,2365587142040608627797),(705,17414667204255),(708,969248001152232199177),(715,56978612),(722,16933231366806),(724,1792258112626897789572),(729,26885014088),(742,1025688344169342310921),(744,16800216344728),(746,60659884),(747,213845),(749,8989294796833954),(759,6838846670838916),(761,17273598334602),(762,53303467),(773,66164908),(781,15696548432519),(788,66707150),(789,32126883466),(798,6633810031200722985),(813,90767),(815,2273100658112839889545),(823,34013014681),(824,17350253193396),(831,66126376),(832,17626477980839),(834,2363746079900447283720),(845,10492576661261834),(853,20080191621641),(854,15212151133351),(856,3843905729190507153),(857,1681830089650018995237),(859,2310315555570870810),(862,2310249452542388765),(877,34140093980),(878,13449243309407287),(879,34013000339),(880,13449243307596862),(881,13449173917031486),(883,17548748612767),(886,1007656318752479142023302),(887,17626477227246),(888,17626477227198),(891,17557085609150),(899,39919645),(900,2310320026766043679),(901,66650664),(902,2309849960703174191757),(903,17004902058142),(904,54066799),(907,203529),(909,92830),(911,201485),(913,7755433902168229),(914,207629),(915,37772317),(917,8985096728695962),(918,8531073315701361),(919,32805062804),(923,219929),(925,213789),(928,219933),(929,221981),(930,5174006920213449742),(931,219935),(935,203557),(937,66650670),(939,80936),(940,7012293016624264),(941,51734693),(944,215849),(945,217897),(947,221993),(948,199467),(949,21235810845),(951,2310320024753827357),(953,34426682548),(954,213805),(955,2364574882970855560741),(957,211759),(958,14589760940061),(959,17474108310032),(960,11687544079538717),(961,221999),(962,28329633963056),(963,66709231),(965,17488603795484),(966,8213243466715286),(968,2364359768204564781604),(971,211767),(973,5606954475387124750),(976,222007),(977,211771),(978,4475982331013661),(979,28501420683),(981,66707177),(982,204605),(983,2364359768204564783149),(984,4617676999601969701),(985,17482425622044),(988,203589),(989,31466821677),(990,12804953030294),(991,20430504477),(992,4402949244878872597),(993,11584469705740336),(994,219977),(995,7516303143849202714),(997,213837),(998,217933),(999,219981),(1000,211791),(1003,217935),(1004,66431636),(1007,21380014731),(1008,11759356200902158),(1010,8670227180917398),(1012,7444104811786046486),(1013,7444245549811274778),(1014,12393641540890701),(1017,16104964308618),(1018,48847019),(1024,220001),(1025,4620675451332418210),(1027,4421704454950695573),(1028,7155734524663464994),(1029,22826295005708),(1033,10915890115400214),(1034,28501420679),(1035,171853),(1039,217969),(1040,3876613745052740),(1043,203637),(1044,204661),(1045,17414668774036),(1046,10278585284708868),(1047,3529349403374287360567),(1048,8811378329098906),(1049,13449243306257967),(1051,213885),(1053,31333126309),(1054,25009608220),(1056,4512334934207001),(1057,158759133656044392269668432410),(1063,15969948371080),(1064,2365368783148572494345),(1065,2310319823034555981),(1066,8918855859934362),(1067,6886012574027259447),(1071,10492578945065515),(1074,1211282345797352099493007),(1079,20080192932365),(1081,34273574542),(1082,605617491527142007141914),(1084,81048),(1086,7473129860442765),(1089,4439367835580984991),(1090,17626477220583),(1091,7859057904392237),(1093,28642216084),(1097,42807862),(1102,8811378326975639),(1106,2365585662922591349296),(1108,13378874284209693),(1115,14540989771078735),(1119,1626381770624710497321),(1125,25012239900),(1130,17479759330844),(1131,27425588877),(1132,81040),(1134,4618312797056466989),(1135,10464724849286),(1150,34423820487),(1152,4618312797868064813),(1165,4618312381515194925),(1169,4185966812435077645),(1173,1811173830293925683245),(1177,2143215223620707049517),(1180,8914590545564826),(1182,22967089928774),(1183,27425577607),(1187,46473261),(1188,12530610938508),(1191,2309849961116707412109),(1196,2365584958408905254953),(1207,28507685469),(1211,8811305308611754),(1219,24200949911),(1221,25145982616),(1235,26883441224),(1237,17624188387368),(1241,17342319852084),(1242,3970287446398942866),(1256,46487689),(1259,47795849),(1260,4439684908055106198),(1261,28628559496),(1262,16382668906638),(1263,25543124622),(1264,27295045803),(1265,61165199),(1266,48846477),(1267,66976446),(1268,25146769038),(1270,32132126375),(1271,2033040465263382573202),(1327,2310318100881632815),(1328,17479199915551),(1334,34157429345),(1336,28494053972),(1337,17626477736140),(1338,17548612031647),(1339,8178121091125289),(1340,28495620125),(1341,34274623118),(1342,37797937),(1344,8178122433302569),(1345,11759356201177647),(1346,3411277454080234516),(1350,1400186102312719788297252),(1355,7859057902819373),(1357,28361698446),(1358,230697747957693179908876685844),(1360,4620674419475448994),(1363,1984579946863159837),(1364,2272847610726866517004),(1370,34426680984),(1371,1163827537165161588667027),(1372,13940301797283338),(1373,1626381777028373306900),(1377,2364576152505227966509),(1379,2365785827644601825318),(1380,8530451090725538),(1382,1483949446017395830567949),(1383,2365476517696717479465),(1388,14250072158865),(1392,4619544387520626741),(1393,34423820439),(1394,87693),(1395,2310318101687459342),(1396,7859057904404525),(1398,32123213455),(1400,8600336512665653),(1403,14525352717454),(1404,1894184530886110812298),(1406,27690344069),(1408,9024756323008152),(1409,13378874565220893),(1414,8600752596816532),(1419,34142502545),(1420,2364396008106186006549),(1421,2365476447328389063204),(1422,114357),(1424,1755832607058751928857),(1427,14595961962565),(1428,40157238),(1429,1681252296427868273168),(1430,2787497856710645404174),(1431,49201),(1433,7445021947165175312),(1434,27552694350),(1435,10915895620427289),(1436,47759399),(1437,4829408839075107332),(1447,39861789),(1457,2365369205355131981349),(1462,23376050819604),(1500,46484105),(1509,4295601049061874729),(1513,2291811122908271675),(1514,4185614698131509797),(1517,219989),(1527,1755617073034107052073),(1529,4185966406041653301),(1533,4185544608037501485),(1540,31309763206),(1542,34276717206),(1554,6626779440683053),(1617,25374692257869),(1623,4439649723683007655),(1639,25140472974),(1642,150285),(1648,1755833598076016681005),(1654,4620282292405036565),(1667,8916104796272287),(1672,1182576623771570707014),(1677,1737206710017479958566),(1681,8635455931780246),(1686,1755653094604706962985),(1696,22967089927241),(1741,66713729),(1761,10280714513697284),(1762,60378767),(1763,10492579216119851),(1764,8811378329066123),(1766,8918307172866722),(1770,195425),(1771,174877),(1776,12806297577109),(1777,166669),(1779,28506688165),(1780,27432946341),(1781,153357),(1782,10492578540574247),(1783,52529829),(1784,16178931147930),(1785,4547665746532604058),(1786,32130567823),(1787,199463),(1788,64313509),(1790,25543126155),(1791,14041903602308),(1792,32139233480),(1793,4439367835572841607),(1794,15696548432516),(1795,45173397),(1798,13833995626641),(1799,66148005),(1808,6838640511356036),(1809,33885636780),(1810,29853066407),(1811,16933634019990),(1814,22280832846357),(1819,32931145362),(1822,17626477194911),(1823,23932512403),(1826,64317079),(1827,24206461155401),(1828,25415997589),(1829,10066998415078414),(1833,17479216476814),(1834,31468132524),(1835,47278244437),(1839,34426681015),(1842,6836922120737924),(1843,25372271614534),(1844,6849983777411741756),(1845,8918513877615778),(1846,4510276845343252),(1847,4512023977606618778),(1848,196477),(1849,49114783),(1851,6363594879814121532),(1853,4512127327398619295),(1854,211839),(1855,1182883608656207720510),(1856,45176458),(1857,174925),(1858,17411174394527),(1860,61197512),(1861,62771912),(1862,5851778945556),(1863,2292126543291641391),(1865,16797136956100),(1867,16797136956052),(1868,16796599294612),(1869,17556546614943),(1871,8916930101082778),(1873,17005177570466),(1874,215863),(1875,4620283948412502069),(1877,9024618089248923),(1879,215881),(1881,31320004773),(1883,566865534806481813436712090),(1884,13449243306260015),(1885,25550470809),(1886,34274623126),(1887,5660817893913029149),(1888,9024618892720309),(1890,8989020060222626),(1892,213819),(1894,577218187818277337052182),(1895,3500503712831706249),(1896,4402140498267818132),(1897,28688930613780),(1898,1043666891110413513750),(1899,29583829657),(1900,8918925657080994),(1902,196399),(1906,34274623129),(1907,17626476149947),(1909,17626476148383),(1910,34291938975),(1911,25414938773),(1912,17626200897205),(1913,2254040225876890908720),(1915,19597419123724),(1916,1569562842888389295905354),(1917,25320069848112),(1918,11056628142729757),(1919,26268053304887),(1920,3398821267733091769392),(1921,6838846670840452),(1922,17557083483807),(1925,1182883608859946290238),(1926,34273574554),(1927,32137910444),(1928,7445551224578171471),(1931,28507736741),(1932,23380216818196),(1933,34426713326),(1934,66976494),(1935,32125832847),(1936,22967089928777),(1937,33618519730),(1939,11759356201950734),(1940,17556546616507),(1942,4620356245875953861),(1943,2309826416386288176),(1944,23033392960524),(1946,27824827531),(1947,27432946308),(1948,8918442332754073),(1949,4602202692574348450),(1950,7444246649322117658),(1952,32139224738),(1954,17415606728351),(1958,9024756608780492),(1959,47270541),(1963,8213862748890262),(1964,15696548432533),(1965,2365477362123944524847),(1970,13378874284210235),(1971,22967089928718),(1974,4512334934207005),(1975,8670639495393941),(1976,84621),(1978,49888915),(1979,15969947823752),(1980,25550470798),(1981,1182883607762182372411),(1985,27702433418),(1986,4006810749037784198),(1987,15212555105962),(1988,4403268670215762066),(1989,4403268670215775896),(1991,2364142537408909690909),(1992,4602480794112179866),(1993,32138447566),(1994,64309897),(1996,27417975433),(1997,24206461153357),(1998,5118802502559740948),(2000,47274149),(2001,2254473557982238286980),(2003,17416687291012),(2004,32126884011),(2005,2365583970761425308180),(2008,3392910653373043239),(2009,28494080647),(2012,27425327757),(2013,53565093),(2015,1173570164832963957310),(2016,14657823253125),(2017,6904025800944688714),(2018,23380213643801),(2019,4602339919857270415),(2020,8599644459274264),(2021,24206468498008),(2022,24206468497993),(2023,34424343256),(2024,66431684),(2026,4294724056216865929),(2027,33885636812),(2028,16860746704530),(2032,10280714513697293),(2034,62738063),(2035,46487183),(2037,10280715185572361),(2044,66649119),(2047,34141458078),(2048,14037734197265),(2053,62738054),(2054,8949633572699703),(2056,12803062398519),(2057,21231849501),(2060,5279768801946375172),(2061,14595398087252),(2063,54106185),(2065,60378761),(2066,16661581514919),(2067,25451545),(2068,8949633556182063),(2069,47795855),(2071,62745767),(2074,17337741787677),(2075,33855423007),(2076,29979344431),(2077,41442333),(2078,80942),(2079,30917873289),(2085,12806283623967),(2086,48788511),(2087,32530856627),(2088,30655210155),(2089,34132786205),(2092,923275503066725489162),(2093,923275503066725490189),(2094,51199073),(2096,4602480794249276559),(2100,665327331016819347974),(2101,5279627789579062276),(2102,30646815369),(2107,61172903),(2109,31317904013),(2111,4602589926825755810),(2112,32941639318),(2113,29583837332),(2115,2309826003128586800),(2116,24204364425),(2117,21381064334),(2118,28360124552),(2119,24206461147721),(2125,28507736725),(2126,2364359765719771012653),(2128,64309892),(2130,39919712),(2131,13150431831719),(2132,66184908),(2133,17209454072986),(2134,66151053),(2138,33876429453),(2140,66178764),(2141,33882740907),(2142,47270532),(2143,17479208583734),(2144,32528492181),(2145,15284770008231),(2146,53565603),(2147,16655125145237),(2148,24204364437),(2149,16861284100275),(2150,59853461),(2151,28507738309),(2152,48846474),(2153,33876435627),(2154,16383609769102),(2155,8423313521318024),(2156,10491891345806858),(2157,11759356201950751),(2161,32132143276),(2162,4439367835580985011),(2165,34288006839),(2166,2364358781392341983249),(2167,4439966383031819926),(2171,6344545321684100),(2174,12802249225245),(2175,25004393018),(2176,17471675069983),(2178,27015823438),(2180,27405883423),(2181,28507736708),(2182,41756302),(2183,20218437193225),(2184,12428894635872304),(2185,15146926027397),(2187,27552694344),(2188,2309849960703174187652),(2190,64333501),(2192,23101470237),(2193,7260786652641821),(2194,2624001963996864590868),(2195,5118802021523403796),(2197,42779167),(2198,12794723588637),(2199,2364359765720039447053),(2200,7224499296082059),(2202,17478940148276),(2203,17337743098392),(2204,28367743155),(2205,13378874565244988),(2206,17350255028404),(2208,2309825521416167465),(2209,6348115612321232920),(2210,34013027017),(2211,9024137055809737),(2217,24204102276),(2220,47266868),(2221,17626476174523),(2222,17350251357876),(2223,14864652773512),(2225,12390349482628),(2226,7444245754626742810),(2231,62770382),(2232,4830008073718340106),(2235,9021723539210290),(2238,28367202948),(2239,25009673871),(2242,1996037799320428285993),(2243,14539958841024014),(2244,3897666902407590536),(2246,56989840),(2247,8178677567555720),(2249,4618312934497517621),(2251,4617889892538796553),(2254,24196966429),(2256,10947106513543),(2258,6836922121265801),(2259,17548748608671),(2263,34426678943),(2266,14592727393417),(2268,25140474510),(2270,21380013195),(2271,15697218472580),(2273,3175539957498389006),(2278,21381067406),(2281,4511425704493668523),(2283,12942928595084),(2284,2787496765994035334158),(2285,3418735871562260),(2287,33884328652),(2294,28642208404),(2295,34426680991),(2297,34426682555),(2300,50155145),(2301,171823),(2302,3091922545385173437460),(2304,34288004767),(2306,27432946313),(2313,62750375),(2315,17626468281511),(2317,10915890115400217),(2319,7825802248416918),(2321,8949636802622617),(2322,2200999226009465868),(2323,16796192172697),(2325,4620637028806089776),(2326,9024618894568124),(2329,2310319202811289102),(2333,17482429031023),(2335,16042700419222),(2337,28639849108),(2338,34291936927)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26966,get4 s26966 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26966 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29a922a47fa26e0e1855e462a282485891a305453314ca2fe6a645336bc853263e41c32bb81c28d345a337fa46502ec1f202e41b301581b1165c04e59d458b0159da1160c9c22b7457b0159d8115cc05618f44ef0158749131c0561cf449f0158741117cd4a23c44370b688fd0f1de8a22142eb250956d0b3c45e61241df3808c75054ddba596402f00b9b0503bcdf200b405701581de4b240571a58055035c9ce0b38de1015c05607794c6489873251d830e1ce85fa1bf93fe153843e03580ee5268a7e05a849e3bc8e820cf826609c905652d40ef03580561cc81de03b90f2489873a054863652d827217e94764ff843e531854e54240d703b90f203581de5239226015873207784ee51d40ef1a581de53194ce1a3945685281de48980ee13194b503bc1de015873251d873a17e8d420c386fe24c8a7609c80ee52683c67ce948e39c81372a6a20903bc6fe015873a17e873207794761d68ce629d827203b82ea37c8cca350915a457813652389fe24394aa3098dc6424903e2fe8bee7519e010bacd420c38c62371908a39d9d92566833d04dc88a1bf8056077873251d82722788a7624c82ba339875a3508a9e0c39156766938616580de2e582ea3988e6639a8f463f58fd22eb8ec61ae8bc604d87a67e28b2210d40ef09c89e229d89321d68d422a7830e4559dfe03b908a39d9d922eb8f8e7ce86ba1ad9f8a2548bc604d949a1658b1e1e9a22d131c0561ce8732131450337f9345067c19e48c41bb4aea28a06e44c77248fb10d7d40250293fa91993f5077c69607741533518aae4f084c63de845e0548d9a44e41df01581de43c868e0d783824b587321ce8e06131907a4a8928217e8d0215f917e496435f015873a1cc923238184c60158732484873a17e920610f8e06483920617e8d0215f917e47f41df01587321ce90f21a38dae1e3835e136962e07783824348db64a0907a4a89e0600483ee1409259077c0561cc873a36b878e0d7962e17e81de48190c2484920e10f9e0600483ee47f85030f99a29067d22a48191f237f819d038cf5e3d88f21015c0e2532805603894ce1a580e24b280e253180566cd850251d872e17e85721a3945515cd60641a9cfa41993fd140c0e20159b3648994c64ff9d724239d4a1a3966e51540e303892d21a5a06905ccfbe58b9d9d03ad0f2739a1fd038c68e1a580560389b3643c80ea1a581723df92cd05cca661bf817289d906a73e92a213fc8e64a041731a581720e0920d05ccd3a299817217e96060e1906a41f9cfa40090ae7238382487858248541731cba1f903ad4d61408571038c0566cd80ea13f80e103ac6fe05c8d3e1a78a6603a91aa4a88dba339908a4259f7e41b90024ae9eca4af863606edcae4b140eb06e838203a41bb34f8a663399dfe1d683823b790967df90027e589da14e869606e41734b5838205c457329986fe4b59232520872e17e838647ba37256c940a06b94b207d854e23745030e092d513fc3824b340571a58055121e25643b4433276a035015d0f203590f201593864898cee13f94761cb8d5e8f787820c79d3617e92ca5318df2307855e10c948e59c857e7c8857a09982721688bca303848652d44334e180de2e58c6e40e8ec259c843113fc69e01594ca1d1a14a13f89fe4b294c64898cee4ff9672597850252d827215ca42e133857b188993515ce20a37c93fe13e891a52645030c38a8234f8636526891652a84fa30b8df279e857a40c9df513fd2ca489948e13bd4c64e18b9603789ee51582ba4ff9672597875210c8ebe3b28f2e39b8f8a19782ea263826609c881e52d87b69214057015a26e13f805743c857213b92121cb8cee74d878201544ef13b8a6627a857233b85021cb9d3617e8c1e0e092ce496858a2ac461f07592c1162c55e3ff903e31d457315c922a15c91f248b8a661bf858a48889da2ac8d3e2998ff641b8d7d180d1fe4858b964818556144458b0c3922e34f8a661bf9dde8f6921a35f824a41a897a2798a9a485921e0e18583245918915cc57213b457b33589f634c45730e092ce49686fe4a88a6681383e615585724ae89ea09292be0e2891a46845730379c8e2e584323b3900915ac91a4ae451f30b9e5d144ca66843450b03792b9140c3824ab44ff0e087c513ec30e34f8a8242144ef0e092d1136c0ba20e91a1131df523de89ce2b244bb27c86e912aca7a43a448727c9619118d432524954e52b43bb1ee8a6e0ee445b29f816a77b9f39109cdf61b5440f537800a53f43eb739868e1d043df0998fb209d43cf34297590f2c40a5ee43c71ee82722549bae7ce43bb1fc90410e6cf664b343971e686f90d1cb9649640ef2a780ed0a8c822496426f4849dfe483426b2e58f86208424f09382028e1424f086820a0859741091c7661d8931907dce2291d41e7738a275077d2121d6920d05dc176806946105de09605d41c35769ef106ed21a18d9215067cd422644177808932105cc69648c40eb1a5920d038c69648a40570159ef1) (ReplayFast.packedGroup 6 0x75891d147c3c20ba851e03b870689a451f0ba869e0f082d603a8692911831616d845e291851205cc86e3858a0613384d60b18aae19e85ae05c9b9a7ab8849144c69e131a24203b42eb0ba85120f0851e03a82c62818386189a33918dcd26212462746d870647291e60c38e4e16b858615586260f99a5234f8e0647a45130ba83c2144851f1a480e9144c3868ce965647b43c31a580e90bac2ea0f080ea1a78a6a2818cee1a5a48a3819e3a1b9a42e144870603d84c6147912644490fe453801e0f9827a650451f29a80ea2818cee1a5a48a0b18e0678e86e690b8512307981a1a78aae18d9c1a0999bc21ad859214794591adc45e8bb86830929b99147ccee4db93e6514855627686820d581d6513851e2ac8b8a3fd9da614946832ab8a462748fca1fb944e2469a22512463730780ea0b18aae29a84be274a2ee164860251644bf0b18b766fa83560c5850640a84bd180d36e4f9944615584a9144cc1e0b18aae50494324f8936250a83e615596462748b7612a941e706810a3f297ba5098c4e1478ad6108a19a66944ab7238b9688843c303a83c245c91267b685110f0c2ea03a82c63ef869e2ab8a6a28186961a483c2180a44628d8a4629383164da9d9e14184aa18d9eda16493921a097fe67984067129a611a0cd1234989d20fe97aa6779992105978918dca6a03a8692518945a18d9446245944e5e9886a18fc91a51246375188a6a7238ff273e9d724f94603504943250e9dfe339875a35090967df900250786022459425180d7a621a9cae508a28a50a43c344a91767b691210bac0ea1a782c6127860203d8a061a485ae0f09406517938e1a583e650d85926959bc216d9c1a0ba43c303a830e34f83c243f91264448626144c69644743c334f80ea0b18e0a1a48a0616b8cee1eb869e127830e29a8696349863635e863e1d385121649d7e3d48f46400906a1a083c272391524dd891a4de468329a9c8e45493ee24693f1144c0ea0b18fbe2ab945a4db93e651485567e081e21ec94462e5851118fc69e7ba8d6216d94524fe9a5a4e0463750494324d893e21d483e65899a6669b8dd22e59a725078c2e3f29425180c7161c1869650d40f7000810a03d8ae22bc916244d90fe2ee8b966d940f704280f603f82c63ef8aae28182f61a486960ba9d9e87b85b6448a10275345bb0cd98c516bcaae815953686144ab18e8eb60239f450bac2c62ab831671f835616e81d62ba8c920ba43670cc8336610424b33c93b103ac4da026c09a03a81be0928df2580424b026869a739838203aa48a1e182da12a809a2ab922e0a0921234f8d7a48889f609281d60d993be0a38a364f7424b2ab82da03a8d0612aa48a48b8d3e35e9222078830e02681be48a9e0a487824a48687860b683622469be912ac09a16b424b12a897a09245af0e0920915ec5fa13184bb1c680ed0b5c49e03b93661c8826f1c1947d03ac38248a863e48c809a4828a6a4818c2a03a86364839eda41992124229092425831e41b8fae4008ab272389d648582d648b8a8a8a28cc64869f1209ba1150b5c72273484263279f9103ac2d603a82da481922a18f923229a9d7233d90964008ab272389da48592228a29c4e486898a48742d70b5869e03a42d7026920a48b8722382922a48c920630a863e29a92121279d726da90963149002245a2850a7c76e7ad409b02684d90a0d2121c5922d026c382026419f14989164428c4d060c28245c415737f94a1026c09a067863e01580ee37ca3de484871648b857a4888bf22ff8cca197922a301921a78e90c643083360cc81562ba845e16b8c4e07589160d592161f782d61ee8182182983d055de3a43190c237ca0fe396921e1499d1a485409b0e0809a0a784d9026c09a1a3815677686350a7d22e0268a6a481860248a89f6335868e48390c6430868248c87822bb9ef27818c1e075829e1f6921e12e921a29c92151a0ccd63398d3a1db9f7e4859f9201186b5180d222276809a1a3831e2ab8a6a18d8ab21e08d5e2bb9d7a3fc9ef230789ba3e881ae075890248788e21fc868109bc1ae0759ece487409b0e0868e1808cca29a90c2431922a09b83862ac9c8e462897e26089da48592222a29f920269e061d3857a48c9e161adc916487426f48a8ff23ff9cfa40f826e48c9e3a4818c1e31d855647f45772cc8575180c38218046af30b946d180d22a136920648b92121c58602486824a13e89e6487891648546832469215180c91a180467b58b90b5197ca3675541c31e081c118fd22a37f923118dca6a48a920648392324888ce630a876e2769cfd079c1e6239462337f948114cc72614c419f0e086220679d0a29a922a481920e0559dda48892322768dfe1db8ce610fcc2a73f419f10f86220158382067457b3518e0615e419f15f85fa48a91fe481920e484819e15783e61c3887a78e443f17e843e1e18382067c19e484443f15f80560e085fa48a9206484854e10f45331c3947d10fc70e10f9a9a14c9f526bf46230e085fa)) (q (ReplayFast.packedGroup 6 0x90891657e43c318a89750ebc3c20eba32e152443349b923a49a924e4948f16384441b0fca0ee8618ad233ca2ba34c43c76c3981608498b90f0c3ae5e784025ee43af5fba32e675435f1a895a10bacc92860429f359998d0a5c3f20fb8aea00a85bd0a2c0ee065421f1c88905067d3ae8c241830f9865905cca7a35d40f74bf92a64a1829e4bd40eb30180ee1c685f9008c5661569351007c386008801e03a8172060831e03d9fa23ec8b0677680920a291722d491ed03dc0ea007802205c81820b180f5060c93628182c644b913247394823ef9f8235886921a58cee16b86f210694421b982d650593724fa8ac251f849e1c883e60a29a7a0128dd2202947a1ab9a7105cc0ea28180220b1801e05c818277691ee0baa37273985ae518940a4e483e650294d631481f6155822e692418305c80ea28180220b1801e2ab8a6a44b947247394821a486963818cee4f39e3a90b944250593721d38c1e4fa827a0f9947a060810a70689168c4946e067891a51a821e3278d1e403a3fa1f5421f1179e3a38181db3968525067d64672b891a2748ff22279469060c01e00894824fa80ea4dc912e1a5947a1559e3a307941629a946612a84be15e417303a82c6007817203ddd7a008917203d417328182c651f947212786921a585ae51082d650593724fa8caa1c883e669d8d1a69e4023007802237f81720608df22599479060c38603a801e36b802237f817251e81820678a6a3bf94ba75da37273995b21a59c1a1d381ae85f8ea652b8e2289a8266385a0567b38ce60f983c23cd864e8fe873617580ed067c1720088dfe36b80ea3bf843e52741830088dfe36b8efe458821d05cc02236b818203d40230e1819e03a802228081720d783ae2a2a2260a5888a2a28d5236b867a24d82c63ec828a0f190b210d91ca52f81da47643af008817236b80ea03d916a42c916256c9146246804644f435f06780ea008817236b911203d8a8a8898b0636f91120c78b5247042972a2a22624d8fb28a2828a0f191d5067c38606741a311c81a1008c38605c80ea10c817236b80ea29a802245191364589c8e8dc81f645b8ff1008c19e1188a8a05c8d5203a89fa24d9fa23ec8022024828a0f191d247984360eb402306780ea0a5846200881720c78fb21a4828a2d4835e47443af0eb91c9118cdae03a82c629a80f64519136458916a7239e223fc419f36b819d05cc386007912e36b80ea067894605c421f03a801e1a580f60678dfe51e95b2008821e0999d761d3a37206b86920c7843e118853a51494a652293fa4e09d1e2368ce630c8f360f98a1e3e98fb61938e763c1858e892853e10e9271118c0ea56c8dfe3888462527443f56c86928dca05630183c317e8e2231494025168e1615f83e61519a49067c0ea29a83c206795b247091de2769ce64728ce61db843e479443356c91d2739835f47283ae479419f0f0819e47691de03a8a6a1a491ca339851e479419f0d783c203a86928dc9d7606b874e0678432168891a516940252f949d10cd44e4df93f652b8e22054c152419435f0f080ea1a4a37275d81ae1d3819e10c8a6a0d795ce5138ce63889cfd087ca060b1a37275d8ac214183021af86da006822608788b50f0c0ea0f0801e29a91ce51c94161a4827a510860224589125199cda51a460351b8602519891a51a94be4fa46037238ff23e89cfa4179479076c1da667451f27685a230981ae73f874e7bc43af29a9c8e5998ff1067dce606742eb52095b247b419f4fe945214e94be529417319e91ce51c86921e38d6103dc38603a801e5368e0a0f080f629a867a05c91ea47b91c647991c21c89ce607991c905cc31e38294da03a8a060b186928dc9d7656ca34216b81ae1d38c5205c819e535940a4e481f6567419f03a82c63ef94da3888ce637090923eb819e25f89da238a34a37694a5067cce638894da29a9cfd05cd4da29a945a517946251381f6011863e18040f7127947e47394161c880f5007c1720e983ae0ba869e03a869244986960b5911e164819e1b9914e007911209e993a0f990fd067c1720ba917237f916105cc1720ba869e0f082d60678df206f9c7a1b9417303a819e24d82ea144869e5368cde3eca26a0a286921c185b603b845e0e1869205c419f0e182ea37c86260f081be71e851e1a782d6144830e29a8ee678e874e3408c1e1ac891606780ee30187064d8943250a941250893e250983e6155893221a86823e4833622646b31a791de47991c647291c246d8586155827a1649539067c2ea1a783c20b58df2147862606f819e14446833cb8ef6193853616486b25088a9a509419f78e8da22fc819d189c0ea1478a020ba869e0f082d614482c62ab886e1a49c1a245a4466f08022291845e1a0451f14786260ba8df214783c206f9c7a1a782d614480ea47791e647491ca2818ee633b9e3a4708c0690991d679691b616187ba15583e669046270ba83c21a782d614480ea12fc2c62ab8a0633b981a78e84be2748a463018356) (ReplayFast.packedGroup 6 0x395828607587ad0a1d3d24ef85be2448af5063c0ea0069dda2f6401b03a801a38180ea0068a8e0e887422fe873e77587f600fe25a4b2401b24480ea00693fe7078bca185a34e31384ca0a88b7a00b80ee2488905006c61603a8dca374803e2448af606383a210f808e025801a0a185c214191164c3a0c2142443f3748839063c0ea3748dca0e8883a0a19cf500fc0ea37483a200f801220c403f03a8dd24ff93be2448af60e8803e012818e0a1a01610f8dce4f485bd10fcc56143843e118418f063a34e119a016143446714c8711063cbe2119403f0e880ea37493be063831a00fa261142d4564ff92ca2e9947652d92261d48716590434703b82a34b294761c594c903ac912314834624082a200794ce1be80ea6cd81b21429b6a1c9819216e46fb30996690a8c0ea6cd89024b292d61428a66244891a4b092ba7238ff23fe8fa273e9d5e41792a21a482a247c46172d08b55142c0ea0e6cba64b440eb03a850a4b2839a50b86fa1d0439b14280ea4b281b20e68a8e0d1861651d8b421d0870e1fdca720004617354831e49c861636a450b03a850a2698741142c74200780560e683461a591f22d0925a7b88a72246850a23840eb24080ea00787f503aca8e0d192ca2ed80ea1d09de2144947503ac0ea50b4bb72ed8bdb13187412edc0562698735026c90202687f50f4d56612596ad0e6c7422a383462b58b0a0059de20f443470e88bb6006808e141891a382891237c89020d1801e48994ce52394aa309938609a855e1d04347240891a0e683464ae450728185050e6cdf23828bb60259fa224689122408bda0e68c692f6d2ca411900240c8fa272b92f24b892da3099c8e2829a812f1d2fe30992e52edce0a1d08b4229746bb4b1801e52d428b00786ba0a24bab4a892d647c929642092ad2e9c01e53247134ab87124b44b9f6bc98a211f9ab52e0c04a2dfc62a1819c7d2dcc0ee5bf4b6f4cba2125264b6b0dc932d2d7d4ca24ec01e24e4b5b33a8cf21f6494f23c933e0dc94c523cc8f24b345fb25385f911cc4726fc41c311c81c12d5c47271142cf11c82cd2d4d5f217e4b3311c8e45147c51e17e451311c851115ec47215e48d323485f90e7c4720e74b0f11c929d228c8a217e489f22785f92c2c4727404b0711ca2312c0c47243e4af311c91ad2b7c47249f4ad711c8fe92b2c4722ea4ac711c8e192b0c4728e94ab711c9c0d2acc4728714a9f11c9ca92a0c4727874a7311ca0d929bddf217e4a4b11c9d65289c4727e34a1f11c8be527ec4722fa49f311ca1910f4c4720f449e311ca189275c4724e849cf11ca0f5271c47284449a711c9f41264cbf617e498b2fc85f9135c4d617e44cb13285f90f8c4720f844cf13385f9137c4de17e47371cd85f9134c4d217e44c313085f912cc4b217e44a712985f912bc4ae17e43d711c83d515fc47215f498311c8c15069c472069446b11c8469119c472119497b30085f925dcbfe17e495311c8c0d13bc47213b44c711c84c5062c18a17e445711585f9253cd4a361851d1f6c7da17e419306485f91ebcaf61eb490703b9ac5147cbfe147490353192ce0dc88ff4b3933e23cc01e53144838de804911dc0fa120847a11d95e5120d68212095d5237c8de125847a5d248e360397d21229759237d74e12297bd1bad19a164919d147c6ea14748db1ba8ac1234c6ea26948c31ba954122dc6ea37645071ba8505228c6ea564489f1ba9005063c6ea06348871ba9d4521ec6ea83f486f1ba9cc916ac6ea16a485f1ba8bb5215c6ea75b484f1ba9c4120ec6ea78148331ba8bdd209c6ea79d481f1ba9db1206c6ea735480f1ba9d891f6c6ea6e647d71ba8b09012c6ea01247671d99ac6620849a66e42631ba82f609847c73658e091efc3721bec5ca1be471f1c792d11ecc84e4d04247091a2024d144db136a1491ebdeea73985be53a47ab5a48f8256847a763298c225298411dddade652894a6b447671d984823bb476767f848a61647631ba824a735448745684861d2c01e434448712191591d1d9da7d599311d0cc0617e473f1ba8bca2dc9db22c28c8a36a473b2b49f251ccd42e007a2b11cbc58e49c47031c08d6d1bec71a06546f365181dd1b9c6e656146eb45790da007a0b91b9d23689798991b8c4c26ff46df81493e91b6cd46381a45918dc6360eb42b729982b51b5d8221019a891aed42e1c1947514bdce617045231c687024ab4517145998a14898d1145c52e14598d51add6165ca842254846b300781951abd2824b5877649046836c499522529b1919ec48a6a7465b34e90a518fc9ea7e546271558c79180cb9620945a30c29c95152d26a4c293024aa81524a241ef09088f607b43cf30a87626c2421306b8151081e1da0f382060849835151d73a5c6894a56f424b27f824914fe1d67f293d1054c76e30a815114ede4e8fda3b106cc6fe06c451f2fc9b9a751a28d12fc3ee81580ca0d585ae348865d118d2fa4ad870a4a6443f10f94861c1943d10fc7221c5941910dc102))) (q (q (ReplayFast.packedGroup 6 0xd6407b43c807a016804221c84d613784ce0598eae0bf82f210f819e15a873e03fa23a46c810a06c419f0bf82f210f805606791b2042869289c81b267580c26948d1e1029b1d06cc1b266e985a64c99a60cb84e64a041b310784025928f1a6a2419f19993ad059c07a016804213584ce0158eae0eb80fe053c6660a540ff10f856a570a23a3489c49030d9d665585f26c9407b01084d613387c634a8aaa43c80fe71280c201e40ff05390f21698d961278d1a3448d261f1805a21c84d6133848610f89b228f8a461788eae3958dd205993ae03f87467ea891d059c35e1a885da59e40ff04291b101ecd1a01587c606f814e79190f22aa8d961278d1234a804213584ce71289d203f81660928cbe01e416701581be2aa848624788a21e48b761b18ded03fcd2a34487c62aa89d201590f27128d1a06f814e7918d96127805a01084d613384862d2880620288a23ab8636902897246c8a9203f884e2208261053d0f216980561f181be2aa8d961278d1234a804213584ce1afa2720a58dee2f280c22748b761fd8c4d030c2f201ec6363ab405b03090f2016807a36583e901ec05a0b6805603082aa2ab83ea27d893601584863688da67c5807903dc1be71e40c31a4805b01084d613784ce0f782f60168d961f1849e7728eae18d929246c405b0f782fa0bd82ee010887213584de133805a368a23a186849e03d81ae0538aae53a80c224081b20eb89021bf924a152925249b926229981e5053c4ce13784d621c80420f782e20bb82f60be805a88e8da212780f601591b207c8d0e347819e815935209789d20ab81ee3d38326053895e05984f61b28a55059db1e675989a5fb9a52355805e029a0d503dc24266791b1016c3de0be82f60bb8042135805a127809a03d86be1b386d20baa182773a1523c387922408aa65cd81b23d940f71358042026849e1a7887213784ce10f87ae0f180f653a831246c81f2059a07607280c207484e614199b9030c0c27c241d36a585de66941cb6ac84ea13984f22489a61059c3c605981ca6ac9b4a62797fe04b8b22017816e66a9fd5059d9ba616979e04b804e05b8e3a3b481661109a1a1399e3e66941cb1779ade63292b204b805e05b8e4238e8e9e3b4a1b27f0409b10f8056026a2ed03dc43e0f1849e24081b20f3855203d95b22908a460e541b301586fe06c86b229a837281d93424d181e64c840f710f83c61eb849e01584860f3855256c824286b879a24481d207280f67c288b64b783ae10c43c76759b261779aed016c3de0be82f60bb804213584de1338056121843e1bf87366f0805a1eb841a1e385c20d886b246583ce0f19b3e07586e9106c98a25d889e20389d22dd88d101ec98a25d888601e8d310f7c0561a643cf2408c523d99a1a6d185de6e0425f2af9355067c3ae1068a3a067405b10f8056016825d0e0c99e88e8d31097d6de026d60e177973901edeae234404337c84d6133805612183821128da21cd897626285262408ea615588860108a061a48d321e38f5683b809a01e8bba0979eae5a8968a14a961d097c2c60bc875e5f7407b121898a25d88862818d321a4851e216a312117404301584860e0844a262897637c85262218ea624085561d0873636884ce1a680421f688d2312893e198866a01e8d322ee8852026e0725a3407b026a319010c0560e0869a121844a262897637c85262218ea624085561d087363698d8a3688872133843e2ba861624b891e18f899e26b89f60aa80421e5866e23b83de55d40432a98ea6015809a01e88ea01086860979d3d026d0f202694760f394cd18fcaea015869a121888634c8f56812863e20e896a250804118fc8061e58672075a1aa25a461727f851d149c98a25d87423628da201584862038de2185869a198845e234887a4428525185cd8a1218976262880e227873636880d62818d322d89c027a08ad9112cdf201584866cd849e2aa8cee06f8ee61b1877e8ad869a2f28a061859f9e22e88a61e4885624d84490e0cdf22d583826cd861618f899e27f891e33b8aaa015849e2a481be3b986c6737a2b50e0d3861cd925a0e0801e37c805638591fe1e78ee52d5c74233f49230159fca6dc9b461afa14d241d736317972920ec2da43c47f72a9a1dd1ebd6e258585de5cf479322e90611d1c9b224f8b8622845b701586ce09785b51cfd63265547130bd90f118fc9f6185cdf25399b35149c526247431310f856a46c831243c456b1d199e615a9b49170c1761e49b7668085de6cf45bb6dd9a0217c997515ac5f265845330078b69143c0564c590f1142c2c613645071779add12ccb966a2446733b9e5110fc05610f942d118d00218f443f015846210f801e4a544630d080568ac443f015931d0a1c97e73342830a091f1006c01a0a180ea38186150a1c01a03a83a22d08bca185880e2a38d4677584c611c8da9006c742006801e307818e49692d24b39282299855612a8569063d2d238092cd006c0ea006805606384ee12784b20c78782) (ReplayFast.packedGroup 6 0x4ff42670f7816203c81364ce826210f86fe3ba826612844e726787910e0c15604d94ce1be891252a87f20e088662358fa240c8e162e5855e31c438303c81364ce80ea53386fa6cd8bee4568bfa221843e15e8df268383827a095fe099c3b6385413703c801e14040f30dc80f20c29b3637c94ce52d8cc67e88a8a3ec826613994aa309969e76b869250b94563d294763548daa1cd813622c80cd141cb3e7e844e7139836a48944e713c9b3603c94b6116834224491b1116ccc679c40f30c29b36251836a13980ce0dc94ce48980f2332942e09e845a52a851e523964e5b68fba3f18fce3d18f9a3a1a24e1a4945677e94761cd80ee0cd889513cc36e24583dd116c3720da922613980ce0c2869253094560af9daa4ff413721a871a11640f30da837248994ce13980ce29d9b361a494c251582be03c897e277948e04d850652a8c2649e8fa613c8fa9141c37203c89de147948d13cdd923e59d4a13c41370d0816a04d850652a451f0d0850724591b104dc86a3099e6249e40f30dc94ce0da92261a494560af94c213980ce29d89320c283426cd80f23ee8fc63cb8f463e691b213c816a405813652344f337c86925158ce6456869650b9dfa51d873603b83362628976405888607286565238bb216382e903cc36a0dc922603c869650b40f36cd84e603383720da922613c94ce1a4945633994c229d893209e89565b6836e52383de14180f224594aa3098f4a51d87360cfc33603b40f309e82be29d830a0cf85d61958f323e58a0e24580f252a45070c28e7239f8f463e69dfa51d873624580ee52a83362838a9913cca7624c830a05a869650b827a5b6a24e0db948e39c8e7e0f78f9a04dca0e04d44e70da83420dc94ce489869253094560af8ce646c891a24c8aa252389de24494aa1fc8c262668faa42388d62858dc5055db362a38df203b8daa1d08d521c3862200f40cf0559499001c00683440cb03380ca90fa185135c4d65e3979a1759789135c4d65fe85ea5fc44d717385de602444b46c844a13644930ed840d123cd5228744531a284d9112c2c628186962ad89c60c044171059989111c44668b84065f24447108840a5e8441b18c8d31103da1666984165e741cb121888607242970a593850efc23a068419f067833b0ce95a617995dd0cec5d2173959509fc41a124849612695d5067d6ba57985da56a408f1c287224ab400b0028eb61a58936002844a78b400b023862a023862e7b8808e015845220483a224f894226c89b626e899e067886209f84d610383be139800a549955a54f9c5a7a09f763da955e03e9bee3b484f22f0a21e42f848e11195325519b8e1a785c619f9551002c3be24d800a568833a4b144e7558800a5a944d706784d509fc08e067827e13587a909fc54209f419f023977206784e61ea827f09f800a55843bf01583bd067c08e5dc8056067827e24d84f71ae94f109fc7aa002827d13ac69613644e724d92c509fd5262529559023c27e023419f56e95620ce96f5023c4ea010899e26c88622cd83a224f84e6023a11a26789b22189e9e2918a4224d8a2a1a68d2636a800206792c615190f27869b35067c3660679b3513ac99e26c8a4a21844e78ae8bb21f644df4b385564a044d729189ba84690f232d8355133c0fa123c48e552847a54f448f122847e5a04453114808e11489ba112810685e44531a5844b24684d9023c08e8be441b10684910f6c3da19e43c761e83c662a4443110847a62a8c5e62b444361f8c5e61e44332e783da622441b54f848e54a43eb182a18d0f7c1ee46c43db125847a61d43cf36488ca26043c711e98910cbc32e48043af12399b10e5c8be068435f2c280168a9435b1cc92950cbde9e1b943270528b090c4d6da74190150bfce021bc42b737e82b50bec71a1c7406f01b90590bcca8a1b642eb25d88d10b5ca324bb42af1c9871a50d421f172821d0a5c01e49641332f08132114426315881ed097c31e131424b14894161c39295079c1e62b14247515801e4a841ef478801e46841e72a28b01074d32272f9325072c69206ccb2e34c41172048115067dcbe0b541670b6877a1a140c321282f61a6407b52f92c1019d2d64b492be4b2865a4b0405b09186dd010c07a01081660168d961f19dca127405b030804301e805a010887213584ce10f80561bf819e12794ea1f189021ac873e15484d6016804210f87c615a8b3a07c84ce1cf86fe01586b206788721378d1e06c81ca019997e3179981072d63668541b331489127eb406701985da6ac989e6d0812e80c90dd067c43e3688d9615a416701e80560308d96127816616c869903fe0326e140c301e805a010887213584ce10f80fe03081663248c9607281b206799ba17c9add06cc16624f8c9201581b1072c07a0598c96324843e135804201680fe13380c221c805656f994a06781b319886be16d849e0f6878e0d58da61d090c9067c43e01586fe16e8de213a86b24a04167015a09e7ba852e16f40ff7228c8e184a09e)) (q (ReplayFast.packedGroup 6 0x1097d9151c0421bd45370109abd14bc0426a6452b01097c1149c04263e451f0109b65144c04269e450f0109b6d141c0426c144ef523801e4ae44c700794a912fc04212f449f010849e12fc8be8eb449f15f8741124d3fe007928111ec74a456444b4a5801e50b443f630848a6b444276c5847a6b44403465801e09193fe1d494750ebc0425b199fd0e4c0427d89afa10099f105ec04205e438311b880e74d42b72cda199070c04207042ab0108a8a42aa15658e8b32574423301099c211e83ad072c26e4d940e3010809a03b834633281ca038878a49083761a491f1038ccca02683461e1869a01080ee0268346332848637c8d4678d8cba3308826092874207292964ab878686582461648a0624988da86682f612f8d1e496826203841cb00783724c987064c741bb01080ee0a8818e0dc8197063801e4cf8e024d040f3607844a684405708c928d010c04243c838201580f203d819503fc05e03f419701580421a640f301084da03c82aa00792d60e081ba07289664b48d3a2998392010826627a86fe4b3828e4af8a8624681964ae8c9e73b9c8d0a3c4266ea8fd9065c0f20aa801e0e0805606e81ca25992d24b5804209989ea27d9d2e7c581964a0828e4a88ce61db82b50a3caae1de828d072c0f20aa801e06e89f62ab8042015849e3ec8cc62a281960268baa33d81c90aac0561bf92ca09dc0ce53141bb02680561bf80f21ac804206e850e2ea41bb0e0804201582aa09d80f21bf86b206e83b66554277010827610f43b7137925909bc08e09b92d10d4cae22bf8c090cfccf687241e72ce8bd625441bb010850e01090f2131849e010838201580f602681b9072c0420e080560aa893627d9fa23318d32024857503cd0f2010c33e3688041038d7aa6644043010833d026c0f2240404302680e201041771398175038c056269409b0e0869210f805613b8d521cd8506026816a0ed961607286be1b0856a15f80e222b81e5072c43e13b873605a83b614183821a480563b99a0275d835207282ef4b592a21dc9241072c37214484ee1cd843e05a83b614183820158ee675d9a02585961258286920268a061bf93364d19322276827a33999320bb82f640a81ca0ff84926698d16191864a27485f61fb8fd23c9451329a84ee1cd843e05a83b614183820158ee6240855e675928e75d96163548a062a287be8a0932a2468b0e7c78b6d141c4ee0e08a06121890203ca3e633b9e3a1af8d321178e59140c01e137829513bc4c601041cb28183820158ad22b99eae07244e746a801e09194ce1d694750d1c34637c93ce534a3e651e94c612780ee1c5818d0d1d3ce0d18e02139934200792d1139ce0281b434737ca3e64f3849e4f38df28f98345125d436380942d110c93a06343c70f192464994433110847e31784966b043db2e783da10c44bb2a9882d128e0466e28241112c4066a1407b091928201e92d510ed4564cea07659c965e06d876a3a285a10e0cd960cfc4ee010426b137a28106ec7361bf80561ac92ae4b289024b5854209989ea496833e4a09d7230a90964009f364af89124b0826a06e433f099838a07b433b00792c50c3e07648f42fb344995d0b4dd7613642af07c8449099d1f20079225098c29659c801e055425f4b1801e3be41970b482c61d5416b4e1925a0a5a025055d2a20f99281033c0ce06541370ab82fa4a540f303c8dfe03392d503cd2ca033c0f204d933a0559b360338cca50b857a1c68cc652d827a29d8c9e5338e160ed9ce651585fe3c98f2a3cb97b6255898640993fd055c1366cd80ce332942e33194b609e8a7632e80f24ce8aae45694ce010874226287da03b828a0c793fe30a81560b1965e1a48a064ff915a332942e33194b632794561db967205a8fba25687b65938bb21d8a31e002a2720bd833905acef63cb8536193843a1cb415704d94ce01080ce6cd80f24ce8cca0a293fe33194b632792267e28fba3cb9ce6515a43638540cf04d80f24ce9b3637c816a033915a1a582c62818aae010898a25d828a2218d5234c8daa28aa47e2149d11033c16a05581364569b3637c825e52d80ce010833d097c9f67e88a8a3ec850602487e201085fa36a40cf04d922605a8156033915a6cd8df2097898a25d86162ba826216a8ba1098c93229f94ce51d830e350a44a52a89160df83dd097c1364898156033948e1808e1505ac13637c9b3603c933a144947625994b605580ce05a8a7e09784ba50b82623e79016226948e21a94aa2458696383426304d851251d9b3603c933a09784ba50b9d0a51594ce3cf8e161a5922690d93fd097c13637c9b3603c933a144947625994b605580ce05a86fe10f827a0978ef21bb8e15097c16a29f8e823e78a1a7ce415703c81364ce8aae4569b3637c8a8e055843e098948e27f826615e825e2fe8bee2218d322ec88a621542671d09b35098c156010815610f9b3603c81364ce8aae45694ce37c857a0978d522fe8bee221838209884e634c8b8a099903631c8c2a) (ReplayFast.packedGroup 6 0x22280ee07b801e0dc826a09e825e7e88fb20249e6d09ac10a000425f097933507bc0ee03382760bc800252d825e076c10a09e40cf0d68b5e1c881da026894e03380021ac837204293464d0827a279828d076c09a253835a06f81da000810a05a827a2e5851e4429d11076c1ca1c89dca1ec401b124801a07b88f2026827a05a8b9607690e609893ae1448d2619a41db23c816a2e5800234981da174401b09e801a0e682d21c5869e0a8809a23c8a6609a816907bc01a23c82d21a7829607581ee156835e0a881ca0e28696099435f09e81d605a88f22e5858600b8d26170429706b809a23c827a0d78c2e3f08fa240c86260a5401b38180190eec8fa0d8401b02682d21a7801a23c81ee124855a0ee818e1d08ad64a3a1390eec88a24b433b59387ba0ce437f1248d4671e816a34082621559a51006cd4678d801a2478c4223c8d4671e809a09e816a340826274484b1006c2d21a787420068ad612742d30b4837e4ab801e51d437f77683990d7c4c64b042d30d794760b4835e0df9dca09e8266531849253d81ae07594aa3f08faa75788224e1437f51d835f00792ae09e809a1e0846623c85020d7436b1b394f50d7ca6630784aa0a542d31e082d10d1c01e4ab432b2d08c090b2c59215a429f30b862612a90322828fa2541427b52384ee2d9425f204888a1eea19e18f41e73498001076c29603782660b1829600088f228186922e58d2609885ae19a41d317d8aae861826216841bb0e485a2107867d065cd26065418f4af801e52640f70b29c05038c09a11c86f61ae8d8e07940d70f48725026c18e03587420358a8e37c809a351834678e864a33280e227e8a2e572835e15f827d038ccca269849d035c1ba02680e24b289fe03d80d61a59226245837e47840f706e80e2063809a78e92ca52694c637c848603b94aa03da3de00f94762bd870650b8cca18540f70d1874e4b2933a0c293fe76a82be59490f1038c48602681ba03d89fe03880d61a591f20e2891646840e302680f60d1874e4b392be4a081d230781ba0638df22bd92c2076a3de0388ab218541db49081b686d8fb643c8f061a492a2596925903dc01e3b5809a074801e03d81ba27f8cee0d18df223380d630f8c42097878a7e785a903dc372074809a06e818e37c8af603d8cca07640f7007809a03d931d097c1ba27f80ee37c9cbe1a380d689141d3063809a3518df278d41bb06e948e063809a0bc94b652694c603b92ca074942e1c1827a51d9d1a77694aa4ce80d60da8a0648941d34b282f252d869648986024e141bb37c818e06e8cca197809a78e869606c82f230780ee74595c6538934e09783ba13690f20cc81d1097d34e8ed831213690f20cd81d3187835506ec09a03d835906cc5324af41972ca8d1e2ec881e19240d7121818e37c8d460d18cee78e8c3e310881a7e7864a34c887a28a845e1989d1203589161e091b1063c1ba6cd40f706c8df20d185ca06f9e36909819603b818e49684de05580f617287422fe857e0f5829d06cc0ee1c680f61d08431065c69203b80f643c83460d0878206585221d040f710c825e37c890235185ca121834678e8cee1d38c1e07492be03d90f249086924a88eae0ca81b22ca8a822e2910a0ba858e0ed815631c864e3d090490cade3a3308cba209928205592c206d853903dcdf203b843278e834635185ca1e080f614880e2192897628a80d733b869a06c80d6281910a7008fca8b741d30d1874e33b80ee37c870600783320cd83720ca90f246c932e0748a063aba0760f9855610a864e3cc8f3a2eb8ec678c8c9e17a951910ac93217385d678c8fba3f18ec63e6842a2e5932a28389168b29331097c2f2097443303b84961728df210ca3de4d08372063443307280ed06ec0ee06e869610c844253287224b2444306e84421a5843203b84971c8818d06ec1ba37c956910cc49650c40430108431133c04213343c701083c5067c042067409f010809d135c042135427f010827d1ccc042443472f01087650b5c0420b5432f010832d1c9c0422dc447701084751c7c04249543db01083d90a2c0420a2470f01088e10bcc0420bc42cf01082cd1c2c0422d4402f010802d197c04219740ef01080ed000c042000417f010817d1bfc042779432301083211bec04256346e701086e51bdc04246e46f301092011bbc04237346eb0109a351b7c04229b46db010a34d17bc04217b46d3010a3251b3c04228946cb010952d1b1c04257446c30109f0d1afc04275346bb010a3ad1a8c042578468701097e519fc042665467b01095e919cc04262a466b0109a6d196c04267c46570109a75192c04236a464701098a518fc0426d646370109ab918cc0426bd462b0109b55188c0426bf461b0109b69184c04257945ff01099fd17ec0426cb45f7010968117cc0425a145e301096fd176c0426b845d30109801170c0426be45bb0109b6116dc0426c045b301099f9168c04268e457b01099bd15dc0425d4456b0109a55154c042621454b)))) (q (q (q (ReplayFast.packedGroup 6 0x16c05a04f849d016c09a05e805a09e80d615f81a602186f23498902010857e02d97f505ec0d615f8016061813e05e809a1bc413f7b880d5016c0d615f813e01681962f58219065c05a03589ce1278195016c06a01080d615f82967bb822222f8ade2b295ca01681c20fd828d016c57e2948d46354881e0d58b4201641c3002829103acb9624040d70ac857e035891a24480ea2d08a7206a95fa29740d70ac8b4215f806a2a080d60028f767dd8d4e2f48732295831229c831e01081aa00f834e070832f0078db60f643132d0843629740d70ac8b4215f827a6f483120cb80d62409f7681e8a7215380421c788de2058d260f143130ac8b4215f891e0758311035c09a15f806a035839e1b9432f26889c258e89c627ca2bd0c4ca7206a42b315f827f01a827d065c9e201a81950a4c0867a7963a2c1421381e8c2e4cc41a326e95ed041c90202dcb9605a406b041815e36480b601a81a206ccb4229c41a302689d61bd40b73648106057809a2a28a8e78b8b3e1bda0a21cb406b04180421268d9e364815e0268a8e28d806a1bd872e5e79a0a2f59fce2a79a16205827a7bb835638780b634c406b04180421228d9e364815e0268a8e35a81b20689f762b29ade41d8a4a2048ab6172806a65241b37dd843d068c106364815e0268a8e0689f761b941a32d08106010848a3678d92057809a2a28a8e28da0a21c39ad6205827a7bb89a64a38ab6297822e0d987760a483560ac410708481062a381a22a28a360ef8236088835636495ca1fa804202684261bc81b22739eed041ca8e08481a20418d920ef82362a3827a02683127dc8bd62408f762ca838d0c4c09a38d832d041cd920848a8e068831208d81050c4ca8a2a3808a885410708483122a39ee2068809a1bc86e22f580820869eee04190f10c4ca8e0ef42130f3928e0268a8a2a38a5a0c492c64af92ca72b8ff63e5889a405886a08482790c4c3ce0f489022a28a8e03b833213d83120ce827a8828a8e03b85420268a5a21a8f023e5903631d8c2e4ff43d308f80410ceca8e00783390f3c09a2a38d921b99f761bd43c32d792d108cc62605a413704d8041016c05a1e582310e9c1f246c439b28082790e3c16a2e5838b60890a2685433b0dc80cd0cdd4aa0dc92c10aac372515407b01e92bd079d09e09e41631a783e9010c57e01041470c390f104fc08a2318b3e1fa8af206986e204f81462608aca20782a9015c86209e4043010805600040eb00680e9010c33a1ae80426f7804209e833a07983c602b838a205838d010c33a05886ba2d0891a2b28a8220481e60f181f2240804215284a20cd41c3070834e900839310083d90e3c57611f85290e2c64611f86350cec1e6058833a22c891a09e80ae240855e05a435f2d08bd611a8ac2005963a0f8433b00089827dd8d9209f421b2ca891a3dd41630f78162086833a0f74163152857615881624b34343027816902bc54a02b85c10cec20e154433717085a214b86222e68551090c62e0f041ff18e81bb2ce82ed06ac24209383dd046c2c60c340b728090f1015cd2613880560cd40af2058631015c0ae01584d102bdee202b823646f811a02d816a216819b0e481ba19a417b1b881a60f389821b184763609b9102bc07208d80ae7b891b28e6831e06693ca12f40af7b8822207f816a05e81aa02b417b05f93c605e41ab0f794fa159837a23f40af17c85f602b981217081aa06e43377b8831705f81690c3e21a120430717a859909fc6ba1b2827e0e742ef85d86b90bac7fa09e42d373991b10a5c3a60e8828f21281690a1c9fe8df41ef24d800a6f341b3063833a09e40cf38d816a49091b243c80ee03381ee06c87c907bcb5e03b890205a81ee155830d07bc16a46c933a29f8df28a0827a245933281d81df1558c2e0bf828607741b338181ee06ca0a607b828e1dc876e0c3428f33980ee06c8a7e190890237c81ee0a3886a3098dc27e1825d0a3c1b207b828e4cc837252a428f33980ee06c8a7e2408df207b891609e828e4ce89e673f8c2a0c3428f37c82de81d41b3190890238181ee03b92ca4b582ee33981b237c9f36847897e09e9e16084c9164b041ef03b8a062ab82c61a4824605a8696121844a07b8df22408e06344826a33982120a292ae91184e64b28d4228d83062918a4e0c58a627df936a1c089d209e87fe34682e9084e372084849109ad2d600794cd07bc6920b1834203b8a060b881f2033838e3a48e3e07b810a02683b609885ae69497ba08e857e08b986a16598ed07bd2ca1a4824609e801a4b5809a4b3a11e06ccff273e84fd03bc1b252640cf0d680ee1c181ee51d80ce73995b275da37212494aa1d381ae05a826214e894d033c1ee0a380ce0d680ee1c181ee51d8d520cd833209a94b60c482790a3c69224594aa097c94e81d8c2e10e41ef0d680ee1c183360cc80ce29f801e0dc932635481ee026825e4cd826b2a28cc6192425f72b8ff63e589164cc886a22641ef026827a2229cda116933503bc0ce) (ReplayFast.packedGroup 6 0x77817a0ae41170b58235035c69643c8116129833206480960e880d621b831a071a261035c33208c83a202581ce58e80962d381ee0e8a19a2df82868f6804a27481a2035423302589aa2d3832e02141cf0098231045c69643c8332064963a0258b4e07b83a20a1833a04581c621b81cd045c1aa0458085073c1ee58e81920258b4e0a181ce0e882322e041cf02c81ce06a433b26488850ccc69602e432f068a1428669d3102dc48602d401b006a0b10c4c01a82d407b006807903fc01a03f415700681550c3c01a0ed406700680650c2c01a2f1430300686ad0b4c01a2c442cf00685950b2c01a46542bf006872905bc01a05b42bb00692c10acc01a4a842ab00692c50a7c01a47c429700692d50a4c01a435428b00690cd09fc01a4a0427b0069241067c01a4a5a2fa0674277159890109cc5c26c685d66b9426b1a185ba65e85e668441377398235006c01a1248135099cad230d425f22c800d093d3fe00692c9092d3fe0f99455090e1d608d411702c811501dc2560bd860a01d423f0b687860eea40108ec816015423751da09a0d1932508cc1c60c3422f0e681da0c0410f02c810d07cc1f210441b307c81b1043c1f2043422b07c8925089c1f2161422307c928d021c0860f7417b05e83dd040c1020f741db07683dd064c1920f7421f24483dd086c22e0f7420f08e83dd081c22a0f7420308f83dd07dc2360f741cf07383dd071c1c60f7418b06283dd07ac2260f741d70ea8381074c5560a74137006a075002c00a04d41c3002898106dc00a1d041b32048929069c8121f741a320487e5065c7d209e418f2438279061c84209e4183211827905ec91609e41030408279050c83609e413f20a8279047c7ce09e410b2168279038c83e09e40d72008279033c7fe09e40cb27f8279031c00a2d640b700287d9016c2ce1c2401f10386d610883c9006c05a1a490f2016801a922805a031845200780ca02d40c7031801e52a805a07593d20339475032c01e112870609d401b031801e52a805a032868e33d82da0a2801a1e181be37b89fe3f288fa06840cb0f0809a00793d21a388fa112a1d608740c701680d603183de02e91b20b486960a240c703280d60f7805a35180c60389c7a0db9339038ce06032c0d646c80d6233805a2ab82da00788f27398c2e0a880ca341801a1e19e1a6fe836229189fe04781e9035c0d6031c01e03140d72408c2e02688ce01680c6739947603583c20a884fa032949a2468019035c05a031a48a033c69e1a38289032c09a3148e0a18640c7169805902ddce651d406b03283f5016c90201a801e026805a02d826a419908e752938690d815209981ae72940b702d83de156806a00689fe33b801e2ab826216181d203382a253d86da74da056031961e14289d1033c09a381837d02dc06a00689fe007805a02d82c6772810a1a585ae51da312098844a1c182c902dc05a01a80b6006801e48982ba03382f24e1965e24683c200794aa30b809a06384fa31d947640c86ee3cb8fa2163927a2638181033c06a02d801a246806a007922652d827252a8c2e00689fe2ab80ce81783ee8619f6656d40cf01a847a00794aa063826248980ce52d827200689fe33b809a035947613e83c238199421068699035ccee7769d361ce9fad033c01a2ec885e349a2de78d40b7245801901ac0b60dc80ce01680b61da82be0c2806a026915a5269daa52a965e59c80d60028e0678e93ce34086fa6948c3e310878a20689761329a9666985aa17aa2b1035c05a02d82be0c2876a033949a76a94aa13c80ce0f09672597938601a8aaa026827a2e58c7e40d8f962eb906e43c8a0603589361a5a18650b872219aa17274440d709e949a02694b659396da0cc8891033c0b60dc91b2097966902dc0ce4ce809a46c816a155891224693320a7827901ac05a01a9346033809a4ce906642590020e183de29a9c8e021c91a09e406b026805a0c282be1da806a7fc90664258e8e0dc91b20d281b659a406b7fc809a4198c2a4248fae40f83722db91b286d94aa026891608c8279016c2460aa9321010c0962d39e2e7d382423ad403f07d8901002c00a06c80b60ac400b02d857e09f80e2035808602d857e01a8d8201088de133873201683de0028902158803e37c88a61e49a0e06a82020d3820e0f6986e1a9946e5208a128c38f09038c0d602d857e01a803e133805a010887668384ea092406b01683de02d857e0c9824d002c03e02d805a15f806a35180e22fb91b20e88b42203801a002813e0da835d04fc01a00283a22d0880e2aa80421b6824a13682c628089d21ff87a21f5403f021803e02d857e7dd8732133806a2d08f766f88bd23608a8201689264ee80d60c79e0a23b839100fc0b615f9f761cc84ce01a8b423dd9be22f480863608a82010805a035831e24993ba00f88ee0cb40d701691b102dc05a0e54087016808612d808601683de15f806a02680e2081864a052848d021c57e7b8809a1b9405b0358236035805a0508b09)) (q (ReplayFast.packedGroup 6 0x5a813a2f581c212b8b8a10880ea212976605ea0563f98651017c05200f400705f854a02b863200180fd00bc1c2130813a12b805e08a802e04e81c213084ae017822a02d812607084ae081809a64040b707084ae04e84c2017822a06e8b1a03f801a03a840a17285ce07680b60269a5102dcb8a1a68cf6199867603280b659e967e274405f2c6813a07084ae2e2805e049831203f85ca03a840a076869a032811217a85ce69386666ba411317c85f60668142044405f07084ae0178206149405f07084ae0178b1a08198fe17a83060068ea20488f5a05d82bd08acd8e06e40cf6e4828502dd1fa0338cba02d41f308a800e0ba81e500cc03224040970258901009c02607c422b00982290a1c0268004023008890107fc02607f41bb00981b901ec02601e428300982ed09cc0260ca426f0098351019c02601942672418901098c30a24041c300981c1097c2fe240425b1898901054c152240424b12a890108fe282240423700994e508cc2de240422f2398901011c04624042230099be5087c0268ef4217009a1a5084c02685c420f009a151082c02685a41fb5e9890107bc0267a641df0099f31075c0267eb41d375c8901073c02625841cb2e38901071cc5e24041b7308890106cc02630241a731a8901068cc7624041971558901064cc7e240418f26c951e5c6823a5c941871a4829d03bc02603b4183064824d015c3fa81f805505dc69e86841671a78175023c69e023415b0598235053c69e0a0413f1a782a1047c53e08d411b0c88235039c69e07240e33568235036c6da08d40d31b0823502add3608d409f0c78235021c69e11b405b1518235009c8be009897a05a808602e83a606d809a016818e0e68902089830e02780aa1a483a602e82c675e82ca16b80da68f8dd203440db09883a502ac0aa8d7a0560989a51027ce0a038405b02180ba0e982c62ab81b60268902089830e2e5805a38296ae6c78a06027405b03989022e5830e021822602e83a60b19e6a03681b60f0809a75e823e01683b231f904640e90023b09f9a092842d039c1b202140e300fa455034c03269240ab02a990207e989902ac2160829835027deae00d40270218222021809e12f8b0a0c98025027c2ae021c902087808605a809a0ae824e074827d024de3600f9b2101fc3ae14440532bb823500cc27e30b82b9003c00e05a4017111978210599b5003c00e0618182010803221282260054033005822600c404f1a5835900cc04200380e204f81820619502005890215980925a695d610894fd005c00e061813e06080e2010808605e80160a3820e086805200ca136026816a00789023448b92013807e08b404f05a94ee43c804e0b69536274404f05a869a05585ca034977e61198d2646804e0b380a20b980a901fc09a0078d1a24086921a582c20b1835a81e85ee16f8af65e5821230b833500cc0160038182061804205a809a0078d1a010800e038818204f818605a80160a3820e08680e603c807e09a809e2c88031039d5f6039403310180320c49755027d99a63a98662c8831101fc00e014808684d4053005800e0608186010816a0a3821a083809e026801e240808604f80e22518936065807e0398d1a03c8b2217a835a046829a18290f25ea8c860478d6a32c90523a88306014805e5d5411f5ea809e026801e0a38e0a1bb823686986aa111411b010800e061818205a801602780e204f828e083821a24d8902065807e0398086026801e34680f217a835a04794ee74b85727d3833e3828d12078869609690f28549fae2bb85c5039d4ee63898566669792028804e0b38e4238b80e60b890f20558cf6441407f251816a53b809e026801e2e48d1a34481e201f90f20b6869a17280d2055977e6689846634804e0b380a23908e2e41380e632b82e63208c86646a18266440d3108840a00c83125d1407f24d80d24ed86961219ede012835a74b896e09b84560564017003801624d817a04f80e20248aae2aa8abe00f83027ff970d005c00e02180167ac8ad20fd83f240a868a7d94017005800e021818606080e2010814e05a830e01f835a1628119053c00e021821a053811b0fb82660fc4017003817a02181820108b46258811a7028012005821a0fb814f19d866e08b8ab9046c00e021896205a818604f8182038804224d8fb285c809a34685821ad9a45022c60e7229fb200a9f09005cb4602680160229f061ae81aa06e93da194a1a22f58d1a2658d8636781d60c7803e5cc8a55024c112861407f54085ca0539c4a135827210895d5003c0d6024800e0468042022807e1ae8b3e22c81f280f81a608689f63ec9d2e7eb88aa28d890a2728eb1046c09a0108b4622c80d6069801201f8fb205aa1720fd8036346801d003c8b2003403b38d8359003c04202484ae2cf800e3ec81a5009c03a005802602e811a0e941930dd8279024c092035cb3e097409709f8c2a0a5400f003808a0bb40433ad8696035816a09380ee01083c22d3809600380ba240827e) (ReplayFast.packedGroup 6 0x8481c202683c20008caa00d8b3e00b8052011800b0028011014c5ca000805100bc0362cf83c20018caa00781c2000804600b40370f0800632a85ca00881c6007820e08481c2026800206c8bd600d80460028012014c0e60aa89f63979d260348116198a181004c57a17f861219e821a34a9c4a145827d002c1c232a804617a85de004805200240131a886be1768d2a08080125ea8169014c07686086660d04023070800e007800607083c200080220cc835a32a8045008c022150809a0f0805206840672c7805f04b8019016d03e223812a288402300083c20268006007802207084c20a08b3e017835a0cc8059017c1c232a8046016c02e069805340c90463e8900203b824e7e69f9605e897e49e82b9011c2aa27d8972011805d013c5de17e403f00781f60c540231ae80220f0800632a85ca007820e00082aa27d803625c9d26013828e00f80e604580e2860404f07d80470bd80b900fc01e0c54037070800d008c35a0078212070809a0f080220758b3e0cc80ee29e80ee1ae86961a3816a0a7802a81f85820fe81e600d80de03a82ba60895123448d2a1fd402b07d828d008c3c203b8a7a1ae815e00781c2026800200a803e0088f961b7886621a82ba0ba890a077805d008d03600881a100fc03e3e5903604181a500fc0ee40588960aa87b691380b900ac0ee1ae815e070809a0f08002062802a035827e00f8f9640582aa913829e09389ee0c3825d00fd036096816900dc86a790902e1b7402b0f080ee29e809a05e80ee07082ba21a86de3e59036009c30e068401f084809a0878b2a2f28bce007a15a0098d260c3809200d8179009c21e007a15a2f28afe2ca82120098d262304027008809a0258d266c8401f0878bca2f58afe2ca800608481c2026803634988c200784ca089800e05e803e6b698c61869a1a6de812e2c985ea006401f084821e2f58bca2bf8b2a34988c200d816a2ef8006070809a0f080020a082b60108e5e007802606582aa0a282920a58ca63288afa1dd87a606d901204b9571009d89a1419aaa6559b1604b9c5a6f1a2e1007c27645282a9001c16a0078212070809a00080060878b2a00d8bd62f28d265cf98ca5ce850e6e09ade146812e6a58d363b88e4a0099a1e0ad84ca6619b2609da2e1009c4060429825001c30e001400b39782a9001c1c2026800200980063829b7e6c99a96132840a68740070008026011802a03a804e00280ba001404f032823608380021a48696039824e01382160559a4d013c1be036811a09e8dd20559a8e0de804b05e803100ac00200980460709b1a13284ae002802a013400b02683c243c80da002813e053846241f404707085b616e8656132840a16c402b09a82f603c401307084ca0fc83f601a868e004819d009c20e084809a000802628186921a5804e0ff801200aa17a16f86a21af819e0be402708481c2000802613283f20fd868e199859e17b8359009c09a0009b2616d96aa5a990f23828d1234a995e047868e039401f084809a000a15a082826e05a830e6c996aa5a999d23448d2a3499b1a108840a5fa9a4e01c81de02c80be1608145002cd3e05c80ed000c09a000862e1a38d1a3478d0e58e8d22002802605a801e084995d009c00a000862e343869658e8d22009807204381f5009c1ba080822606e400b000862e1a38d1a347960e002816a5c9960e10293ae591400b5c9951e1088169000c0520118026000809a3438d1e3468cce075800a00385428418a32296805e377824e025806605a824a05e40470148cce346809a00080260129f2a1508d0e34883c20d6816a1b49c8a07b81d606c80ee093829629e823e01182ba05084ba21f40533388051012df2a58385e256f85e60d640270268d1e3468d22073804a009894224da36a063404b2ab87125ca971e26f823a54840273488d1a343863a0268d1e712816a007807e0bd8076039869a05690f1000c09a1218d0e3478d1a3488b3a08381d68ae81b289e8bce01e835a0009e9e009895e02082226e480ce094a2c607d804a03d828d009cd0e3478d1a34886d272289d2016828e07d8026050405b1998089000cd2234381c20268d1a3478b3a075800e01e83c206c8bce2f5820e89ea2ba07b81ba7ca81fe8418a3600080e601680ee0a5824e722804627482ba23d81a901ec2665ac405f00981f1014cb3a06c402f0c3800707084c204e84ae2e2800600399c600b9786205817a06a828e7f2865215b805e673402f07084ae001813a00399c62c584c204181c2613800e671806208198da049816e3908f7204081da1f0809a43c8946675a21a0a9822a647894a674400707084c212b83aa001802e5d3820605a80ea1028102076985e43ca3f220c402f07084ae00184c2003988e2f58816108817a834809a02980a2617982a7f2814a1948086625805204d807a098400700b8b1a04e81c212b8b8a003800602d812202b40b72c68b8a0b480fe006884a17985ce17a97765f597ea095866671b40af00b8126))) (q (q (ReplayFast.packedGroup 4 0x8668e5d002c1c2003802e0078212070800a00584c2004835a1a383f200a401300b816a00281c200584c2026801e0048032382801a0f0808e00f401b05a80120088c1e0078006084801a090835a0fc80c21a1403307d8389006c01e0268e360368e0a0c39b1d005c00a0048022307801e001809a005830e6c785c26728e0a34485ea02a8039005c012007800608383c2005868602381620138659005c00a05a801e084835a005819a05f868e81f40170f08d3e00280060078012011802e070809a35c813e03b8a960c396966c499ca62481920168019002c16a00b8012008801e00181c202683c215084ae856800a00d801635c813e00c823e05e400b07084ae150802e008801e001820e084809a0f0800232a8052002401785681c212b816a001801e004804600b8022084809a0058359011cb222c79a05005c01668198be0179acd005c01661599b604b80620119bd605b401758e806e3a58ed201180fa6b5987a34a83121a3a18663d81ea00540472f09bda04c844e04b98326e2986500dc62a1968536019867100bc012007809a000816a09d81924119002070824e72b8045004c0120d680221a5816a02e80ea012402b00a86b9004c022071801e001820e) (ReplayFast.packedGroup 3 0xaa80c6078401b002829e0b1827e003824e00582ba00482ea2a9809a07490964008cf60789cae0aa401303b800e026824e2989c8e3fc9cfa77f80120ac401703b8a6221a81f9003c00e09e827e02680120ac823205a40130028185003c09e09f800a0a7809a8e6813606b82460548169002c18203b809a09389ea7cd8ff273e827e093809a08b81d204d8245001cd6a000c00a09c8bbe2d081c201084ca04e801e001821202683c2000828a0a4800e0aa816a8668ca63288caa0c3914a1bf835a1a08d2a181868e03a81ca0158ace3d682be05586e9003c00a07080422d08002)) (ReplayFast.packedGroup 2 0x20a5809a09380060f082f278e82aa3079cae3ff903e0094003003824e00582ba004800209e837a05e400303b800e09380160ae80120ba8aa6298809a0008486002829e36b82c600682b20598ce67bd89da))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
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
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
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
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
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
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h16 h32 h78 h84 h87 h92 h96 h104 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26966 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z990,(R (R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u120 120),Z990,Z990⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u118 (zu 53 1 [49,37,21] (by decide)) 118)⟩,⟨⟨Z180,(R (R (zp true [19,55] [32] 0 1 (by decide)) u84 84) u120 120),Z180,Z180⟩,⟨Z1156,(zp false [3,23] [46] 0 1 (by decide)),Z1156,Z1156⟩,⟨Z2038,(zp false [6,23,63] [] 0 0 (by decide)),Z2038,Z2038⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1334 92),(zp false [17,57] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1524,(zp false [29,63] [46] 0 1 (by decide)),Z1524,Z1524⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 9 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1063,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1063,Z1063⟩,⟨(R u104 Z1875 104),(zp false [5,9,63] [] 0 0 (by decide)),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1201,(zp false [5,23] [46] 0 1 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,18,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z400 u80 80),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1360,(zp false [18,57] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.2.1.1,(zp false [18,23,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z724,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [3,5,6] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [24,51,63] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 62 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1100,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z276,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z276,Z276⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(zp false [6,30] [40] 1 0 (by decide)),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨bk43.2.1.1.1.1,(zp false [9,54,63] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u118 (zu 61 1 [60,63,53] (by decide)) 118)⟩,⟨⟨Z484,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87) u96 96),Z484,Z484⟩,⟨Z1403,(zp false [23,29] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨bk45.2.2.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R u16 Z790 16),(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1614,(zp false [3,17,20] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.1.1.2.1,(zp false [54,57,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u118 Z1131 118),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1986 118),(zp false [5,33,63] [] 0 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,(R u124 (zu 57 1 [59,61,49] (by decide)) 124)⟩,⟨⟨Z323,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z323,Z323⟩,⟨Z1305,(zp false [9,63] [46] 0 1 (by decide)),Z1305,Z1305⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1494,(zp false [24,29] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk49.1.1.1.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 19 2 (by decide))⟩,⟨⟨Z907,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z907,Z907⟩,⟨Z1755,(zp false [3,20,29] [] 0 0 (by decide)),Z1755,Z1755⟩,bk49.2.2.1.2.1,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z996,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z996,Z996⟩,⟨Z1837,(zp false [3,30,54] [] 0 0 (by decide)),Z1837,Z1837⟩,(R (R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118) u120 120)⟩,⟨⟨(R Z190 u84 84),(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1160,(zp false [3,51] [40] 1 0 (by decide)),Z1160,Z1160⟩,⟨(R u104 Z2079 104),(zp false [6,29,54] [] 0 0 (by decide)),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u124 (R u92 (zu 59 1 [58,63,27] (by decide)) 92) 124)⟩,⟨⟨Z365,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z365,Z365⟩,⟨Z1340,(zp false [17,63] [46] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk45.1.2.2.1.1,(zp false [17,51,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1528,(zp false [30,57] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk49.1.2.2.1.1,(zp false [23,33,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 57 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1068,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1068,Z1068⟩,⟨(R u104 Z1880 104),(zp false [5,17,29] [] 0 0 (by decide)),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R (R (zl 54 1 [55,52,62,38,22] (by decide)) u87 87) u120 120)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1207,(zp false [5,30] [40] 1 0 (by decide)),Z1207,Z1207⟩,⟨Z2177,(zp false [9,23,51] [] 0 0 (by decide)),Z2177,Z2177⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1382 u28 28),(zp false [20,23] [46] 0 1 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.2.1.2.1.1,(zp false [18,23,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z767,(R (R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u87 87) u96 96),Z767,Z767⟩,⟨Z1583,(zp false [3,5,29] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2575,(zp false [29,30,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1107,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1107,Z1107⟩,⟨(R (R Z1964 u40 40) u54 54),(zp false [5,23,51] [] 0 0 (by decide)),(R (R Z1964 u40 40) u54 54),(R (R Z1964 u40 40) u54 54)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z289,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z289,Z289⟩,⟨Z1255,(zp false [6,63] [40] 1 0 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u118 (zu 61 1 [63,53,45] (by decide)) 118)⟩,⟨⟨Z499,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z499,Z499⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [23,33] [40] 1 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [18,54,63] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zb 15 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1621 u96 96),(zp false [3,17,51] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(zu 51 0 [49,55,19] (by decide)),(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),Z139,Z139⟩,⟨(R u118 Z1137 118),(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2012,(zp false [6,17,18] [] 0 0 (by decide)),Z2012,Z2012⟩,(R u124 (zu 57 1 [59,49,25] (by decide)) 124)⟩,⟨⟨Z333,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z333,Z333⟩,⟨Z1313,(zp false [17,20] [46] 0 1 (by decide)),Z1313,Z1313⟩,⟨(R u107 Z2241 107),(zp false [17,23,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1499,(zp false [24,54] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk113.1.1.1.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1772,(zp false [3,20,63] [] 0 0 (by decide)),Z1772,Z1772⟩,(R u118 bk113.2.2.1.1.2.1 118),(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1005,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1862 u40 40),(zp false [3,51,63] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨Z194,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),Z194,Z194⟩,⟨Z1164,(zp false [3,63] [46] 0 1 (by decide)),Z1164,Z1164⟩,⟨(R (R u104 Z2097 104) u112 112),(zp false [9,17,24] [] 0 0 (by decide)),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R u124 (R u92 (zu 59 1 [57,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u104 Z383 104),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1345 92),(zp false [18,24] [40] 1 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2312 45),(zp false [18,20,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 10 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1538,(zp false [51,57] [40] 1 0 (by decide)),Z1538,Z1538⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,54,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1090 u87 87),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1887,(zp false [5,18,29] [] 0 0 (by decide)),Z1887,Z1887⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨Z261,(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u96 96) u120 120),Z261,Z261⟩,⟨Z1217,(zp false [5,57] [40] 1 0 (by decide)),Z1217,Z1217⟩,⟨Z2201,(zp false [9,24,63] [] 0 0 (by decide)),Z2201,Z2201⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z455,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),Z455,Z455⟩,⟨(R u92 Z1387 92),(zp false [20,30] [40] 1 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.2.1.1.1,(zp false [18,24,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1587,(zp false [3,6,18] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1121 u54 54),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1969 u40 40) u54 54),(zp false [5,29,30] [] 0 0 (by decide)),(R (R Z1969 u40 40) u54 54),(R (R Z1969 u40 40) u54 54)⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨(R Z297 u78 78),(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1279,(zp false [9,23] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u118 (zu 61 1 [57,53,29] (by decide)) 118)⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1467,(zp false [23,54] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [20,23,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [19,38,55] [] 0 0 (by decide)) u84 84) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,18,20] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z162,Z162⟩,⟨Z1142,(zp false [3,6] [40] 1 0 (by decide)),Z1142,Z1142⟩,⟨(R Z2021 u40 40),(zp false [6,17,51] [] 0 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z347 u87 87),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1317,(zp false [17,24] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨bk43.2.1.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z565,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1507,(zp false [24,63] [46] 0 1 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.1.1.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z934,Z934⟩,⟨Z1780,(zp false [3,23,51] [] 0 0 (by decide)),Z1780,Z1780⟩,bk113.2.2.1.2.2.1,(zb 44 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1014 u28 28),(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u104 Z1869 104),(zp false [5,6,51] [] 0 0 (by decide)),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1168,(zp false [5,18] [40] 1 0 (by decide)),Z1168,Z1168⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,17,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124)⟩,⟨⟨Z391,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z391,Z391⟩,⟨(R u92 Z1349 92),(zp false [18,33] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk109.2.1.1.1.1,(zp false [18,20,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1552,(zp false [54,63] [40] 1 0 (by decide)),Z1552,Z1552⟩,⟨bk113.1.2.1.2.2.2,(zp false [24,29,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 7 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1095,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1095,Z1095⟩,⟨Z1913,(zp false [5,20,29] [] 0 0 (by decide)),Z1913,Z1913⟩,(R (R (zl 55 0 [54,53,51,39,23] (by decide)) u40 40) u54 54)⟩,⟨⟨Z269,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),Z269,Z269⟩,⟨Z1224,(zp false [6,18] [40] 1 0 (by decide)),Z1224,Z1224⟩,⟨Z2205,(zp false [9,29,63] [] 0 0 (by decide)),Z2205,Z2205⟩,(zu 61 0 [57,45,29] (by decide))⟩,⟨⟨Z472,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z472,Z472⟩,⟨(R u92 Z1392 92),(zp false [20,57] [40] 1 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk45.2.1.2.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u16 Z781 16),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1591,(zp false [3,6,63] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.2.2.1,(zp false [30,54,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1126,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1126,Z1126⟩,⟨(R u118 (R u104 Z1981 104) 118),(zp false [5,29,57] [] 0 0 (by decide)),(R u118 (R u104 Z1981 104) 118),(R u118 (R u104 Z1981 104) 118)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z310,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨Z1293,(zp false [9,51] [40] 1 0 (by decide)),Z1293,Z1293⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1484,(zp false [23,63] [46] 0 1 (by decide)),Z1484,Z1484⟩,⟨(R Z2456 u40 40),(zp false [20,24,63] [] 0 0 (by decide)),(R Z2456 u40 40),(R Z2456 u40 40)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,18,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R u124 (zu 51 1 [50,59,35] (by decide)) 124),(zb 38 4 (by decide))⟩⟩,⟨⟨⟨Z167,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z167,Z167⟩,⟨Z1152,(zp false [3,18] [40] 1 0 (by decide)),Z1152,Z1152⟩,⟨(R u104 Z2028 104),(zp false [6,20,29] [] 0 0 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨Z353,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z353,Z353⟩,⟨Z1327,(zp false [17,33] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u92 Z599 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1516,(zp false [29,54] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk113.1.1.2.1.1,(zp false [23,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 21 4 (by decide))⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u118 (zu 53 1 [52,61,21] (by decide)) 118),(zb 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 10 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z992,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z992,Z992⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u118 (zu 53 1 [61,37,21] (by decide)) 118)⟩,⟨⟨Z182,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z182,Z182⟩,⟨Z1157,(zp false [3,24] [40] 1 0 (by decide)),Z1157,Z1157⟩,⟨Z2041,(zp false [6,24,29] [] 0 0 (by decide)),Z2041,Z2041⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z359,(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z359,Z359⟩,⟨(R u92 Z1335 92),(zp false [17,57] [46] 0 1 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [17,33,51] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(R u124 (zu 63 1 [62,61,59] (by decide)) 124)⟩,⟨⟨Z618,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u120 120),Z618,Z618⟩,⟨Z1525,(zp false [30,51] [40] 1 0 (by decide)),Z1525,Z1525⟩,⟨bk113.1.1.1.1.1,(zp false [23,29,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 55 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1064,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1064,Z1064⟩,⟨(R u104 Z1876 104),(zp false [5,17,18] [] 0 0 (by decide)),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1202,(zp false [5,24] [40] 1 0 (by decide)),Z1202,Z1202⟩,⟨Z2155,(zp false [9,20,23] [] 0 0 (by decide)),Z2155,Z2155⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z406,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z406,Z406⟩,⟨Z1371,(zp false [18,63] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 3 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [3,5,18] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk113.2.1.1.1.1,(zp false [24,54,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 6 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1101,(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),Z1101,Z1101⟩,⟨Z1939,(zp false [5,23,29] [] 0 0 (by decide)),Z1939,Z1939⟩,bk49.2.2.2.1.1⟩,⟨⟨Z277,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z277,Z277⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(zp false [6,33] [40] 1 0 (by decide)),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u118 (zu 61 1 [60,57,53] (by decide)) 118)⟩,⟨⟨Z485,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),Z485,Z485⟩,⟨Z1412,(zp false [23,29] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk109.2.1.2.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u16 Z792 16),(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1617,(zp false [3,17,23] [] 0 0 (by decide)),Z1617,Z1617⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1132,(R (R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96) u112 112) u120 120),Z1132,Z1132⟩,⟨(R u118 Z1988 118),(zp false [5,54,63] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u124 (zu 57 1 [59,61,41] (by decide)) 124)⟩,⟨⟨Z328,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z328,Z328⟩,⟨Z1306,(zp false [17,18] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1495,(zp false [24,30] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 19 3 (by decide))⟩,⟨⟨Z908,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z908,Z908⟩,⟨Z1756,(zp false [3,20,30] [] 0 0 (by decide)),Z1756,Z1756⟩,bk49.2.1.2.2.1,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 48 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z999,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z999,Z999⟩,⟨Z1853,(zp false [3,30,63] [] 0 0 (by decide)),Z1853,Z1853⟩,(R (R u118 (zl 53 1 [52,55,61,37,21] (by decide)) 118) u120 120)⟩,⟨⟨(R Z191 u84 84),(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1161,(zp false [3,51] [46] 0 1 (by decide)),Z1161,Z1161⟩,⟨(R u104 Z2082 104),(zp false [6,29,63] [] 0 0 (by decide)),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u124 (R u92 (zu 59 1 [58,51,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1342,(zp false [17,63] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1529,(zp false [33,51] [40] 1 0 (by decide)),Z1529,Z1529⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,33,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 57 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1076,(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1076,Z1076⟩,⟨(R u104 Z1881 104),(zp false [5,17,51] [] 0 0 (by decide)),(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R (R (zl 54 1 [55,50,62,38,22] (by decide)) u87 87) u120 120)⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1208,(zp false [5,30] [46] 0 1 (by decide)),Z1208,Z1208⟩,⟨Z2178,(zp false [9,23,63] [] 0 0 (by decide)),Z2178,Z2178⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1383 u28 28),(zp false [20,24] [40] 1 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2328 109),(zp false [18,24,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 9 2 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1584,(zp false [3,5,51] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 62 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1109,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1109,Z1109⟩,⟨(R (R Z1966 u40 40) u54 54),(zp false [5,23,54] [] 0 0 (by decide)),(R (R Z1966 u40 40) u54 54),(R (R Z1966 u40 40) u54 54)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1267,(zp false [9,17] [40] 1 0 (by decide)),Z1267,Z1267⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,18,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u118 (zu 61 1 [63,53,29] (by decide)) 118)⟩,⟨⟨Z500,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z500,Z500⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [23,51] [40] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [18,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1622 u87 87) u96 96),(zp false [3,17,54] [] 0 0 (by decide)),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(zu 51 0 [55,35,19] (by decide)),(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),Z141,Z141⟩,⟨(R u118 Z1139 118),(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2017 u40 40),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u124 (zu 57 1 [59,41,25] (by decide)) 124)⟩,⟨⟨Z335,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z335,Z335⟩,⟨Z1314,(zp false [17,23] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨Z2242,(zp false [17,23,63] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1500,(zp false [24,57] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,51,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z931 u84 84),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1774,(zp false [3,23,24] [] 0 0 (by decide)),Z1774,Z1774⟩,(R u118 bk113.2.2.1.1.1 118),(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1008,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1863 u40 40),(zp false [3,57,63] [] 0 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1165,(zp false [5,9] [40] 1 0 (by decide)),Z1165,Z1165⟩,⟨(R (R (R u104 Z2099 104) u112 112) u120 120),(zp false [9,17,29] [] 0 0 (by decide)),(R (R (R u104 Z2099 104) u112 112) u120 120),(R (R (R u104 Z2099 104) u112 112) u120 120)⟩,(R u124 (R u92 (zu 59 1 [63,51,27] (by decide)) 92) 124)⟩,⟨⟨Z385,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z385,Z385⟩,⟨(R u92 Z1346 92),(zp false [18,29] [40] 1 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1539,(zp false [51,63] [40] 1 0 (by decide)),Z1539,Z1539⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,57,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1091 u87 87),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(zp false [5,18,51] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨Z262,(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u96 96) u120 120),Z262,Z262⟩,⟨Z1220,(zp false [5,63] [40] 1 0 (by decide)),Z1220,Z1220⟩,⟨Z2202,(zp false [9,29,30] [] 0 0 (by decide)),Z2202,Z2202⟩,bk109.2.2.1.2.1⟩,⟨⟨Z459,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84) u120 120),Z459,Z459⟩,⟨(R u92 Z1388 92),(zp false [20,33] [40] 1 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.2.1.1.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨Z776,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z776,Z776⟩,⟨Z1588,(zp false [3,6,23] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.2.2.1,(zp false [29,51,63] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1122,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1122,Z1122⟩,⟨(R u118 (R u104 Z1972 104) 118),(zp false [5,29,33] [] 0 0 (by decide)),(R u118 (R u104 Z1972 104) 118),(R u118 (R u104 Z1972 104) 118)⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [7,13,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1281,(zp false [9,24] [40] 1 0 (by decide)),Z1281,Z1281⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,18,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u118 (zu 61 1 [53,45,29] (by decide)) 118)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1468,(zp false [23,57] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [20,23,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [3,18,23] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u60 60),(zb 38 1 (by decide))⟩⟩,⟨⟨⟨Z163,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z163,Z163⟩,⟨Z1149,(zp false [3,9] [40] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z2022,(zp false [6,18,29] [] 0 0 (by decide)),Z2022,Z2022⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z348,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z348,Z348⟩,⟨Z1324,(zp false [17,29] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1513,(zp false [29,30] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk113.1.1.2.1.2.2,(zp false [23,24,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨Z941,(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z941,Z941⟩,⟨Z1781,(zp false [3,23,54] [] 0 0 (by decide)),Z1781,Z1781⟩,bk113.2.1.2.2.2.2,(zb 44 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 55 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1015 u28 28),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u104 Z1870 104),(zp false [5,6,63] [] 0 0 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1170,(zp false [5,20] [40] 1 0 (by decide)),Z1170,Z1170⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u104 Z392 104),(zp true [11,35,41] [] 0 0 (by decide)),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1352,(zp false [18,51] [40] 1 0 (by decide)),Z1352,Z1352⟩,⟨bk109.1.2.2.1.2,(zp false [18,23,24] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1554,(zp false [54,63] [46] 0 1 (by decide)),Z1554,Z1554⟩,⟨bk113.1.2.1.2.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 61 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1096,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1096,Z1096⟩,⟨bk109.1.1.2.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u40 40) u54 54)⟩,⟨⟨Z270,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z270,Z270⟩,⟨(R Z1227 u32 32),(zp false [6,20] [40] 1 0 (by decide)),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2206,(zp false [9,30,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54)⟩,⟨⟨Z475,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨(R u92 Z1394 92),(zp false [20,63] [40] 1 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1592,(zp false [3,9,23] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.1.2.1,(zp false [30,57,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1127,(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1127,Z1127⟩,⟨(R u104 Z1982 104),(zp false [5,29,63] [] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u60 60)⟩,⟨⟨Z320,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z320,Z320⟩,⟨Z1301,(zp false [9,54] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1489,(zp false [24,29] [40] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨Z894,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z894,Z894⟩,⟨Z1731,(zp false [3,18,54] [] 0 0 (by decide)),Z1731,Z1731⟩,(R u124 (zu 51 1 [49,59,35] (by decide)) 124),(zb 38 5 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [19,22] [32] 0 0 (by decide)) u84 84) u87 87),Z172,Z172⟩,⟨Z1153,(zp false [3,18] [46] 0 1 (by decide)),Z1153,Z1153⟩,⟨(R u104 Z2029 104),(zp false [6,20,51] [] 0 0 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨Z354,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R Z1328 u28 28),(zp false [17,51] [40] 1 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [17,29,54] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1517,(zp false [29,57] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk113.1.2.1.1.1,(zp false [23,29,33] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 22 0 (by decide))⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨bk43.1.1.2.2.1.2,(zp false [3,24,51] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(R u118 (zu 53 1 [52,37,21] (by decide)) 118),(zb 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z993,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z993,Z993⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R (R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118) u120 120)⟩,⟨⟨Z185,(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),Z185,Z185⟩,⟨Z1158,(zp false [3,29] [40] 1 0 (by decide)),Z1158,Z1158⟩,⟨Z2048,(zp false [6,29,30] [] 0 0 (by decide)),Z2048,Z2048⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1336 92),(zp false [17,63] [40] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk45.1.2.2.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112) u120 120)⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1526,(zp false [30,54] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨(R u113 Z2521 113),(zp false [23,30,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 55 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1065,Z1065⟩,⟨Z1877,(zp false [5,17,20] [] 0 0 (by decide)),Z1877,Z1877⟩,(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u87 87) u120 120)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1204,(zp false [5,29] [40] 1 0 (by decide)),Z1204,Z1204⟩,⟨Z2175,(zp false [9,20,63] [] 0 0 (by decide)),Z2175,Z2175⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1377,(zp false [18,63] [46] 0 1 (by decide)),Z1377,Z1377⟩,⟨bk109.1.2.1.2.1,(zp false [18,23,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z750,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z750,Z750⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [3,5,20] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 62 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1103,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1103,Z1103⟩,⟨Z1943,(zp false [5,23,30] [] 0 0 (by decide)),Z1943,Z1943⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z285,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z285,Z285⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(zp false [6,54] [40] 1 0 (by decide)),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u118 (zu 61 1 [60,53,29] (by decide)) 118)⟩,⟨⟨Z489,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),Z489,Z489⟩,⟨(R u92 Z1442 92),(zp false [23,30] [40] 1 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.2.1.2.2.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [3,17,24] [] 0 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(m.sepC 51 (by decide)),(zb 35 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u118 Z1134 118),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1989 118),(zp false [5,57,63] [] 0 0 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R u124 (zu 57 1 [59,61,25] (by decide)) 124)⟩,⟨⟨Z330,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z330,Z330⟩,⟨Z1307,(zp false [17,18] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1496,(zp false [24,33] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,30,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 19 4 (by decide))⟩,⟨⟨Z926,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z926,Z926⟩,⟨Z1768,(zp false [3,20,51] [] 0 0 (by decide)),Z1768,Z1768⟩,(R u118 bk113.2.2.1.2.1 118),(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1001,(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨(R Z1858 u40 40),(zp false [3,51,54] [] 0 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R (R u118 (zl 53 1 [55,49,61,37,21] (by decide)) 118) u120 120)⟩,⟨⟨(R Z192 u84 84),(R (R (zp true [22,55] [32] 0 1 (by decide)) u87 87) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1162,(zp false [3,57] [40] 1 0 (by decide)),Z1162,Z1162⟩,⟨(R u104 Z2088 104),(zp false [9,17,18] [] 0 0 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u124 (R u92 (zu 59 1 [57,63,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1343,(zp false [18,20] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk45.1.2.1.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1536,(zp false [33,63] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.2.1.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1077,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1077,Z1077⟩,⟨(R u104 Z1882 104),(zp false [5,17,63] [] 0 0 (by decide)),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(zu 55 0 [54,51,63] (by decide))⟩,⟨⟨Z244,(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),Z244,Z244⟩,⟨Z1211,(zp false [5,33] [40] 1 0 (by decide)),Z1211,Z1211⟩,⟨Z2180,(zp false [9,24,29] [] 0 0 (by decide)),Z2180,Z2180⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1384 u28 28),(zp false [20,29] [40] 1 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2329,(zp false [18,24,30] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1585,(zp false [3,5,63] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,33,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 62 5 (by decide)),Z87,Z87⟩,⟨Z1112,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1112,Z1112⟩,⟨(R (R Z1967 u40 40) u54 54),(zp false [5,23,63] [] 0 0 (by decide)),(R (R Z1967 u40 40) u54 54),(R (R Z1967 u40 40) u54 54)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1276,(zp false [9,18] [40] 1 0 (by decide)),Z1276,Z1276⟩,⟨(R u43 Z2225 43),(zp false [17,18,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨Z501,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z501,Z501⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [23,51] [40] 1 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,23,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u84 84) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [3,17,57] [] 0 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u60 60),(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),Z160,Z160⟩,⟨(R u118 Z1140 118),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2018 u40 40),(zp false [6,17,23] [] 0 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z341,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z341,Z341⟩,⟨Z1315,(zp false [17,23] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1503,(zp false [24,57] [46] 0 1 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1775,(zp false [3,23,29] [] 0 0 (by decide)),Z1775,Z1775⟩,bk113.2.2.2.1.1,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1011 u28 28),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u104 Z1864 104),(zp false [5,6,23] [] 0 0 (by decide)),(R u104 Z1864 104),(R u104 Z1864 104)⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.1,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1166,(zp false [5,17] [40] 1 0 (by decide)),Z1166,Z1166⟩,⟨(R (R (R u104 Z2100 104) u112 112) u120 120),(zp false [9,17,51] [] 0 0 (by decide)),(R (R (R u104 Z2100 104) u112 112) u120 120),(R (R (R u104 Z2100 104) u112 112) u120 120)⟩,(R u124 (R u92 (zu 59 1 [63,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u104 Z386 104),(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1347 92),(zp false [18,29] [46] 0 1 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u16 Z674 16),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1540 u32 32),(zp false [51,63] [46] 0 1 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [24,29,30] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 61 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1093,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1093,Z1093⟩,⟨bk45.1.1.2.2.1,(zp false [5,18,63] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40) u54 54)⟩,⟨⟨Z267,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),Z267,Z267⟩,⟨(R Z1222 u32 32),(zp false [6,9] [40] 1 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2203,(zp false [9,29,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z469,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z469,Z469⟩,⟨(R u92 Z1389 92),(zp false [20,51] [40] 1 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.2.1.2.2.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 11 3 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,(zp false [3,6,29] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.2.1.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1124,(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1124,Z1124⟩,⟨(R u118 Z1975 118),(zp false [5,29,51] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z299 u78 78),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,(zp false [9,29] [40] 1 0 (by decide)),Z1287,Z1287⟩,⟨bk107.2.1.1.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1471,(zp false [23,57] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [20,23,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u84 84) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,18,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u60 60),(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z164,Z164⟩,⟨Z1150,(zp false [3,17] [40] 1 0 (by decide)),Z1150,Z1150⟩,⟨(R u104 Z2025 104),(zp false [6,18,51] [] 0 0 (by decide)),(R u104 Z2025 104),(R u104 Z2025 104)⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1325,(zp false [17,29] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z589 u28 28),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1514,(zp false [29,33] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk113.1.1.2.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 21 1 (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z959,Z959⟩,⟨Z1782,(zp false [3,23,57] [] 0 0 (by decide)),Z1782,Z1782⟩,bk113.2.1.2.2.2.1,(zb 44 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 55 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1042,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1042,Z1042⟩,⟨Z1873,(zp false [5,9,29] [] 0 0 (by decide)),Z1873,Z1873⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1173,(zp false [5,20] [46] 0 1 (by decide)),Z1173,Z1173⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,18,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u104 Z395 104),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1353,(zp false [18,51] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk109.2.1.1.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z688,(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z688,Z688⟩,⟨Z1563,(zp false [57,63] [40] 1 0 (by decide)),Z1563,Z1563⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [24,29,63] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 61 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1097,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z1097,Z1097⟩,⟨bk109.1.1.2.1.2,(zp false [5,20,51] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (zl 55 0 [54,51,63,39,23] (by decide)) u40 40)⟩,⟨⟨Z272,(zp true [35,41] [32] 0 1 (by decide)),Z272,Z272⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(zp false [6,24] [40] 1 0 (by decide)),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z478,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z478,Z478⟩,⟨(R u92 Z1395 92),(zp false [23,24] [40] 1 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.2.1.2.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1610,(zp false [3,9,29] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.1.2.2,(zp false [33,54,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u118 Z1128 118),(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 (R u104 Z1983 104) 118),(zp false [5,30,63] [] 0 0 (by decide)),(R u118 (R u104 Z1983 104) 118),(R u118 (R u104 Z1983 104) 118)⟩,(R u124 (zu 57 1 [56,59,61] (by decide)) 124)⟩,⟨⟨Z321,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z321,Z321⟩,⟨Z1302,(zp false [9,57] [40] 1 0 (by decide)),Z1302,Z1302⟩,⟨bk107.1.2.2.1.1,(zp false [17,20,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1490,(zp false [24,29] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.1.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨Z904,(zp true [21,26,28] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1742,(zp false [3,18,63] [] 0 0 (by decide)),Z1742,Z1742⟩,(R (R (zl 51 1 [50,49,55,35,19] (by decide)) u84 84) u120 120),(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),Z176,Z176⟩,⟨Z1154,(zp false [3,20] [40] 1 0 (by decide)),Z1154,Z1154⟩,⟨(R u104 Z2032 104),(zp false [6,23,29] [] 0 0 (by decide)),(R u104 Z2032 104),(R u104 Z2032 104)⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1330 u28 28),(zp false [17,51] [46] 0 1 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.2.1.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1518,(zp false [29,57] [46] 0 1 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 22 2 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u118 (zu 53 1 [49,61,37] (by decide)) 118),(zb 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 48 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u87 87) u120 120),Z995,Z995⟩,⟨Z1833,(zp false [3,29,63] [] 0 0 (by decide)),Z1833,Z1833⟩,(R (R u118 (zl 53 1 [52,55,49,61,21] (by decide)) 118) u120 120)⟩,⟨⟨(R Z188 u84 84),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1159,(zp false [3,33] [40] 1 0 (by decide)),Z1159,Z1159⟩,⟨(R u104 Z2076 104),(zp false [6,29,51] [] 0 0 (by decide)),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u124 (R u92 (zu 59 1 [58,57,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1337 92),(zp false [17,63] [40] 1 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk45.2.1.1.1.1,(zp false [17,51,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1527,(zp false [30,54] [46] 0 1 (by decide)),Z1527,Z1527⟩,⟨Z2522,(zp false [23,30,63] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 57 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1067,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1067,Z1067⟩,⟨Z1879,(zp false [5,17,23] [] 0 0 (by decide)),Z1879,Z1879⟩,(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87) u120 120)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1205,(zp false [5,29] [46] 0 1 (by decide)),Z1205,Z1205⟩,⟨Z2176,(zp false [9,23,29] [] 0 0 (by decide)),Z2176,Z2176⟩,bk109.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1381 u28 28),(zp false [20,23] [40] 1 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [18,23,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z764,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z764,Z764⟩,⟨Z1572,(zp false [3,5,23] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1106,(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1106,Z1106⟩,⟨Z1950,(zp false [5,23,33] [] 0 0 (by decide)),Z1950,Z1950⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z286,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z286,Z286⟩,⟨Z1254,(zp false [6,57] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u118 (zu 61 1 [63,57,53] (by decide)) 118)⟩,⟨⟨Z495,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z495,Z495⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [23,30] [46] 0 1 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk109.2.1.2.1.2,(zp false [18,54,57] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R (R Z1620 u87 87) u96 96),(zp false [3,17,29] [] 0 0 (by decide)),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(zu 51 0 [50,55,19] (by decide)),(zb 36 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u118 Z1136 118),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1996,(zp false [6,9,23] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨Z331,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z331,Z331⟩,⟨Z1312,(zp false [17,20] [40] 1 0 (by decide)),Z1312,Z1312⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,23,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1498,(zp false [24,51] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨(R u49 Z2505 49),(zp false [20,33,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 19 5 (by decide))⟩,⟨⟨Z927,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z927,Z927⟩,⟨Z1771,(zp false [3,20,54] [] 0 0 (by decide)),Z1771,Z1771⟩,(R u118 bk113.2.2.1.1.2.2 118),(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1002,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1002,Z1002⟩,⟨Z1861,(zp false [3,51,57] [] 0 0 (by decide)),Z1861,Z1861⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z193 u84 84),(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1163,(zp false [3,63] [40] 1 0 (by decide)),Z1163,Z1163⟩,⟨(R (R (R u104 Z2096 104) u112 112) u120 120),(zp false [9,17,23] [] 0 0 (by decide)),(R (R (R u104 Z2096 104) u112 112) u120 120),(R (R (R u104 Z2096 104) u112 112) u120 120)⟩,(R u124 (R u92 (zu 59 1 [57,51,27] (by decide)) 92) 124)⟩,⟨⟨Z380,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z380,Z380⟩,⟨(R u92 Z1344 92),(zp false [18,23] [40] 1 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1537,(zp false [33,63] [46] 0 1 (by decide)),Z1537,Z1537⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,51,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 8 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1089 u87 87),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1883,(zp false [5,18,23] [] 0 0 (by decide)),Z1883,Z1883⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨Z247,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),Z247,Z247⟩,⟨Z1214,(zp false [5,54] [40] 1 0 (by decide)),Z1214,Z1214⟩,⟨Z2200,(zp false [9,24,57] [] 0 0 (by decide)),Z2200,Z2200⟩,bk109.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1385 u28 28),(zp false [20,29] [46] 0 1 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1586,(zp false [3,6,17] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [7,11] [32] 0 1 (by decide)),Z88,Z88⟩,⟨(R Z1119 u54 54),(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1968 u54 54),(zp false [5,24,63] [] 0 0 (by decide)),(R Z1968 u54 54),(R Z1968 u54 54)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z296,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z296,Z296⟩,⟨Z1278,(zp false [9,20] [40] 1 0 (by decide)),Z1278,Z1278⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u118 (zu 61 1 [57,53,45] (by decide)) 118)⟩,⟨⟨Z505,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1466,(zp false [23,51] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,23,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1624 u87 87),(zp false [3,17,63] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u60 60),(zb 37 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z161,Z161⟩,⟨(R u118 Z1141 118),(zp false [3,5] [40] 1 0 (by decide)),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2020 u40 40),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z344,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z344,Z344⟩,⟨Z1316,(zp false [17,24] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1506,(zp false [24,63] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,57,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 3 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1778,(zp false [3,23,30] [] 0 0 (by decide)),Z1778,Z1778⟩,bk113.2.2.1.2.2.2,(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 54 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1012,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1012,Z1012⟩,⟨Z1866,(zp false [5,6,29] [] 0 0 (by decide)),Z1866,Z1866⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1167,(zp false [5,17] [46] 0 1 (by decide)),Z1167,Z1167⟩,⟨(R (R (R u104 Z2101 104) u112 112) u120 120),(zp false [9,17,57] [] 0 0 (by decide)),(R (R (R u104 Z2101 104) u112 112) u120 120),(R (R (R u104 Z2101 104) u112 112) u120 120)⟩,(R u124 (R u92 (zu 59 1 [51,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u104 Z389 104),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u92 Z1348 92),(zp false [18,30] [40] 1 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk109.1.2.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,(zp false [54,57] [40] 1 0 (by decide)),Z1550,Z1550⟩,⟨bk113.1.2.2.1.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 61 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1094 u87 87),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk45.1.1.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(R (zl 55 0 [54,53,51,63,23] (by decide)) u54 54)⟩,⟨⟨Z268,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),Z268,Z268⟩,⟨(R Z1223 u32 32),(zp false [6,17] [40] 1 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2204,(zp false [9,29,57] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z471,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z471,Z471⟩,⟨(R u92 Z1391 92),(zp false [20,54] [40] 1 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u16 Z779 16),(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,(zp false [3,6,51] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.2.1.1,(zp false [29,57,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u118 Z1125 118),(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1979 118),(zp false [5,29,54] [] 0 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u60 60)⟩,⟨⟨Z300,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z300,Z300⟩,⟨Z1290,(zp false [9,30] [40] 1 0 (by decide)),Z1290,Z1290⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z509,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z509,Z509⟩,⟨Z1477,(zp false [23,63] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [20,24,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,18,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u60 60),(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z166,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),Z166,Z166⟩,⟨Z1151,(zp false [3,17] [46] 0 1 (by decide)),Z1151,Z1151⟩,⟨(R u104 Z2026 104),(zp false [6,18,63] [] 0 0 (by decide)),(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1326,(zp false [17,30] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1515,(zp false [29,51] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.1.2.1.2.1,(zp false [23,24,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 21 3 (by decide))⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1784,(zp false [3,23,63] [] 0 0 (by decide)),Z1784,Z1784⟩,(R u118 (zu 53 1 [52,61,37] (by decide)) 118),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1044,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1044,Z1044⟩,⟨(R u104 Z1874 104),(zp false [5,9,33] [] 0 0 (by decide)),(R u104 Z1874 104),(R u104 Z1874 104)⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1174,(zp false [5,23] [40] 1 0 (by decide)),Z1174,Z1174⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,18,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u104 Z398 104),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1358,(zp false [18,54] [40] 1 0 (by decide)),Z1358,Z1358⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨Z696,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96) u120 120),Z696,Z696⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [57,63] [46] 0 1 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [24,30,63] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1098,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1098,Z1098⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u40 40) u54 54)⟩,⟨⟨Z273,(zp true [35,61] [32] 0 1 (by decide)),Z273,Z273⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(zp false [6,29] [40] 1 0 (by decide)),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,51,63] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54)⟩,⟨⟨Z480,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨Z1397,(zp false [23,24] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk45.2.1.2.1.1,(zp false [18,30,63] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1611,(zp false [3,17,18] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.1.2.2.2,(zp false [51,57,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u118 Z1130 118),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 (R u104 Z1985 104) 118),(zp false [5,33,51] [] 0 0 (by decide)),(R u118 (R u104 Z1985 104) 118),(R u118 (R u104 Z1985 104) 118)⟩,(R u124 (zu 57 1 [56,59,25] (by decide)) 124)⟩,⟨⟨Z322,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z322,Z322⟩,⟨Z1304,(zp false [9,63] [40] 1 0 (by decide)),Z1304,Z1304⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1493,(zp false [24,29] [46] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 19 0 (by decide))⟩,⟨⟨Z906,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z906,Z906⟩,⟨Z1754,(zp false [3,20,23] [] 0 0 (by decide)),Z1754,Z1754⟩,(m.sepC 52 (by decide)),(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96),Z178,Z178⟩,⟨Z1155,(zp false [3,23] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨Z2035,(zp false [6,23,57] [] 0 0 (by decide)),Z2035,Z2035⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z356,(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z356,Z356⟩,⟨(R Z1333 u28 28),(zp false [17,54] [40] 1 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [17,29,63] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1519,(zp false [29,63] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,24,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R u118 (zu 53 1 [49,61,21] (by decide)) 118),(zb 47 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
