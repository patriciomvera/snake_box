import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s10447 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14564270233) (lf 327708) (lf 77978150488493595035746308)) (node (lf 1225023080250851340) (lf 68726792233005) (lf 917600) (lf 1225023080250851340)) (node (lf 10847144904496058220550) (lf 3391829) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 1032227) (lf 13893214411) (lf 13893214411))) (node (node (lf 11074084997) (lf 6510321741) (lf 900806794409476126) (lf 11074084997)) (node (lf 954846693886673028) (lf 68727329300533) (lf 129751499767816) (lf 954846693886673028)) (node (lf 1368207) (lf 3375473) (lf 1368207) (lf 1368207)) (node (lf 12322920481182758551622) (lf 112155286634512) (lf 12322920481182758551622) (lf 12322920481182758551622))) (node (node (lf 110511187370119) (lf 1892581) (lf 14227767340) (lf 110511187370119)) (node (lf 118757524668552) (lf 1711436585663037532) (lf 129753378816036) (lf 118757524668552)) (node (lf 102816283967642) (lf 3383707) (lf 102816283967642) (lf 102816283967642)) (node (lf 53331750395921) (lf 102263037575184) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 9463480452) (lf 7449927719) (lf 112162668904506) (lf 9463480452)) (node (lf 1288046537603203086) (lf 3522847) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8412634141899923931268) (lf 107212987826206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729159) (lf 927825091356885016) (lf 729159) (lf 729159)))) (node (node (node (lf 1597573) (lf 761883) (lf 10603560990) (lf 1597573)) (node (lf 12013707411) (lf 15906717900) (lf 1032304) (lf 12013707411)) (node (lf 7046766631) (lf 3375457) (lf 7046766631) (lf 7046766631)) (node (lf 100344237589254090412032012) (lf 112163273277516) (lf 100344237589254090412032012) (lf 100344237589254090412032012))) (node (node (lf 11074183301) (lf 8389369933) (lf 917544) (lf 11074183301)) (node (lf 2080579607) (lf 13724936101521842143284) (lf 114358336749576) (lf 2080579607)) (node (lf 11289920815357093109794) (lf 3277173) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1071971074416656582) (lf 360464) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 109961364447364) (lf 1892547) (lf 1032236) (lf 109961364447364)) (node (lf 1946378251) (lf 3522833) (lf 1392682) (lf 1946378251)) (node (lf 565315) (lf 1597456) (lf 565315) (lf 565315)) (node (lf 62127843385361) (lf 113258019799056) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 1171471) (lf 108807456308923179341512744) (lf 12483264570) (lf 1171471)) (node (lf 10671538318) (lf 3350935) (lf 10671538318) (lf 10671538318)) (node (lf 13893181639) (lf 112163272884268) (lf 13893181639) (lf 13893181639)) (node (lf 974871) (lf 116558433779736) (lf 974871) (lf 974871)))) (node (node (node (lf 1204363) (lf 1558312547454107674) (lf 810734800788160542) (lf 1204363)) (node (lf 46731190542357) (lf 69826572574799) (lf 102263038017594) (lf 46731190542357)) (node (lf 12550758539) (lf 3490145) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 10200743952) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 9597689991) (lf 1585320401323098192) (lf 112157702848552) (lf 9597689991)) (node (lf 10671546515) (lf 135256306680024) (lf 97865930522636) (lf 10671546515)) (node (lf 3557187621) (lf 3375485) (lf 3557187621) (lf 3557187621)) (node (lf 1071970524325265550) (lf 98963563118608) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 13624254603) (lf 7852564549) (lf 112162266251316) (lf 13624254603)) (node (lf 12550627475) (lf 3391773) (lf 1900648) (lf 12550627475)) (node (lf 1613893) (lf 1597468) (lf 1613893) (lf 1613893)) (node (lf 14027440328) (lf 711652306961285144) (lf 14027440328) (lf 14027440328))) (node (node (lf 10671480967) (lf 16040960235) (lf 13690994764) (lf 10671480967)) (node (lf 1351843) (lf 3293509) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 14228414548) (lf 57729259970569) (lf 57729259970569)) (node (lf 6510288981) (lf 900803495874592792) (lf 6510288981) (lf 6510288981)))) (node (node (node (lf 4630683653) (lf 2056395) (lf 10603986974) (lf 4630683653)) (node (lf 117108257235077) (lf 1657386792662171728) (lf 113258019946574) (lf 117108257235077)) (node (lf 59926403915789) (lf 3178857) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 10603446288) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 13745036271621) (lf 193520556769360) (lf 12482723884) (lf 13745036271621)) (node (lf 84122707067016) (lf 14020088513050675347548) (lf 130851816718356) (lf 84122707067016)) (node (lf 134152566636692) (lf 3473789) (lf 134152566636692) (lf 134152566636692)) (node (lf 62128917192783) (lf 786448) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 24740957921293) (lf 15906676901) (lf 12080627764) (lf 24740957921293)) (node (lf 1279072873654468628) (lf 3522845) (lf 129756331606096) (lf 1279072873654468628)) (node (lf 125908377215173) (lf 13087260700) (lf 125908377215173) (lf 125908377215173)) (node (lf 1098999269854716100) (lf 900803493189976088) (lf 1098999269854716100) (lf 1098999269854716100))) (node (node (lf 44531361898509) (lf 68727060930667) (lf 14227865684) (lf 44531361898509)) (node (lf 98967120789636) (lf 3457357) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560226109437932765320) (lf 917539) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 5973286937) (lf 927825093638864920) (lf 5973286937) (lf 5973286937))))) (node (node (node (node (lf 1106053) (lf 1777817) (lf 360476) (lf 1106053)) (node (lf 1225023080250851336) (lf 130307833233612) (lf 1015904) (lf 1225023080250851336)) (node (lf 126455045701766) (lf 3424597) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893197963) (lf 1032259) (lf 13893197963) (lf 13893197963))) (node (node (lf 10000375941) (lf 8389402717) (lf 360488) (lf 10000375941)) (node (lf 954862087250813074) (lf 68727329169461) (lf 130851011411976) (lf 954862087250813074)) (node (lf 1958055) (lf 3482023) (lf 1958055) (lf 1958055)) (node (lf 12322785372643846045710) (lf 113254932480016) (lf 12322785372643846045710) (lf 12322785372643846045710))) (node (node (lf 900803497552822404) (lf 1925349) (lf 786476) (lf 900803497552822404)) (node (lf 1269787) (lf 1720444884832141422) (lf 1359910) (lf 1269787)) (node (lf 137451504287914) (lf 3473791) (lf 137451504287914) (lf 137451504287914)) (node (lf 62127843418129) (lf 109959484866576) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 112159649513604) (lf 15638257831) (lf 113262180548666) (lf 112159649513604)) (node (lf 87421510402190) (lf 3162407) (lf 87421510402190) (lf 87421510402190)) (node (lf 1630279) (lf 107212987940894) (lf 1630279) (lf 1630279)) (node (lf 729111) (lf 83570400264216) (lf 729111) (lf 729111)))) (node (node (node (lf 1138823) (lf 1007691) (lf 918821190502809630) (lf 1138823)) (node (lf 801725406134829203) (lf 15906668748) (lf 1032316) (lf 801725406134829203)) (node (lf 2751766537) (lf 3408225) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947084) (lf 13087244384) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 13221666949) (lf 6241755165) (lf 109957605818408) (lf 13221666949)) (node (lf 10268893331) (lf 16443547861) (lf 1146892) (lf 10268893331)) (node (lf 102816485367955) (lf 3449251) (lf 102816485367955) (lf 102816485367955)) (node (lf 936862535504150670) (lf 8456077328) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 9597722763) (lf 1925315) (lf 112158642372652) (lf 9597722763)) (node (lf 3959660571) (lf 3375385) (lf 1458226) (lf 3959660571)) (node (lf 1614019) (lf 13087473688) (lf 1614019) (lf 1614019)) (node (lf 62128917192721) (lf 7516979216) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 43432789811215) (lf 13282160193960348811304) (lf 12483280954) (lf 43432789811215)) (node (lf 87421510402190) (lf 3547567) (lf 87421510402190) (lf 87421510402190)) (node (lf 13893165191) (lf 13087146028) (lf 13893165191) (lf 13893165191)) (node (lf 1777863) (lf 10201333784) (lf 1777863) (lf 1777863)))) (node (node (node (lf 1597579) (lf 1810635) (lf 102265185058846) (lf 1597579)) (node (lf 46732801187861) (lf 131407344877774) (lf 109959619412040) (lf 46732801187861)) (node (lf 24741897609229) (lf 3514795) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 918817891967762448) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 11208302727) (lf 1585320401323098192) (lf 113256140750888) (lf 11208302727)) (node (lf 1253401) (lf 2056315) (lf 1163278) (lf 1253401)) (node (lf 7852171301) (lf 3391869) (lf 7852171301) (lf 7852171301)) (node (lf 1712209) (lf 12482723856) (lf 1712209) (lf 1712209))) (node (node (lf 10403045515) (lf 15906709733) (lf 12080382004) (lf 10403045515)) (node (lf 12550627467) (lf 3440925) (lf 1933420) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 13087014940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 64327135043605) (lf 86871619387416) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 113810124955783) (lf 16846266603) (lf 13691125836) (lf 113810124955783)) (node (lf 1368227) (lf 3342661) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 14228676692) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 5973385241) (lf 900803496814116888) (lf 5973385241) (lf 5973385241)))) (node (node (node (lf 4630814725) (lf 2056347) (lf 10604118046) (lf 4630814725)) (node (lf 117110136316053) (lf 7852679219) (lf 8456732784) (lf 117110136316053)) (node (lf 1400999) (lf 3211625) (lf 1400999) (lf 1400999)) (node (lf 8707800064226900869260) (lf 837756396002066448) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 22541666230281) (lf 843877) (lf 13422362668) (lf 22541666230281)) (node (lf 118757524684948) (lf 1711436586065756268) (lf 91270471270436) (lf 118757524684948)) (node (lf 3557105689) (lf 3506557) (lf 3557105689) (lf 3557105689)) (node (lf 53331750412305) (lf 917520) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 42333143965709) (lf 16443547813) (lf 927840485727911988) (lf 42333143965709)) (node (lf 1279072873654468620) (lf 3359007) (lf 129757942218856) (lf 1279072873654468620)) (node (lf 117111478853765) (lf 10940039198) (lf 117111478853765) (lf 117111478853765)) (node (lf 990910679573102740) (lf 83570400231448) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 44531361898505) (lf 68727060930637) (lf 14227996756) (lf 44531361898505)) (node (lf 125356406513826) (lf 3359055) (lf 125356406513826) (lf 125356406513826)) (node (lf 8560262142083443753096) (lf 1335408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 14564368585) (lf 83571206127640) (lf 14564368585) (lf 14564368585))))) (node (node (node (node (lf 1138821) (lf 761931) (lf 14227767324) (lf 1138821)) (node (lf 1225023080250834952) (lf 15906717924) (lf 1032288) (lf 1225023080250834952)) (node (lf 2751782949) (lf 3391835) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1597566) (lf 1679437) (lf 1679437))) (node (node (lf 11074117765) (lf 6510321693) (lf 927840484519739432) (lf 11074117765)) (node (lf 954862087250813060) (lf 13724936101522781798452) (lf 90169080578056) (lf 954862087250813060)) (node (lf 1958031) (lf 3506545) (lf 1958031) (lf 1958031)) (node (lf 12322920481182758551566) (lf 6442778640) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 109960357789828) (lf 1876163) (lf 917548) (lf 109960357789828)) (node (lf 2080612379) (lf 3293443) (lf 127554489745446) (lf 2080612379)) (node (lf 137451504222362) (lf 3539327) (lf 137451504222362) (lf 137451504222362)) (node (lf 62128917192777) (lf 112156629106704) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 13691363466) (lf 62129453998121) (lf 116560715481146) (lf 13691363466)) (node (lf 10671571094) (lf 3162419) (lf 10671571094) (lf 10671571094)) (node (lf 5302198343) (lf 1597480) (lf 5302198343) (lf 5302198343)) (node (lf 974919) (lf 83571339788312) (lf 974919) (lf 974919)))) (node (node (node (lf 1204359) (lf 614427) (lf 927828389891768350) (lf 1204359)) (node (lf 1220629) (lf 1957999) (lf 7600959380553625829434) (lf 1220629)) (node (lf 7046766629) (lf 3440993) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 13087244400) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 13221798021) (lf 8389369885) (lf 109958679560232) (lf 13221798021)) (node (lf 10671562903) (lf 16443416757) (lf 130851279847436) (lf 10671562903)) (node (lf 837768498751226002) (lf 3187075) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1071971074416656526) (lf 837768490630152208) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 10403029131) (lf 7047258181) (lf 113258154016812) (lf 10403029131)) (node (lf 10671579283) (lf 3408153) (lf 1605700) (lf 10671579283)) (node (lf 1630403) (lf 107212987154460) (lf 1630403) (lf 1630403)) (node (lf 114912858317001) (lf 8322285584) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 10671480971) (lf 13282160193960214593576) (lf 13422690376) (lf 10671480971)) (node (lf 319523) (lf 3195205) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 13087752250) (lf 1646665) (lf 1646665)) (node (lf 1777815) (lf 10201464856) (lf 1777815) (lf 1777815)))) (node (node (node (lf 1597587) (lf 2056413) (lf 112160789856286) (lf 1597587)) (node (lf 99516071190675) (lf 62129856946257) (lf 109959619510344) (lf 99516071190675)) (node (lf 59926403964965) (lf 3539297) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 83570400100368) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 1122313) (lf 193520556802136) (lf 8456732712) (lf 1122313)) (node (lf 1677893641) (lf 8523849851) (lf 130851414065166) (lf 1677893641)) (node (lf 7852171285) (lf 3416479) (lf 7852171285) (lf 7852171285)) (node (lf 44535523155985) (lf 13690830864) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 1155085) (lf 15638241445) (lf 12080513076) (lf 1155085)) (node (lf 1279038238836817932) (lf 3473693) (lf 1949806) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 13087146012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12544200349672429617172) (lf 711652311524687896) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 13892837519) (lf 15906726059) (lf 13691240524) (lf 13892837519)) (node (lf 1400995) (lf 3424585) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1335392) (lf 128107132035269) (lf 128107132035269)) (node (lf 6510288969) (lf 918817894384107544) (lf 6510288969) (lf 6510288969)))) (node (node (node (lf 9463472261) (lf 137453719077018) (lf 10604216350) (lf 9463472261)) (node (lf 117110136283269) (lf 2007157) (lf 76974940848136) (lf 117110136283269)) (node (lf 1400975) (lf 3309929) (lf 1400975) (lf 1400975)) (node (lf 8707854109071898083468) (lf 86869874556944) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 40133852274697) (lf 942183) (lf 13690830892) (lf 40133852274697)) (node (lf 972861642219094152) (lf 1711436586065756252) (lf 1343524) (lf 972861642219094152)) (node (lf 20938391592) (lf 3539325) (lf 20938391592) (lf 20938391592)) (node (lf 62127843434513) (lf 1015824) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 42334217707533) (lf 15369543845) (lf 98964503232564) (lf 42334217707533)) (node (lf 10478164980977407000588) (lf 3408159) (lf 91270471270436) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 13087522846) (lf 125908377247941) (lf 125908377247941)) (node (lf 1098999269854716052) (lf 10200907800) (lf 1098999269854716052) (lf 1098999269854716052))) (node (node (lf 44531361882121) (lf 68727060930605) (lf 14228095060) (lf 44531361882121)) (node (lf 125355399856260) (lf 3457359) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 917571) (lf 1663051) (lf 1663051)) (node (lf 1777877) (lf 83571340345368) (lf 1777877) (lf 1777877))))) (node (node (node (node (lf 1204357) (lf 1007709) (lf 917532) (lf 1204357)) (node (lf 10403094675) (lf 130307833233612) (lf 1015920) (lf 10403094675)) (node (lf 2751782921) (lf 3318163) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947140) (lf 112163273179212) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 13221601413) (lf 6241820701) (lf 786472) (lf 13221601413)) (node (lf 1237015) (lf 13724904574675183108148) (lf 91268592222216) (lf 1237015)) (node (lf 130853293572238) (lf 3178869) (lf 130853293572238) (lf 130853293572238)) (node (lf 12322920481182758518798) (lf 7516520464) (lf 12322920481182758518798) (lf 12322920481182758518798))) (node (node (lf 109961364447366) (lf 1925351) (lf 1015852) (lf 109961364447366)) (node (lf 1946378259) (lf 3326211) (lf 129753513033766) (lf 1946378259)) (node (lf 8523309087) (lf 1335312) (lf 8523309087) (lf 8523309087)) (node (lf 53331750363153) (lf 112158508154896) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 13691363460) (lf 13282160193960349040712) (lf 12483166266) (lf 13691363460)) (node (lf 10671571086) (lf 3178809) (lf 10671571086) (lf 10671571086)) (node (lf 5302181895) (lf 1597484) (lf 5302181895) (lf 5302181895)) (node (lf 581655) (lf 98966247473176) (lf 581655) (lf 581655)))) (node (node (node (lf 1597575) (lf 1007643) (lf 86869874671646) (lf 1597575)) (node (lf 29139004497941) (lf 62129856897103) (lf 918836587021303866) (lf 29139004497941)) (node (lf 7046766601) (lf 3473761) (lf 7046766601) (lf 7046766601)) (node (lf 130306960662733) (lf 13087260796) (lf 130306960662733) (lf 130306960662733))) (node (node (lf 2617368583) (lf 14832804045) (lf 112156629106728) (lf 2617368583)) (node (lf 10268893319) (lf 2007273) (lf 90169349013516) (lf 10268893319)) (node (lf 1482805) (lf 3219847) (lf 1482805) (lf 1482805)) (node (lf 1071971074416623758) (lf 918833285130780688) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 11476770955) (lf 7315693637) (lf 102266661453876) (lf 11476770955)) (node (lf 12550660251) (lf 3424537) (lf 1704016) (lf 12550660251)) (node (lf 1663171) (lf 1335324) (lf 1663171) (lf 1663171)) (node (lf 14027440332) (lf 8456732688) (lf 14027440332) (lf 14027440332))) (node (node (lf 113810124955787) (lf 128108541542600) (lf 13422805064) (lf 113810124955787)) (node (lf 417827) (lf 3260741) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 13826023502) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023623) (lf 10201563160) (lf 2023623) (lf 2023623)))) (node (node (node (lf 7158066364012550996100) (lf 1810587) (lf 116558836432926) (lf 7158066364012550996100)) (node (lf 117110136283283) (lf 62129856913489) (lf 112158642667596) (lf 117110136283283)) (node (lf 59926403964941) (lf 3309923) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 86864371630096) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 13745036271623) (lf 193520556802128) (lf 12080021548) (lf 13745036271623)) (node (lf 10330573011789929414664) (lf 8389615675) (lf 1212436) (lf 10330573011789929414664)) (node (lf 99517816152213) (lf 3441021) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 14227767312) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 15944059559941) (lf 16443613413) (lf 12080611380) (lf 15944059559941)) (node (lf 10478164980977407000588) (lf 3490077) (lf 1998964) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 13087244316) (lf 117111747322053) (lf 117111747322053)) (node (lf 12544308438262711230484) (lf 10200875032) (lf 12544308438262711230484) (lf 12544308438262711230484))) (node (node (lf 9346855575561) (lf 1941613) (lf 13825343566) (lf 9346855575561)) (node (lf 1466531) (lf 3391821) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 1597536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6510288921) (lf 918817895189413912) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 10000343173) (lf 6510321749) (lf 7527109338470707314718) (lf 10000343173)) (node (lf 810731505810817156) (lf 68727329415221) (lf 1114120) (lf 810731505810817156)) (node (lf 1958059) (lf 3285391) (lf 1958059) (lf 1958059)) (node (lf 61028331806735) (lf 109955994943504) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 40134926016521) (lf 106994141370981130044981282) (lf 13825065004) (lf 40134926016521)) (node (lf 118757524684936) (lf 1711436586065690716) (lf 127554355527716) (lf 118757524684936)) (node (lf 3959840811) (lf 3359103) (lf 3959840811) (lf 3959840811)) (node (lf 62128917192781) (lf 1032208) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 42334217805837) (lf 7449944167) (lf 109963645616186) (lf 42334217805837)) (node (lf 1279072873654419468) (lf 3473695) (lf 134154378182736) (lf 1279072873654419468)) (node (lf 117111747289221) (lf 954870333990141982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1098997070629994644) (lf 918817891967926296) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 10035389073414974177288) (lf 62129722466349) (lf 14228111444) (lf 10035389073414974177288)) (node (lf 1026919682161262724) (lf 3539279) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302231115) (lf 1597552) (lf 5302231115) (lf 5302231115)) (node (lf 14564368537) (lf 83571340443672) (lf 14564368537) (lf 14564368537))))))
set_option maxRecDepth 524288 in
private def p10447 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbfc0d2444d80f208da167c2cf016d0a1613a8284885b0ad415f431b828604940e642ed83fa13da05ec22305dd010602080bc835b06040d64269856e084613e82be83b7072c0dd847682bf057c0ed41e780d613d20a4c26902920bb418d41d780d613ac0f381a6839b06040e6851c830700f4041405181c213ac10482fb06120142088c2df02f60bf4184818281a708942908526802f034c088801682cf02440eb411582ce084204ac1150991022e04a808a8283140c0ee40f781ee03d40a0440f86160bc405242ff85fe0b840704387845a0a041ad836b8a0a0afa1b4c29d03bd0d76295852e848f091c14240d1825a08c2045c0d101150d6e115805f01b50d4602c80da869f088c11a41878452061a181c50501b50b5602d82d50a6d06d61148532835706d40d5425d836a068a077c24101dd03c601480f084b7096c12e42c1863e13ca14cc3a7007a10b202ec333058e08a4140805c82b307ec0ac4207840e1462095c40f089a01ac1d540ab84fe0a62045c12b0156022a10fc351069e005a0eac35b06ba005a0d7c2290a6905ae0f8821f03a9019e0d781ad02d6019a0c6c1c1031a0b040db42d385a6083c181408782fe021a187c30f04f60a041b5430f870e09f41b442c185d20c3a15dc1fd03b50a1e15884ed0a0d018e15d82070581000e001800b00c50986012850c84ab095412ec02501f904fe12a8021804203f2077c247050d00ce01980f2805f097401740ed827e03ba017c02f04c203b2293c0c5044a035a0dbc1f10a4d05961688236810f05940db81a280a7021c02980168a1b096407e44e38a1a100a1c9c2c90629086602d808481f7096c07d404d809a0caa06fc52b0a0d008e026802300c1035606a820901bd065e0cb81c103960fd20cbc395037e0e4a0c1c1a5040a08ca073c2210465039618582c705e20894271402d805200b40ed402b83b20774015809e80cf060c00b402783f6019a011c023004e076a02ec2b900ba1462067c219032d033606780e68163033405880e482a70a8c0a9426d843e09b229cc30b09f114d613d85348a6f016c11580da8a6b0adc15f453385020afa298c25b01e114be065822d01b5144e0e58236814b089428940a3814a001c051452d8382016c278423f80ea050a000c149047e000216dc27505b514ae27684f88a530c5416480828a4f087c11944eb80d613ac0d2452580d60382291c00301e5148627682348a3f012c030451d82d206a228dc30b05f30bc419982f88a33082c0c54517867604b411b406d80da01c400b4515830206c227fc0ad017d13d614881a7034a079c275c20d01c1062602d8188866b0a3416142d583160ba416a432f856a0b0a0c4c22b05e20b1c06b820d03110cae0118060828b082c161411182220512075c0cf01d5010e00f80428023004404f4323853a0caa12bc25705090c5e05480c501c10c4e1128235018a0c240bd80e0860b0b0c0f480b683ab0754135830b04650be628782bc858b06040d44211858a084217bc22d09e50ac6112805083df07bc1584187830e082c15f42f3811a13da0aec15d03b1054e10f84ea825308b427f40ef81de04a20a4c14902a50b5e18982d685db0cbc17642e986460be2080c33502010b1e19a82f6847f0ba41794211862e08fa080c30504210006163800081db03b4080410383f608bc27a40ff815a0392044c0f7011103c607880fe81f703c407d40fd81e203f2079c0f302050c0e1518302809308b402442d385460b4a181c22d0605144e06280d88a170ad411682bc86070af4049830285a708b416944fd81e213f2195c08d03b90bd619582f485d70c5402482d985d60b620acc1d909ea05641434307844e142a169c09305a50b160008307058914361d4805b08790b46185833505a2036a1a0c22b0a190b2617582c885f70d0417d4511803a0182287c20f040e0362286c05b01bd142e04880d88a1301dc06d4097813a025c00b4507819613fa10ec1810439141616b83130675140e04680d885fb0c8c17e44e389c6083406d450181360772118c1f5038a08c2254c1c7007a12a227fc08f01b113f612a80fa89f707d40e3823289f3089419b42e185d60b82099c4d7026612f2167c30d04df0cac167425384a609ba27bc22f03b913d60ab81d88623094c142412d86260c42044c0890259012606580d8808f011c001804889e70adc15e433f86820cfa19bc1f704690cce19a833286070cdc18181d6865b080c196430386560c0a275c1f104db075c13684e485a7075c181832b05a60362196c0ad01750ca615e8235063f13ac199430189da0362178c33505a10bbe15a82bc85cb02b42734067845e055c0ed406580ca001403342e3860e0bc20aac14903a60552069c0d301a2005a16dc25905090a2e19682e485130bbc18f832884bb0cb4171421381e200b412e80fe82c3052c016825d02c1067601480f981e203e20cdc19d0426066a121c0f1005a097407e42018512090c145417b86820b6a0bcc17b03d605e205ec201017909b6185826b866a0c0211dc26d047609aa278c22501ae13be11984ed85a213ae19a830a835705fc0c4414382d206040e681aa818305a40d740b9818207b405c41418286086c0a044e98162033407544e7819e0392272c1f1043e08d2271c22103820622270c1cb03ee08e2028c1f70461013602680510439) (ReplayFast.packedGroup 6 0xe3414881a10156111a007c24504960a0c0e7836f069206ec18784d880130d24028836f00120e140eb829102d10026007801300e6002400a81d480e70b9403940518696014403981f706de06ec00480150026003c0a2809f04660c3413780a102aa087a050c4e7014e02dc01d836480a30dbc0048015013e0284028834d06be0244088405183ee06ec0a28233061205ec02880a90a4a03141aa829106b101ce039836c82230d8c1b7824b04920a4c09d8360813f052c004801503fa08bc0ec809f00d708bc15d4051815201ac0dd811100a1058e046829d045a012416c833d09e501ce1bb836f069206ec00480150026003c10f807306cd05560488372828b05141a9822d07150516111822506ad04ee14884b8813f0ab404f40ed855a07fc07640d781ae12f209bc225050d049627c808f0a35045e0e58072822704b41344095812a069a07cc05b034e13b406a40ed8136077a06dc09b00b900b60168530812b13b429b4087898a043425d40618552129a005c095097a002c12184cc804b07fc0ec4019803a147a005c277012a12f40438025099203e412a825b09a2036c25b84d7025e002c00c824f00c20a2415382e304fa08f418e826681b7096c26b802504aa134407c812f026e132c06d800b82da05c4005849e81b70a6c12780ed022609f415280db064d044e11d82670212097c261812309a903b614d831901b70a2c076406180320552005c00b00c1021e04384aa81af025426940978992044c25e408789a6045c264407d8486077a039c225019601640b2406f85c20d1416f82fd00d60a440a2403d845a14ca01cc35b041e06d2000c03d08aa120401c8001080e05a41f683bb044a07dc27c830b04d6059c23d82ad02c500f60b483ed027610a201cc40702d20fb41dd848105620c2c178803908aa023c16280d4807300f4000816907da101c240822503ee0ac4185826b02ce11ec01c8473045e0c3413782f107760dec1bf807d08ce021c156818909be03ac123806f00e5021e240816907da101c158830b000208940fb826b02ce11ec01c805d08e501f6203822501960364046805d855a0bb201ec16907da101c24082b106160bc411283bb0836031416280da80730eec203800102d20fb424082b10616121c02e84448003101c0b483ed0776000420d80a9018a00e401e8481044a0ac4184830b02f60bc428480e0807b0eec203803d08e6016c11580390002106c062816907da120416882b0807b000420d803900fa11ec0b483ed01520a74081846d03f200f405b807f811a025a01ec039080e05a401e83ec80fb101c0b483ed015202440f980b7007b09bc18682b1090100e62038001083603140b483ed01520a741dd803d007211ec04881f3016e0b2c166817b05e2038403c803680730eec14e8038807b101c062816907da02a403e807b01c20b74178803708f600e60b18480806f089c04880d680030eec0b483ed05fe0004043847b0776121c0b483ed03e6101c048848109120ad40d9816907da071c0e081db069e11b4239818106120c3428e833f04de0a341824001890205a41f6808708f607cc2038091024a01a41dd837d06f206dc0b5831504a20b240bb82c500fe13c401c803d006e031c064800082ef101c0b483ed0776021c23d81b706160bc40488340810f04940348075010d058e0e381c105dd021e0b483ed09020a7420383bb08ee076c12382b1062a0b2404384730206060c236408782d20fb420382b1062a0b2418582c706120bec02d817f03560974043807f02a2058c236803503f605da04bc29d05d901ce0398096835708ac02d81aa81c7086c0714125877612040ee812508f60bac233840702d20fb4048822503ee08cc186826f01d6029c05b82ff807610a2175c40702d20fb4048822503ee0bac11941dd89020eec092840702d20fb411281f704660c2c178829d019a119c0ee847305da0234024848683bb101c0b483ed044a07dc119830b05e2032c29b4189814e07b4203816907da07640ee8151011a02dc0c4803d05df11cc081846c824b04940e3846c82d300c424040bf86060bba018c03102d20bc42038225017e036c1dd8407058b01642224205855a08120b4c407044a0c2c1dd84fb08da08dc092c1c103b6050c23940bf880e0314065841b05ca119a018c489017e119c1bd837f028e106c056803101fd02fe1dd8489080e0b9420d80c5090e0ad42038069044a04942228059070e02fc23981b3038e076c162816908d902fe05f823680ef01dc05b4247839e040c0e842418482091a160c4c3020e127a154c10b020e1372108c22d0421039e18f80e681d300c40744135896e04d426b428984a2074c0aa828905510a9e0e9815505120a9a005c00b000a01120f0c29103c10aae178830b046d02fe1c98080817713b40244031840602fc05d8031003e014a11cc0ad01d10826114805b09de14ba102c1ff0a01079619e82ee83c30bec19f8144834f08840e0823683430c8419282fb025a08dc11c820503c206820c1c1c7030505160d381a503ca05120ebc1bb03ae0c2410482aa83af0bec0bd81d682230b7c08882fd03c2069a155c2370472081417f4269844608da132c30b066606c6111826882bb0aac0fe815c82e7088c160834e81070994041817300d2058c0f2833503610bfe0f182fe8413082411b42ff80d6)) (q (ReplayFast.packedGroup 6 0x2420e818b03e2089401c823506160bc400480510122053c204405180120f5405983d08087002420e403980020ef40c583bf09ca0c2c19980b7075100ae0048412803f0894072401381360ab407680db02c204e2004c013065a023400480ff01860004112830103110026009832d00de007c11c80b1068e0022009c06d09f2004c047802b06160bc41de814f088d004e015801308ad00ae015806d09f20c2c19982f10612004c11280390086023c02881a90252053c06a850f057e0a74150829f0316083406480c700ae00040e58279011201d407584e902bd01d600082fb00d201d421f8099034a068c1c18381051e0452044c22f09c5010e01c8013000202cc21b403980da13e418583330002038c1d4402b80da004c0ae806d0112027c04780df00a206a407c829d031601b427c830b05e20c24009822503fa000423082ed045e040c01584e9008600e204fc06d03ee004c04f80bb089d027e044806d002613e4185833303ee113c09d82f7019e1142044c06d0026022427c830b066607dc1d683b101760bdc0d7829d036a0eba044c0df076501b61f7806d0722054c0c581fd011208941fe811704d20c2c199842d0a160a741f18059036e0bcc0a2408983fa004c0c481cb01660c24185831506660b241f2809f0a160a741ef80f1045e13a4015407182260222036c01307cd00e622c850708d5005601c83a88027000407b806d00e200540e584f9062a0b2400980a700b202cc042803b08690056038806d039603dc27c83150592004c05f8447002a01a406640bf89f20c2c19980b7014f108c0e584f9062a0b24186826f03ee00ec0bf821900d2029c21e407181ee02fc245801301cd010e034807100ea026402181d10952123205fc119088e02fc234411981ee004c27c830b066602dc21c84f906160bc41ae8049036a138a036c119077d002603a800900d9046607b83a909f20c2c19980b7077903de07b8000822f0e540cb81c703760fc411f83f881e301a403a80f081ef0e441f780b307b903c600a809907c103a6046809102720ab40c540a781d606d405340e789f20c2c19981f708d602ec0d781b508e9004e14e82ad0026062a071c0b3016e0efa06ec0c5066e0c2c1788307014a023402e80e881b3032c15b81f7070e05cc05d8497019f0a740da40bb81760d3a056c0cb044607dc05684f901ce05cc185844b053a0bc40da80d880bf088c194403d8502017c116823306160b1c1998207007902fe08b83bc816708b4059409d813a07ec0ad40b383120c2c1788333030502b613284f8814705441638333030d022613d8088813306f40f0409783220192049c0970955018603082a9020a1292010c25900410226114842c80a7033c026819a805b08b405f40258016134a011c4d3023212f2002c4530046023c0598005014612da002c023011e110c05984b7000a0cac255805901ee0f2c1e6811104fa03c42698285012d008e24284430046038c1f580530831008e24183b90046031424282b5005a110a011c3b907d61214221802300a61042011c059045a008c0c5809302d60cec16b80dd018603fc20c402380b202641178025031a106410180ad00460cb42578089026212c20c6c2e50831038e24180c5056a0e1c238402d831a0002012c1ff042600b401240238046147c07141b7836e0fec14083f4836f09f413f83f6801f003c1488525015607a417e8343065d050614e8140836b023404882ed031506a60f982d280a70cb407f823900de01d40388375003e0024029416b8546142a0a6c16b000103de02c81a8804701941178022816f0ad41084067829a019a04cc1ff0131005e07b8016810308b40404073813a01ca053c0a7016d069e14e82f281330264039403980720ed2072c1a701f20254072830b011a083c0a8833306d20af2072c05b01ca069a0d5c3ff01be11720adc15b03bd05061788217018605020aec15d08ad058e0138163020506a602f83c48233046425541a1896e13340e984d682a7024c0a9409f84f6070c04f403986660bc401c418d845a08442828350831711e407484048313089428940e9831206340c5841706e20dcc074418d83120fa427c830b05e208941db844101960d420c5c14708fd0626202846503120b9420b8225006211f41db81cb04d20c2c17880810881044e089833a83130fa423e847f03ee0d3c185833300020ad420282110881060e1a8820f0421053e02c80d4829b05340a781a90011021e0438109020a12fa087c49f021e13420bfc1cb0a5213820bbc33b05ae03520b8c171074e06fc1d041718396070421840af85320f6a020c0af008105b611781fd03b103a605680e901fd05ae11181af037e145a0b4c1d30571059e11682f882cb08bc10e4145844a0aac06a401183960042073c1bf01ce06ba008c22d046e05141854005800a00420afc1ed00550576112853905e2141c23440df844a037a022c00103960ef2003c0070089055611284fa828b08b4159821505e20ccc06c8323057904ee0e08208802707c4009412584e20c42088c22f02b902ae0de81e6814308840c6409f8456027c106820b06d614da04fc22b00b6062c16a82e9041e0ce415f4081818a0d42039c22f02bd01be10184fe80a30894092401580b20202009c09104d9003e0de806e80130ddc004834906de003c0dd838f0712) (ReplayFast.packedGroup 5 0x59c185823503c60b7406280a501c20b640f2812a800b001420140158896007c1d54013853a05b2007c427006e1002006c00d001e00dc045809b055a08140768013013a08540a58041002d003e00a8035008e00dc0fd8225055a040c015800f011a01f40744015806e08940fe82ad002a00ac02e811100e6040c04680fd093e029425e82f10616042c057823107b100ae01583dc802b089406e8225066e0c2c00a8225066e0c2c17881f702e2108c01e808107690056032833300020054071803b09c61272015c201036e134a007c1f701520b3c19b400d801a11a4007800d006e07f401b80090056107c00f839a805700ac2478491037e09ec134830b05e20ccc0528063053a00b2015c46100560002016c08d0146077a015c1bf00e100360158051001900ae007800d028e053423a400d801e0034065809500121052008c0c5044a0ad405e802d00be0cc419d81e302f604b422680e0801f00e42348039005600c401b800f004e040c046829d014a059c16c830b067a062405e8490801f07f423580c5044a0ad4000845f0312004400781f50616118c0b2814100bd00e601c8051005500e60158031006e07f40a38163007e010c0fa830b0312124a015c02b001210740188039006e07fc0048163007e07d4021830b03121082021c2f10666012403f82f6807f05cc0d380ba807300241e981f70176033c0b9403180720f0401c8449006e00e401f8043079e058c018822503620cec096823108dd010e01b8043008a058c0d54045808a126c03683ff08ba071409b4045808a03641fe4045844a06c4056833b01a20fca021c22501b60ab402e80dd020602341ff83f303ea02ea01fc009073900e60068147076500360048398800f00340034037808600fc01b8447044a062c0f88039046a011418a82c900b2034c042808d006a02e2021c043007f01bc01f8039031607c4112823506160bc40408448807f08940c581f1007208d4037830905f605ec06282b5000202ac02d803f031607c41128039046a0c2419f82b506160bc4040843f00ae10f201fc06f031600e406282b5044a07c411a830b00020bc40408309067e04040be81cb062a0b2418682f500d210ec01f842280d3062c01c822503e2000411a830b061205ec17d80ab05e2020421f4057839a050c146806900ae0b0a02dc1f1044a08d4185833300b609ec05081690a5901be0008039001202cc204403f807e020a036c147092901460a3848a806f01440c584e503e200e401b83ef031600e4272830b05e202040c581f10072139401b83dc80af07a41894037861a09bc18582f1061205ec062809101520c5c03b803680a3))) (q (q (ReplayFast.packedGroup 4 0x4c0108008801f003413a8257099e08040c782db0006021c0118159001d008e100827504ae047408f81d10a2a07ac0f7401f801a025c26740158482094a006c015001a000c160813f09860424268401b898e041c2504017898e042426d4015801a0054097819d01f604d200ac003000a0094261811f023a04f426a84b3005e0b9a008c11f023a12d2006c00500460034027832b0a220024001c00302360094002400d81ae0012001c2410006046c002809304b2148c07e400384c2048409184d5097a12cc0018185032a06440c984cf035a13340cf800d09a2098c1578311026609cc026803302720044212400d80360434006400381de000c079401384b200a407e4011821e127c27e810b0979003614b800c800f03040038066801b09340b7825f0291002605c849f096e130c05a810707ad00162218403001210241d48403089200dc22381fd000a007c008843d053a055c176843b011a103c0aa4005800a100c01b8442800b110c2238403001200140068408800b111c0fe8403000a002400b80150026102c00f8396802f100c0028009088e08bc035816d053a005a009c403088e00140fe83a9003e0044009843c802f02342018167061609a40d980170302014c0cc827700aa05dc031401782ce0c2c1348017072e06ec2064017845a) (ReplayFast.packedGroup 3 0x2400681b3002e005418d801b024a0c441578275024e003c04981330096116c1958138802b000c00a40138006002400c8013002e005600a80870042043a009c013073d00660018009001a0c6c00c83a303720e9200cc003001206cc00b80190037021c121802102f100660028003024a0c4413a81270032003e1218261001d0066049801900c100360068201002f131c00b801b020a04fc260401f879a06fc0dc81c5078e0f2418d83c2802707140e483a4801b05c4000842f03860e92004c00d003e133c004801502ea003c13a8310801f0054002809300260804013818b055e0682004c00d000a007c00780930006)) (q (ReplayFast.packedGroup 1 0xa5413e800b0022007c07a811f023a01e403d81bd039612b42518499003a001a001c0090006003400981bd03960724007842b063610ca007c0050006) (ReplayFast.packedGroup 0 0x200240d980050006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10447 : (runProg 5 (evenMask 217) (s10447,get4 s10447 0) p10447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u88 Z1660 88) 96) 128)
  have u94 := (R u128 (R u96 (R u88 Z1666 88) 96) 128)
  have u92 := (R u128 (R u96 (R u88 Z1669 88) 96) 128)
  have u80 := (R u128 (R u96 (R u88 Z1671 88) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u28 := (R (R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92) u94 94)
  have u31 := (R (R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94) u95 95)
  have good : Claims4 f s10447 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z2277 107),(R (R (R (R Z5076 u27 27) u78 78) u84 84) u91 91),(R u1 Z18 1)⟩,⟨(R (R Z377 u16 16) u24 24),Z2754,(R (R (R (R Z5698 u27 27) u91 91) u112 112) u120 120),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z960 u27 27),Z3708,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1918 109),(R (R (R Z4509 u27 27) u91 91) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨(R u65 Z64 65),(R u45 Z2331 45),(R Z5281 u120 120),(R u65 Z64 65)⟩,⟨(R Z507 u78 78),Z2964,(R (R Z6775 u16 16) u80 80),(R Z507 u78 78)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z3826,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R Z2017 u47 47),(R (R Z4791 u72 72) u84 84),(R Z2017 u47 47),(R Z2017 u47 47)⟩⟩,⟨⟨Z176,(R u113 Z2506 113),(R (R (R Z5448 u27 27) u86 86) u91 91),Z176⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1513 u94 94) u95 95),Z3881,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2064,(R (R Z4858 u72 72) u127 127),Z2064,Z2064⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u49 Z2588 49),(R (R Z5655 u27 27) u91 91),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R Z746 u16 16) u47 47),Z3467,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1780,(R Z4240 u120 120),Z1780,Z1780⟩,⟨(R u43 Z2212 43),(R Z4959 u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u45 Z2301 45),(R (R (R Z5210 u27 27) u86 86) u91 91),(R u65 Z23 65)⟩,⟨(R u65 Z440 65),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R (R Z5704 u27 27) u91 91) u120 120) u127 127),(R u65 Z440 65)⟩,⟨(R u28 Z998 28),Z3758,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1965,(R Z4644 u126 126),Z1965,Z1965⟩⟩,⟨⟨(R u65 Z69 65),(R u45 Z2337 45),(R (R (R (R Z5359 u27 27) u84 84) u91 91) u120 120),(R u65 Z69 65)⟩,⟨(R u43 Z519 43),(R Z2972 u60 60),(R (R Z6850 u30 30) u94 94),(R u43 Z519 43)⟩,⟨(R Z1276 u27 27),Z3847,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R Z2043 u111 111),(R (R (R (R Z4801 u27 27) u72 72) u86 86) u91 91),(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u113 Z2513 113),(R (R (R (R Z5453 u27 27) u86 86) u91 91) u127 127),(R (R Z193 u72 72) u84 84)⟩,⟨(R u45 Z627 45),Z3399,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z4004 u27 27) u72 72) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2068,(R (R Z4887 u72 72) u126 126),Z2068,Z2068⟩⟩,⟨⟨Z300,Z2651,(R (R (R Z5661 u27 27) u91 91) u126 126),Z300⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z3613,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u107 Z1815 107),(R Z4340 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u43 Z2224 43),(R (R Z4996 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R Z5242 u112 112),(R u65 Z28 65)⟩,⟨Z472,Z2795,(R (R Z5749 u120 120) u127 127),Z472⟩,⟨(R u87 Z1082 87),Z3762,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1985,(R (R (R Z4739 u27 27) u72 72) u91 91),Z1985,Z1985⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z2456 u47 47) u64 64),(R (R Z5393 u84 84) u120 120),(R u65 Z115 65)⟩,⟨(R u107 Z551 107),(R u124 (R Z3102 u92 92) 124),(R (R Z6983 u30 30) u94 94),(R u107 Z551 107)⟩,⟨(R u28 Z1309 28),Z3873,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2048 u111 111),(R (R Z4834 u72 72) u120 120),(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨(R u65 Z227 65),(R u49 Z2530 49),(R (R Z5590 u27 27) u91 91),(R u65 Z227 65)⟩,⟨(R u109 Z663 109),Z3452,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R u109 Z663 109)⟩,⟨Z1731,(R (R (R Z4144 u27 27) u78 78) u91 91),Z1731,Z1731⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),(R Z4922 u86 86),(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩⟩,⟨⟨(R u87 Z343 87),(R u113 Z2708 113),(R (R (R Z5682 u27 27) u91 91) u112 112),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3639,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R (R Z4490 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u43 Z2243 43),(R Z5025 u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z2325 109),(R (R (R Z5253 u27 27) u91 91) u112 112),(R u1 Z44 1)⟩,⟨Z500,(R (R Z2864 u24 24) u64 64),(R (R Z5845 u112 112) u126 126),Z500⟩,⟨Z1114,Z3793,Z1114,Z1114⟩,⟨Z1991,(R (R (R Z4772 u27 27) u72 72) u91 91),Z1991,Z1991⟩⟩,⟨⟨Z152,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z5443 u27 27) u86 86) u91 91),Z152⟩,⟨(R (R Z612 u80 80) u92 92),(R Z3179 u64 64),(R (R Z7185 u16 16) u80 80),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z3877,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2057,(R (R (R (R Z4844 u27 27) u72 72) u91 91) u112 112),Z2057,Z2057⟩⟩,⟨⟨Z261,(R u113 Z2555 113),(R (R (R Z5597 u27 27) u91 91) u127 127),Z261⟩,⟨(R (R Z694 u16 16) u30 30),Z3458,(R (R Z7384 u16 16) u80 80),(R (R Z694 u16 16) u30 30)⟩,⟨Z1771,(R (R Z4188 u78 78) u127 127),Z1771,Z1771⟩,⟨(R Z2202 u105 105),(R Z4943 u84 84),(R Z2202 u105 105),(R Z2202 u105 105)⟩⟩,⟨⟨Z357,Z2736,(R (R (R Z5693 u27 27) u91 91) u112 112),Z357⟩,⟨(R (R Z930 u84 84) u86 86),Z3675,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1886,(R (R (R Z4497 u27 27) u91 91) u120 120),Z1886,Z1886⟩,⟨(R u43 Z2251 43),(R Z5038 u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u107 Z2278 107) 124),(R (R (R (R Z5090 u27 27) u78 78) u86 86) u91 91),(R u65 Z19 65)⟩,⟨(R (R Z378 u16 16) u24 24),(R (R Z2781 u120 120) u126 126),(R (R (R (R Z5700 u27 27) u91 91) u112 112) u126 126),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z986 u84 84) u91 91),Z3710,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u109 Z1931 109),(R (R (R Z4511 u27 27) u91 91) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨(R u65 Z66 65),(R u45 Z2332 45),(R (R (R (R Z5315 u27 27) u84 84) u86 86) u91 91),(R u65 Z66 65)⟩,⟨(R Z508 u78 78),Z2965,(R (R Z6776 u16 16) u80 80),(R Z508 u78 78)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z3830,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R Z2018 u47 47),(R (R Z4792 u72 72) u84 84),(R Z2018 u47 47),(R Z2018 u47 47)⟩⟩,⟨⟨(R Z189 u72 72),(R u113 Z2507 113),(R (R (R (R Z5449 u27 27) u86 86) u91 91) u112 112),(R Z189 u72 72)⟩,⟨Z618,(R (R Z3232 u47 47) u64 64),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z618⟩,⟨(R (R Z1514 u94 94) u95 95),Z3884,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2065,(R (R Z4874 u72 72) u126 126),Z2065,Z2065⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u113 Z2605 113),(R (R Z5656 u27 27) u91 91),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z772 u80 80) u111 111),Z3498,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1784,(R Z4252 u127 127),Z1784,Z1784⟩,⟨(R u43 Z2214 43),(R (R Z4962 u86 86) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u45 Z2309 45),(R Z5214 u86 86),(R u65 Z24 65)⟩,⟨(R Z455 u105 105),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R (R Z5707 u27 27) u91 91) u126 126) u127 127),(R Z455 u105 105)⟩,⟨(R u28 Z1003 28),Z3759,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1967,(R (R Z4704 u112 112) u126 126),Z1967,Z1967⟩⟩,⟨⟨(R u65 Z70 65),(R u45 Z2338 45),(R (R Z5385 u84 84) u112 112),(R u65 Z70 65)⟩,⟨(R u107 Z542 107),(R u124 Z2986 124),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u107 Z542 107)⟩,⟨Z1286,Z3861,Z1286,Z1286⟩,⟨(R Z2044 u111 111),(R (R (R Z4812 u72 72) u86 86) u127 127),(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨(R u65 Z221 65),(R u113 Z2516 113),(R (R Z5487 u86 86) u127 127),(R u65 Z221 65)⟩,⟨(R u45 Z628 45),Z3432,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4076 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2069,(R (R (R Z4894 u72 72) u112 112) u120 120),Z2069,Z2069⟩⟩,⟨⟨Z309,(R Z2653 u60 60),(R (R (R Z5662 u27 27) u91 91) u127 127),Z309⟩,⟨(R (R Z776 u95 95) u111 111),Z3620,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u107 Z1828 107),(R (R Z4356 u86 86) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u107 Z2228 107),(R (R (R Z4997 u27 27) u91 91) u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z2315 109),(R (R Z5247 u27 27) u91 91),(R u65 Z30 65)⟩,⟨Z478,(R (R Z2834 u120 120) u127 127),(R (R Z5813 u120 120) u127 127),Z478⟩,⟨Z1101,Z3763,Z1101,Z1101⟩,⟨Z1988,(R Z4743 u72 72),Z1988,Z1988⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2457 u16 16) u47 47),(R (R Z5398 u84 84) u112 112),(R u65 Z117 65)⟩,⟨Z565,Z3105,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z565⟩,⟨(R u28 Z1322 28),Z3874,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2049,(R (R (R Z4838 u27 27) u72 72) u91 91),Z2049,Z2049⟩⟩,⟨⟨(R u65 Z231 65),(R u113 Z2549 113),(R (R (R Z5593 u27 27) u91 91) u112 112),(R u65 Z231 65)⟩,⟨(R u109 Z664 109),Z3454,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R u109 Z664 109)⟩,⟨Z1754,(R (R Z4172 u78 78) u112 112),Z1754,Z1754⟩,⟨Z2175,(R (R Z4925 u27 27) u91 91),Z2175,Z2175⟩⟩,⟨⟨Z344,(R u113 Z2712 113),(R (R (R Z5683 u27 27) u91 91) u120 120),Z344⟩,⟨(R u113 (R u65 Z872 65) 113),Z3641,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R (R Z4492 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u43 Z2246 43),(R Z5028 u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z2327 109),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u1 Z45 1)⟩,⟨Z501,(R u49 Z2902 49),(R (R (R Z5871 u120 120) u126 126) u127 127),Z501⟩,⟨(R u88 (R u87 Z1175 87) 88),Z3794,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1992,(R Z4773 u72 72),Z1992,Z1992⟩⟩,⟨⟨Z158,(R u49 Z2490 49),(R (R (R Z5445 u27 27) u86 86) u91 91),Z158⟩,⟨(R (R Z614 u80 80) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z7293 u16 16) u80 80),(R (R Z614 u80 80) u92 92)⟩,⟨(R u28 Z1427 28),Z3878,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2058,(R (R (R (R Z4845 u27 27) u72 72) u91 91) u120 120),Z2058,Z2058⟩⟩,⟨⟨Z262,(R u113 Z2557 113),(R Z5633 u112 112),Z262⟩,⟨(R (R Z695 u16 16) u30 30),Z3460,(R (R Z7388 u16 16) u80 80),(R (R Z695 u16 16) u30 30)⟩,⟨Z1772,(R (R Z4206 u27 27) u91 91),Z1772,Z1772⟩,⟨(R Z2203 u105 105),(R (R Z4948 u84 84) u120 120),(R Z2203 u105 105),(R Z2203 u105 105)⟩⟩,⟨⟨Z360,Z2748,(R (R (R Z5694 u27 27) u91 91) u120 120),Z360⟩,⟨(R (R Z931 u84 84) u86 86),Z3680,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1889,(R (R (R Z4498 u27 27) u91 91) u120 120),Z1889,Z1889⟩,⟨(R u107 Z2270 107),(R (R Z5052 u120 120) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z2299 45),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u65 Z20 65)⟩,⟨(R (R Z379 u16 16) u24 24),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R (R Z5701 u27 27) u91 91) u112 112) u127 127),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 Z991 28),Z3735,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1943,(R (R (R Z4512 u27 27) u91 91) u127 127),Z1943,Z1943⟩⟩,⟨⟨(R u65 Z67 65),(R u45 Z2333 45),(R Z5345 u84 84),(R u65 Z67 65)⟩,⟨(R Z511 u78 78),(R Z2968 u60 60),(R (R Z6784 u30 30) u94 94),(R Z511 u78 78)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z3831,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z2020 u47 47),(R (R (R Z4794 u72 72) u84 84) u112 112),(R Z2020 u47 47),(R Z2020 u47 47)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u113 Z2509 113),(R (R (R (R Z5450 u27 27) u86 86) u91 91) u120 120),(R (R Z190 u72 72) u84 84)⟩,⟨(R u45 Z622 45),Z3325,(R (R Z7315 u16 16) u80 80),(R u45 Z622 45)⟩,⟨(R (R Z1516 u94 94) u95 95),Z3886,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨Z2066,(R (R Z4878 u72 72) u112 112),Z2066,Z2066⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z2647,(R (R Z5657 u27 27) u91 91),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z3553,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u43 Z1789 43),(R (R (R Z4268 u27 27) u84 84) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u43 Z2222 43),(R (R Z4965 u86 86) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u45 Z2310 45),(R Z5215 u86 86),(R u65 Z25 65)⟩,⟨Z459,Z2787,Z5718,Z459⟩,⟨(R u28 Z1004 28),Z3760,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1969,(R (R Z4716 u120 120) u126 126),Z1969,Z1969⟩⟩,⟨⟨(R u65 Z71 65),(R u45 Z2339 45),(R (R Z5386 u84 84) u120 120),(R u65 Z71 65)⟩,⟨(R u107 Z545 107),(R u124 Z2988 124),(R (R Z6929 u16 16) u80 80),(R u107 Z545 107)⟩,⟨(R Z1301 u91 91),Z3866,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2046 u111 111),(R Z4827 u72 72),(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨(R u65 Z225 65),(R u49 Z2525 49),(R (R Z5493 u86 86) u127 127),(R u65 Z225 65)⟩,⟨(R u109 Z657 109),Z3433,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4124 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2076,(R (R (R Z4896 u72 72) u112 112) u126 126),Z2076,Z2076⟩⟩,⟨⟨(R u87 Z340 87),(R Z2654 u60 60),(R (R (R Z5676 u27 27) u91 91) u120 120),(R u87 Z340 87)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3633,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z4472 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u107 Z2230 107),(R (R (R Z4998 u27 27) u91 91) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z2316 109),(R (R Z5250 u27 27) u91 91),(R u65 Z32 65)⟩,⟨Z488,Z2843,(R (R Z5816 u126 126) u127 127),Z488⟩,⟨Z1102,Z3764,Z1102,Z1102⟩,⟨Z1989,(R (R Z4747 u72 72) u120 120),Z1989,Z1989⟩⟩,⟨⟨Z141,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z5417 u84 84) u126 126) u127 127),Z141⟩,⟨(R u28 Z579 28),(R u45 Z3108 45),(R (R Z7065 u16 16) u80 80),(R u28 Z579 28)⟩,⟨(R u28 Z1323 28),Z3875,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2053,(R (R (R Z4841 u27 27) u72 72) u91 91),Z2053,Z2053⟩⟩,⟨⟨Z247,(R u113 Z2552 113),(R (R (R Z5594 u27 27) u91 91) u120 120),Z247⟩,⟨(R (R Z692 u16 16) u30 30),Z3455,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R (R Z692 u16 16) u30 30)⟩,⟨Z1755,(R (R Z4176 u78 78) u120 120),Z1755,Z1755⟩,⟨(R Z2177 u41 41),(R Z4933 u120 120),(R Z2177 u41 41),(R Z2177 u41 41)⟩⟩,⟨⟨(R u87 Z346 87),(R u113 Z2714 113),(R (R (R Z5686 u27 27) u91 91) u127 127),(R u87 Z346 87)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3654,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R (R (R Z4494 u27 27) u91 91) u112 112),Z1875,Z1875⟩,⟨(R u43 Z2247 43),(R Z5032 u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R (R Z5256 u27 27) u91 91) u126 126),(R u65 Z62 65)⟩,⟨Z505,Z2946,(R (R Z6715 u16 16) u80 80),Z505⟩,⟨(R u88 (R u87 Z1177 87) 88),Z3799,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1995,(R (R Z4783 u72 72) u127 127),Z1995,Z1995⟩⟩,⟨⟨Z159,(R u49 Z2496 49),(R (R (R Z5446 u27 27) u86 86) u91 91),Z159⟩,⟨(R Z615 u92 92),(R (R Z3181 u30 30) u64 64),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R Z615 u92 92)⟩,⟨(R (R (R u28 (R Z1435 u27 27) 28) u32 32) u60 60),Z3879,(R (R (R u28 (R Z1435 u27 27) 28) u32 32) u60 60),(R (R (R u28 (R Z1435 u27 27) 28) u32 32) u60 60)⟩,⟨Z2059,(R (R (R (R Z4847 u27 27) u72 72) u91 91) u126 126),Z2059,Z2059⟩⟩,⟨⟨Z263,(R u113 Z2558 113),(R (R Z5652 u126 126) u127 127),Z263⟩,⟨(R Z696 u30 30),Z3462,(R (R Z7402 u30 30) u94 94),(R Z696 u30 30)⟩,⟨Z1774,(R (R Z4208 u27 27) u91 91),Z1774,Z1774⟩,⟨(R Z2204 u105 105),(R (R (R Z4954 u27 27) u86 86) u91 91),(R Z2204 u105 105),(R Z2204 u105 105)⟩⟩,⟨⟨Z366,Z2749,(R (R (R Z5696 u27 27) u91 91) u126 126),Z366⟩,⟨(R (R Z932 u84 84) u86 86),Z3684,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1890,(R (R (R Z4499 u27 27) u91 91) u120 120),Z1890,Z1890⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5053 u120 120) u127 127),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z2300 45),(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120),(R u65 Z21 65)⟩,⟨(R u65 Z437 65),(R (R Z2783 u86 86) u120 120),(R (R (R (R Z5703 u27 27) u91 91) u120 120) u126 126),(R u65 Z437 65)⟩,⟨(R u28 Z997 28),Z3756,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1964,(R Z4636 u120 120),Z1964,Z1964⟩⟩,⟨⟨(R u65 Z68 65),(R u45 Z2336 45),(R (R (R (R Z5358 u27 27) u84 84) u91 91) u112 112),(R u65 Z68 65)⟩,⟨Z512,(R Z2970 u60 60),(R (R Z6797 u30 30) u94 94),Z512⟩,⟨(R (R u87 Z1200 87) u95 95),Z3842,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R Z2021 u47 47),(R (R (R Z4795 u72 72) u84 84) u120 120),(R Z2021 u47 47),(R Z2021 u47 47)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u113 Z2511 113),(R (R (R (R Z5452 u27 27) u86 86) u91 91) u126 126),(R (R Z192 u72 72) u84 84)⟩,⟨(R u45 Z625 45),Z3327,(R (R Z7316 u16 16) u80 80),(R u45 Z625 45)⟩,⟨(R u31 Z1588 31),(R (R (R Z4002 u27 27) u72 72) u91 91),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨Z2067,(R (R Z4881 u72 72) u126 126),Z2067,Z2067⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z2649 u60 60),(R (R (R Z5659 u27 27) u91 91) u120 120),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z3581,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u43 Z1802 43),(R (R (R Z4324 u27 27) u86 86) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u43 Z2223 43),(R (R Z4979 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 Z2311 45),(R (R Z5221 u86 86) u127 127),(R u65 Z27 65)⟩,⟨Z471,Z2793,(R Z5731 u127 127),Z471⟩,⟨(R u28 Z1009 28),Z3761,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1983,(R (R Z4732 u126 126) u127 127),Z1983,Z1983⟩⟩,⟨⟨(R u1 Z100 1),(R u109 Z2360 109),(R (R Z5392 u84 84) u112 112),(R u1 Z100 1)⟩,⟨(R u107 Z547 107),(R u128 (R u124 Z3089 124) 128),(R (R Z6937 u30 30) u94 94),(R u107 Z547 107)⟩,⟨Z1307,Z3868,Z1307,Z1307⟩,⟨(R Z2047 u111 111),(R Z4830 u72 72),(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨(R u65 Z226 65),(R u49 Z2528 49),(R (R Z5587 u27 27) u91 91),(R u65 Z226 65)⟩,⟨(R u109 Z660 109),Z3434,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z4903 u72 72) u126 126) u127 127),(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩⟩,⟨⟨Z341,(R (R Z2677 u84 84) u120 120),(R (R (R Z5679 u27 27) u91 91) u127 127),Z341⟩,⟨(R u49 (R u1 Z850 1) 49),Z3637,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R (R Z4488 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u107 Z2238 107),(R (R (R Z5000 u27 27) u91 91) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z2317 109),(R (R Z5252 u27 27) u91 91),(R u65 Z34 65)⟩,⟨Z495,Z2846,(R (R Z5834 u120 120) u127 127),Z495⟩,⟨Z1105,Z3773,Z1105,Z1105⟩,⟨Z1990,(R (R Z4769 u72 72) u86 86),Z1990,Z1990⟩⟩,⟨⟨Z146,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z5431 u27 27) u86 86) u91 91),Z146⟩,⟨(R Z587 u16 16),(R u45 Z3115 45),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R Z587 u16 16)⟩,⟨Z1341,Z3876,Z1341,Z1341⟩,⟨Z2054,(R (R (R Z4843 u27 27) u72 72) u91 91),Z2054,Z2054⟩⟩,⟨⟨Z258,(R u113 Z2553 113),(R (R (R Z5596 u27 27) u91 91) u126 126),Z258⟩,⟨(R Z693 u16 16),Z3456,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R Z693 u16 16)⟩,⟨Z1768,(R (R Z4184 u78 78) u126 126),Z1768,Z1768⟩,⟨(R Z2178 u41 41),(R (R (R Z4940 u27 27) u84 84) u91 91),(R Z2178 u41 41),(R Z2178 u41 41)⟩⟩,⟨⟨Z354,Z2734,(R (R (R Z5689 u27 27) u91 91) u120 120),Z354⟩,⟨(R u113 (R u65 Z876 65) 113),Z3672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,(R (R (R Z4496 u27 27) u91 91) u112 112),Z1885,Z1885⟩,⟨(R u43 Z2249 43),(R Z5034 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z2330 45),Z5260,(R u65 Z63 65)⟩,⟨(R Z506 u78 78),Z2953,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R Z506 u78 78)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z3823,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2006,(R (R Z4790 u72 72) u84 84),Z2006,Z2006⟩⟩,⟨⟨Z160,(R u49 Z2505 49),(R (R (R Z5447 u27 27) u86 86) u91 91),Z160⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z616 u80 80) u92 92)⟩,⟨(R u31 Z1477 31),Z3880,(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨Z2063,(R (R (R (R Z4848 u27 27) u72 72) u91 91) u127 127),Z2063,Z2063⟩⟩,⟨⟨Z267,(R u49 Z2576 49),(R (R Z5654 u27 27) u91 91),Z267⟩,⟨(R (R Z697 u16 16) u30 30),Z3464,(R (R Z7785 u30 30) u94 94),(R (R Z697 u16 16) u30 30)⟩,⟨Z1775,Z4232,Z1775,Z1775⟩,⟨(R Z2205 u105 105),(R Z4958 u86 86),(R Z2205 u105 105),(R Z2205 u105 105)⟩⟩,⟨⟨(R Z375 u16 16),Z2750,(R (R (R Z5697 u27 27) u91 91) u127 127),(R Z375 u16 16)⟩,⟨(R Z933 u84 84),Z3688,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 Z1892 45),(R (R (R Z4500 u27 27) u91 91) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z2272 107),(R (R Z5056 u126 126) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10447 ok10447)
