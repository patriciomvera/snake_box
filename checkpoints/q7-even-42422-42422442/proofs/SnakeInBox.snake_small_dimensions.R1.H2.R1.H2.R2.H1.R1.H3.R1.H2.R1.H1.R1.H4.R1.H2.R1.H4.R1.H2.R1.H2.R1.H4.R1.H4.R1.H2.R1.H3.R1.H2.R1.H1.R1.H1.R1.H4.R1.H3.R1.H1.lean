import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 792710503989641228) (lf 57349)) (node (lf 10551960965571011592206) (lf 136354475409424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565801365676) (lf 1116987276862521384) (lf 105565801365676) (lf 105565801365676)) (node (lf 1925349) (lf 116007603994632) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454791) (lf 139651064201240) (lf 7674647256766074994708) (lf 92918464454791)) (node (lf 1035927981061849222) (lf 1116991673835356184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 123158188621868) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 122606956314666) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431687) (lf 109964049014856) (lf 7674593222366639472676) (lf 113809185431687)) (node (lf 97318390243469) (lf 94561087356956) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 7379535397975390371892) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 1071979318270083114) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235091) (lf 1144001176434622480) (lf 1071950177185366058) (lf 117108257235091)) (node (lf 64324987412517) (lf 7822176178857304195102) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 1117004870256787514) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 747685508200841224) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1071933684510949388) (lf 1597579)) (node (lf 123708011454617) (lf 139648177504280) (lf 123708011454617) (lf 123708011454617)) (node (lf 139650863120542) (lf 1116991674909098024) (lf 139650863120542) (lf 139650863120542)) (node (lf 7315726437) (lf 950357387305697292) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 918841536971112478) (lf 103365100175396) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 1116994972370288664) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 1117009267363840044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663182) (lf 130856850292846) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 44533509398543) (lf 954875284275494988) (lf 8707664933691781955620) (lf 44533509398543)) (node (lf 26941189349391) (lf 837768490630152220) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1144024268595068980) (lf 1728707) (lf 1728707)) (node (lf 16846315707) (lf 116010422960178) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671562903) (lf 7822194185559232315408) (lf 8781532981377116962864) (lf 10671562903)) (node (lf 134702322458773) (lf 864790095105261598) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 954875284074168396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260715) (lf 792708308187611144) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 1062952875682791438) (lf 10000343173)) (node (lf 1351717) (lf 6715371531134182948888) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 139650863005736) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 950352989393338382) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 107214866432046) (lf 93469226631210) (lf 1155085)) (node (lf 1400875) (lf 1144026465739309080) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 105565598990382) (lf 130306960629901) (lf 130306960629901)) (node (lf 860241) (lf 116009483436068) (lf 860241) (lf 860241))) (node (node (lf 114908697059465) (lf 5829855753602429288464) (lf 7674638259462424887334) (lf 114908697059465)) (node (lf 3288719401) (lf 123157785034780) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834406036) (lf 1144016572147777590) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 14966816872) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988168) (lf 1008905282241593360) (lf 12617318456) (lf 10330573028832560988168)) (node (lf 12282290327) (lf 1116994972772941854) (lf 12282290327) (lf 12282290327)) (node (lf 761941) (lf 1144026468960534600) (lf 761941) (lf 761941)) (node (lf 3424565) (lf 6124985642184786214924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 105564056190992) (lf 738671706507608084) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 7822194189957278826520) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 918828887084220460) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 950350790772703252) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 136351522775092) (lf 107764757299268) (lf 774698310208405636)) (node (lf 59926403964965) (lf 918821190502694940) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 954875276826345518) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905641205973) (lf 116009617653798) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252833928) (lf 810727101253779472) (lf 6567833617236861780010) (lf 7674638256168252833928)) (node (lf 63225878470707) (lf 139651667558428) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728711) (lf 1008922876978036790) (lf 1728711) (lf 1728711)) (node (lf 3293461) (lf 129757338239080) (lf 3293461) (lf 3293461))) (node (node (lf 3959676955) (lf 927847086018904080) (lf 8707800059272789360708) (lf 3959676955)) (node (lf 1414197357163397146) (lf 1117005967889383454) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 123709622460577) (lf 1117009269645541454) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 1098966279404814348) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 846774595876175884) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 756688302966538264) (lf 10805829787) (lf 10805829787)) (node (lf 12953542815) (lf 837761893560336424) (lf 12953542815) (lf 12953542815)) (node (lf 1925351) (lf 950373879711924232) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111943) (lf 13087801372) (lf 1071938082557067284) (lf 110512261111943)) (node (lf 22542605918217) (lf 7379517368183718068248) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 1008916279237083180) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 14161281080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 711647915559436422) (lf 113262583898190) (lf 765702100364902436) (lf 711647915559436422)) (node (lf 130304007577741) (lf 136350984929308) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573265) (lf 1008908583192444980) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372063017957968363702) (lf 103365904850992) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136283269) (lf 6715371526736136437776) (lf 801737497674924080) (lf 117110136283269)) (node (lf 64325255864341) (lf 774706000413687838) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885001) (lf 1008922877246472250) (lf 16711885001) (lf 16711885001)) (node (lf 3260709) (lf 103364831543304) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3318163) (lf 792721504877281294) (lf 1089541)) (node (lf 1008911880453079192) (lf 6715326495137909162008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953460897) (lf 7527091329569755938856) (lf 12953460897) (lf 12953460897)) (node (lf 7315693637) (lf 116007872823308) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 136352529367070) (lf 765703206855852070) (lf 1006739467)) (node (lf 57727649128457) (lf 927847086555775000) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 139654621134892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909421) (lf 1004393987374891044) (lf 909421) (lf 909421))) (node (node (lf 44533509398537) (lf 123159128334414) (lf 90166933258276) (lf 44533509398537)) (node (lf 61026184060943) (lf 136351521865756) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 1144026467618357300) (lf 51132995510293) (lf 51132995510293)) (node (lf 958573) (lf 12617146424) (lf 958573) (lf 958573))) (node (node (lf 12282224791) (lf 810727101253926928) (lf 8781713125362212110384) (lf 12282224791)) (node (lf 1098977826827436180) (lf 1144013272002232350) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 954876383585796174) (lf 1810587) (lf 1810587)) (node (lf 3506477) (lf 1062924286098341896) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 738678309751390228) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 7527028270378879615000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1117004869048827944) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 950357387439915022) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 15033720878) (lf 96767761121328) (lf 42333143965709)) (node (lf 90068884532266470469812234) (lf 1008922874964770840) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898132620) (lf 139650459451438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679219) (lf 1071972720797663268) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 6715299469142098378768) (lf 103365233541158) (lf 88520417976457)) (node (lf 11215841098488869093392) (lf 112163071557660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 974937) (lf 954868686333313078) (lf 974937) (lf 974937)) (node (lf 3326217) (lf 130854501072979) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929289) (lf 1008906381753237520) (lf 114356189265976) (lf 88520954929289)) (node (lf 31339772813337) (lf 927847086958428190) (lf 31339772813337) (lf 31339772813337)) (node (lf 761885) (lf 1117009269242888264) (lf 761885) (lf 761885)) (node (lf 3211577) (lf 7231790286609372577804) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 136352529252368) (lf 8781388850795878055956) (lf 13356032135)) (node (lf 1368103) (lf 819738698689396760) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 136350984945708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 116008409301012) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 918841538581725238) (lf 130854501482606) (lf 918828891447050372)) (node (lf 59926672416781) (lf 139648580173852) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 139651801792558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498644) (lf 1098994318696153126) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013707411) (lf 900799095143366672) (lf 9002803834970951778346) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 123159530078236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023647) (lf 139653010604086) (lf 2023647) (lf 2023647)) (node (lf 3473689) (lf 1071986467847127148) (lf 3473689) (lf 3473689))) (node (node (lf 12550660251) (lf 139650862809104) (lf 1099008059235991656) (lf 12550660251)) (node (lf 16845873339) (lf 1144030864188538910) (lf 16845873339) (lf 16845873339)) (node (lf 1013431976714698912) (lf 136354475966548) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375433) (lf 846766899294666764) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 882808890453426188) (lf 1335429)) (node (lf 88521357598865) (lf 837753097467166744) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341535) (lf 123156576976936) (lf 17114341535) (lf 17114341535)) (node (lf 1990891) (lf 1004380791624548364) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111941) (lf 16644595740) (lf 1098981673104474132) (lf 110512261111941)) (node (lf 57727649128487) (lf 1116992773347000344) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 1008918478260371500) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 14966816928) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 15033983168) (lf 792723698129174564) (lf 927828394321764486)) (node (lf 130304812884109) (lf 102258474074140) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085524113) (lf 918839889180065844) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905708437720) (lf 122607358509104) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7822230218758660702340) (lf 7600815242275805528080) (lf 96764003024944) (lf 7822230218758660702340)) (node (lf 103915996995733) (lf 1008900885134540830) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007709) (lf 139653010636858) (lf 1007709) (lf 1007709)) (node (lf 3211559) (lf 6494001586253917896712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 846767998940528654) (lf 4630585349)) (node (lf 303139) (lf 7526983234382605828120) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 7822257249148155150376) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1071979316256817164) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 139649252352040) (lf 91270203375654) (lf 10403029131)) (node (lf 97318121824393) (lf 139650862874648) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871749) (lf 136351521865774) (lf 130305886871749) (lf 130305886871749)) (node (lf 909393) (lf 950357388916310052) (lf 909393) (lf 909393))) (node (node (lf 10035389090457605750792) (lf 123159530987604) (lf 103365099716644) (lf 10035389090457605750792)) (node (lf 61026049777679) (lf 900819985864507420) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 1117009267900710964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783983) (lf 14160822328) (lf 17114783983) (lf 17114783983))) (node (node (lf 31337759301653) (lf 900799095143514128) (lf 1071954575231483954) (lf 31337759301653)) (node (lf 30239992635415) (lf 7822239229252087496734) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 136353670496340) (lf 2056403) (lf 2056403)) (node (lf 3211569) (lf 1062952875280138248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 87970862792724) (lf 13221798021)) (node (lf 95119098552453) (lf 1116985076765491224) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 1117009267095404584) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 122605076807694) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 837768497676632116) (lf 1071953479075741744) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 139653010358296) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028197556295) (lf 116561118134318) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1004396186532397094) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 7526956208386795044880) (lf 936852087726800934) (lf 114909770817677)) (node (lf 106114751733905) (lf 16644571164) (lf 106114751733905) (lf 106114751733905)) (node (lf 581655) (lf 7527172402059630149686) (lf 581655) (lf 581655)) (node (lf 3293455) (lf 950373883738456132) (lf 3293455) (lf 3293455))) (node (node (lf 720660063086346376) (lf 7379535378184181071888) (lf 1071964476071067716) (lf 720660063086346376)) (node (lf 1405154423445291048) (lf 139650862923806) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 778319) (lf 1117005970976391244) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 8781316788803793485836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 756688304778575896) (lf 846770198366470164) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 954846689523777560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 6863008545114027376684) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 116008409694228) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 136352529563702) (lf 1062963872007028816) (lf 43432789811215)) (node (lf 97318390292621) (lf 819747494782369820) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523155985) (lf 16644833326) (lf 44535523155985) (lf 44535523155985)) (node (lf 1103514964915290292) (lf 116009885696042) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004497941) (lf 136349105750032) (lf 103365501976618) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 17047486492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002143725928598) (lf 927847088837476410) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3473693) (lf 5460866824533992112136) (lf 3473693) (lf 3473693))) (node (node (lf 15944730714125) (lf 7822338300747308433424) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 6641602578033813061672) (lf 12550758555) (lf 12550758555)) (node (lf 942181) (lf 116009886015530) (lf 942181) (lf 942181)) (node (lf 3490121) (lf 8781397853597086302220) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1071960074803331084) (lf 1335431)) (node (lf 123705863954577) (lf 927825091356753944) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114259615) (lf 7379508369780556333096) (lf 17114259615) (lf 17114259615)) (node (lf 1990819) (lf 1004393985764278284) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 878304192522305566) (lf 765702107344224292) (lf 110512261243017)) (node (lf 31339370061861) (lf 7527109335172172431384) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162629) (lf 1008919577772015660) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452495) (lf 14161281128) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854093) (lf 17047249088) (lf 8707655926492527198244) (lf 26939175854093)) (node (lf 8707709976289488486540) (lf 116553870065692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 136352328220724) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007675) (lf 116010422566962) (lf 1007675) (lf 1007675))) (node (node (lf 2080579607) (lf 1144006673992843280) (lf 103365905023024) (lf 2080579607)) (node (lf 134702322573461) (lf 123155905888286) (lf 134702322573461) (lf 134702322573461)) (node (lf 679963) (lf 954873085050912840) (lf 679963) (lf 679963)) (node (lf 3326247) (lf 846770197561163784) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 103363622928398) (lf 2483200005)) (node (lf 1351843) (lf 1144001176971493400) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 927847087629516840) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 950349690858405902) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 139651064365100) (lf 801734202898137130) (lf 11476787339)) (node (lf 792726454291169416) (lf 1117002668951797784) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306960662733) (lf 954863182198259758) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726385) (lf 116011094540324) (lf 7315726385) (lf 7315726385))) (node (node (lf 97316511015053) (lf 17047486627) (lf 8781587017975575740452) (lf 97316511015053)) (node (lf 26941189365801) (lf 105565598990364) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 139654621200436) (lf 134705007206549) (lf 134705007206549)) (node (lf 3227907) (lf 134154579509304) (lf 3227907) (lf 3227907))) (node (node (lf 10330428896601853558792) (lf 139647640780816) (lf 1071960077353467954) (lf 10330428896601853558792)) (node (lf 11437512781245968695318) (lf 864793393640194078) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2056347) (lf 17047683264) (lf 2056347) (lf 2056347)) (node (lf 3195187) (lf 8781587002582412951560) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543626759) (lf 878285499884830736) (lf 1098966279941685268) (lf 1543626759)) (node (lf 125905424130181) (lf 6862963498122637312024) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503843527) (lf 810742494416715820) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 1071979316391034894) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 107215270084660) (lf 12617777208) (lf 112711552835723)) (node (lf 26941055131685) (lf 810734797835190300) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 954873077803057198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852433461) (lf 122606687027238) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559497) (lf 1116976280135467024) (lf 1098981674312433702) (lf 114910844559497)) (node (lf 105564995911824) (lf 136352864206876) (lf 105564995911824) (lf 105564995911824)) (node (lf 1827033) (lf 1144026467752575030) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 116012436226128) (lf 3457297) (lf 3457297))) (node (node (lf 972865490711134344) (lf 1116994971833417744) (lf 129754989428840) (lf 972865490711134344)) (node (lf 1531963) (lf 7822338308443889827870) (lf 1531963) (lf 1531963)) (node (lf 2089183) (lf 1144030867275546700) (lf 2089183) (lf 2089183)) (node (lf 3522875) (lf 103364831576076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869319544422404) (lf 927848735823216664) (lf 846773496901402644) (lf 79791760605869319544422404)) (node (lf 819747502366670982) (lf 6862999526919656341528) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 936859236700815496) (lf 7527109346167288709164) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 893005) (lf 122606553661476) (lf 893005) (lf 893005))) (node (node (lf 81605370651179753903570950) (lf 927848738104918074) (lf 1099008062188847212) (lf 81605370651179753903570950)) (node (lf 130303739125925) (lf 927833887449874460) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 1008906384169156660) (lf 5436448841) (lf 5436448841)) (node (lf 17114800375) (lf 116009886089258) (lf 17114800375) (lf 17114800375))) (node (node (lf 83418980840614172431630340) (lf 6715326490739862650896) (lf 103365502369834) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 6641584558137745408030) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 139650863153210) (lf 5973286937) (lf 5973286937)) (node (lf 3408159) (lf 846754804398145544) (lf 3408159) (lf 3408159))) (node (node (lf 1279072873654468620) (lf 1144027564714082320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557187757) (lf 7379472340983537303592) (lf 106115557187757) (lf 106115557187757)) (node (lf 876611) (lf 950340894362599432) (lf 876611) (lf 876611)) (node (lf 3457357) (lf 846770197829599244) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 846773496364531724) (lf 90119)) (node (lf 1288081172555055126) (lf 139653010292752) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 103916332548268) (lf 1144008874626744360) (lf 103916332548268) (lf 103916332548268)) (node (lf 1990885) (lf 116011094310920) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 107212987154460) (lf 9002812830075578630164) (lf 110510650499207)) (node (lf 1384489) (lf 1144013271599579160) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 136352328155180) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 116010289201200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124972175) (lf 109964250579016) (lf 747687705076613156) (lf 113810124972175)) (node (lf 130304007577765) (lf 837764092583575580) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 7527109350565335220276) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783975) (lf 1098994318964588586) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516071190661) (lf 6346436645261274316816) (lf 9003074050948594499626) (lf 99516071190661)) (node (lf 64324987412501) (lf 1008898686111252510) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272265) (lf 1144026468021010490) (lf 15101272265) (lf 15101272265)) (node (lf 3178789) (lf 765699906710355976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3473755) (lf 9003074034455920082956) (lf 1335443)) (node (lf 123708011454609) (lf 6198817661073102192664) (lf 123708011454609) (lf 123708011454609)) (node (lf 139650460467358) (lf 1144013272673321000) (lf 139650460467358) (lf 139650460467358)) (node (lf 7852597349) (lf 116007872430092) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399558) (lf 927848736225869854) (lf 90170691747876) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 1144016570134511640) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 1144030865128063020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017630414) (lf 134154579869812) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 26939175837705) (lf 136353133649996) (lf 9002812838871671652388) (lf 26939175837705)) (node (lf 61026184060971) (lf 105565196288028) (lf 61026184060971) (lf 61026184060971)) (node (lf 1990867) (lf 7822338320538517733428) (lf 1990867) (lf 1990867)) (node (lf 16846250171) (lf 1062965522482430002) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 1008900884195016720) (lf 936845486496284720) (lf 10268893319)) (node (lf 846776247694688404) (lf 7527082316872943042590) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 123158994092108) (lf 1810643) (lf 1810643)) (node (lf 3309867) (lf 846774595607740424) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1071960074937548814) (lf 11074084997)) (node (lf 29140078370853) (lf 6862945483724127797272) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 1117002670025539624) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1004396184921784334) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 12886237230) (lf 1062942981286101034) (lf 15944059559947)) (node (lf 32438747504683) (lf 7822347312344609701912) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 954865381221548078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 860209) (lf 122606553202724) (lf 860209) (lf 860209))) (node (node (lf 97317584773263) (lf 6198790635077291409424) (lf 792724800862027814) (lf 97317584773263)) (node (lf 3288719377) (lf 136351924568092) (lf 3288719377) (lf 3288719377)) (node (lf 9002984002601856041108) (lf 900825490804768822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 129754989428819) (lf 3318163) (lf 3318163))) (node (node (lf 10330573028832560971784) (lf 1116991673298485264) (lf 129754989428792) (lf 10330573028832560971784)) (node (lf 16577388711) (lf 1144016570537164830) (lf 16577388711) (lf 16577388711)) (node (lf 6241820701) (lf 1117005970707955784) (lf 6241820701) (lf 6241820701)) (node (lf 3506485) (lf 6272559594774731063308) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355786375) (lf 107215269789712) (lf 846766899831537684) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 1008900884731887640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 927836086473179180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 950352989795991572) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 139651064430644) (lf 114361827065936) (lf 918813498284261508)) (node (lf 59926403964941) (lf 954849988058529820) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 136353132675118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641205941) (lf 122606687420454) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 819734300642738192) (lf 792726996664057898) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 954876376337989660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023635) (lf 1117009268034928694) (lf 2023635) (lf 2023635)) (node (lf 3375385) (lf 130856044576872) (lf 3375385) (lf 3375385))) (node (node (lf 3959644179) (lf 954868683783176208) (lf 8781713136357328388164) (lf 3959644179)) (node (lf 12685107379) (lf 1144027565653606430) (lf 12685107379) (lf 12685107379)) (node (lf 1013431976714764496) (lf 1144030867409764430) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260741) (lf 6272631652368769122316) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 8707664920497642422284) (lf 1106053)) (node (lf 10805829783) (lf 83565970948120) (lf 10805829783) (lf 10805829783)) (node (lf 17114341563) (lf 105564390932520) (lf 17114341563) (lf 17114341563)) (node (lf 1990887) (lf 116007604387848) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 112163272884252) (lf 1098959680723943444) (lf 84122371432581)) (node (lf 57727112241189) (lf 7527091320773662916632) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 1117002670293975084) (lf 13893197963) (lf 13893197963)) (node (lf 130307833036972) (lf 14966587448) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7600770206283894702214) (lf 113262785462350) (lf 846770199440212004) (lf 7600770206283894702214)) (node (lf 103915460010125) (lf 139649519812636) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 1116994974249336884) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905708437720) (lf 116011094638640) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 810731505810817156) (lf 6862945479326081286160) (lf 8707664940288851722288) (lf 810731505810817156)) (node (lf 64324987297813) (lf 6862963501421172195358) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564270233) (lf 1117009268303364154) (lf 14564270233) (lf 14564270233)) (node (lf 3309861) (lf 1062937482117349384) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3514795) (lf 103364831592462) (lf 872488965)) (node (lf 1008911880453079184) (lf 6862900447727854010392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557105825) (lf 7822239234749645635624) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693605) (lf 122604942589964) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 139651064250398) (lf 792724804620124198) (lf 2885787659)) (node (lf 57728185999369) (lf 954868684320047128) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082885) (lf 837768490630152238) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976881) (lf 950352990869733412) (lf 7449976881) (lf 7449976881))) (node (node (lf 10035389073414974177288) (lf 136353267867726) (lf 1062939679261130788) (lf 10035389073414974177288)) (node (lf 25841409253391) (lf 139650056749084) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 1117005969365778484) (lf 64327672045589) (lf 64327672045589)) (node (lf 1711434936395595868) (lf 14161510456) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282159239) (lf 819734300642885648) (lf 9003074054247129382960) (lf 12282159239)) (node (lf 1098981675319459988) (lf 6863008537417445982238) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 136353267843150) (lf 2056415) (lf 2056415)) (node (lf 3457327) (lf 882808890184990728) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 765699907515662356) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 7600815246673852039192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1144026466813050920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 116008006647822) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 15033983022) (lf 103365905481776) (lf 42334217707533)) (node (lf 129205167038635) (lf 1117009266021662744) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 109964048269358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255332403) (lf 1071979317867429924) (lf 8255332403) (lf 8255332403))) (node (node (lf 97316510998665) (lf 6862873421732043227152) (lf 936839987327336486) (lf 97316510998665)) (node (lf 106114751766697) (lf 113262583201820) (lf 106114751766697) (lf 106114751766697)) (node (lf 729111) (lf 123158188703798) (lf 729111) (lf 729111)) (node (lf 3244301) (lf 130856045215854) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 1116992772810129424) (lf 936856487249707076) (lf 88520954912905)) (node (lf 31339772715033) (lf 954868684722700318) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 1144030867007111240) (lf 15101305045) (lf 15101305045)) (node (lf 3227961) (lf 7674512144379207122956) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1122313) (lf 139651064135696) (lf 9002749779680795328532) (lf 1122313)) (node (lf 30239724216359) (lf 837753097467314200) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 139649519829036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 116011094409236) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 927848737836482614) (lf 134153036365940) (lf 918828891648401540)) (node (lf 59926403915789) (lf 774711497837576220) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 123159530078254) (lf 1712209) (lf 1712209)) (node (lf 1117027414004498612) (lf 950356289807319082) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7748434236364146507923) (lf 927820693310242832) (lf 801734195918815274) (lf 7748434236364146507923)) (node (lf 102816619602099) (lf 136353669611548) (lf 102816619602099) (lf 102816619602099)) (node (lf 2023623) (lf 139654621216822) (lf 2023623) (lf 2023623)) (node (lf 3375389) (lf 1071986468652433516) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 1008916277358034960) (lf 1099009158747635816) (lf 12550627475)) (node (lf 103916399648939) (lf 136354475524126) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976446263456) (lf 139653010849876) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408201) (lf 8707601870102859120652) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 936852085981970444) (lf 1597573)) (node (lf 106113677910169) (lf 105563317043224) (lf 106113677910169) (lf 106113677910169)) (node (lf 12550856863) (lf 136350716510248) (lf 12550856863) (lf 12550856863)) (node (lf 1925315) (lf 950340894631034892) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 17047248924) (lf 8707800032884510294036) (lf 92919001391241)) (node (lf 31338833174537) (lf 1144014371111223320) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 1117004869317263404) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 116011631378500) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394254614662) (lf 16644571299) (lf 846773497975144484) (lf 927828394254614662)) (node (lf 6936768500368374268044) (lf 12885278748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 927847088434823220) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712122584) (lf 1062965522348212272) (lf 16712122584) (lf 16712122584))) (node (node (lf 954862087049461892) (lf 7822176171160722800656) (lf 1062946276330897456) (lf 954862087049461892)) (node (lf 134702859460787) (lf 1116987276191432734) (lf 134702859460787) (lf 134702859460787)) (node (lf 761883) (lf 139654621249594) (lf 761883) (lf 761883)) (node (lf 3227943) (lf 747672308692598792) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 846770197963816974) (lf 1409392645)) (node (lf 319523) (lf 7822131139562495524888) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1008908582387138600) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1098994316951322636) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 918841537910636588) (lf 1062940782262845478) (lf 11476770955)) (node (lf 97318121808009) (lf 7527172385566955733016) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871693) (lf 139650056749102) (lf 130305886871693) (lf 130305886871693)) (node (lf 909361) (lf 116009483042852) (lf 909361) (lf 909361))) (node (node (lf 10035389090457605734408) (lf 136353670520916) (lf 1062952877159186468) (lf 10035389090457605734408)) (node (lf 11142328842871013457958) (lf 123157516566556) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762974726248130400632852) (lf 1144030865664933940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1148555360443678942) (lf 14966128696) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31337759301641) (lf 954842291477266448) (lf 1098976173398360114) (lf 31337759301641)) (node (lf 65424633258023) (lf 1008906382692761630) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728667) (lf 139652205379668) (lf 1728667) (lf 1728667)) (node (lf 3244337) (lf 1071960074534895624) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3506557) (lf 103364831641620) (lf 1105927)) (node (lf 125905692598437) (lf 1144006674529714200) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 136354475606056) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720617126) (lf 1062965520066510862) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017453136196747268) (lf 105565196288035) (lf 97867272749106) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 139654620971032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 15033958446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 1004399485067329574) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559501) (lf 7600743184681767469072) (lf 103365233934374) (lf 114910844559501)) (node (lf 105564995944616) (lf 17047224348) (lf 105564995944616) (lf 105564995944616)) (node (lf 974871) (lf 1117002670965063734) (lf 974871) (lf 974871)) (node (lf 3375377) (lf 116011630919748) (lf 3375377) (lf 3375377))) (node (node (lf 7969714099905612644488) (lf 7527109330774125920272) (lf 114361826607184) (lf 7969714099905612644488)) (node (lf 1405154423445291032) (lf 7822320294045380313118) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778271) (lf 1144027568740614220) (lf 778271) (lf 778271)) (node (lf 3440955) (lf 738678309214519308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 105564056256536) (lf 8707628896098669903892) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 123155503235096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 7822239236948668891180) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 1062965520469164052) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863553039) (lf 139651064447030) (lf 129753110380648) (lf 43433863553039)) (node (lf 130304007577771) (lf 837761893560287260) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 17047486510) (lf 5436465225) (lf 5436465225)) (node (lf 1117027413064843444) (lf 116011094589482) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 46731190542357) (lf 139647640633360) (lf 1062942977796014122) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 17047683100) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 954868686601748538) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 846753704886501384) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 1117004867438215184) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16845856939) (lf 6715389554328785485864) (lf 16845856939) (lf 16845856939)) (node (lf 876647) (lf 130856044576863) (lf 876647) (lf 876647)) (node (lf 3375437) (lf 6494019602851450667020) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1098981672567603212) (lf 1597575)) (node (lf 123708011454623) (lf 954846689523630104) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565600006302) (lf 7527082322370501181480) (lf 105565600006302) (lf 105565600006302)) (node (lf 1597603) (lf 950352989259120652) (lf 1597603) (lf 1597603))) (node (node (lf 6198790635083801870468) (lf 105564056305694) (lf 792723705108496420) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 7600896311467144855576) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1117005968828907564) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983758) (lf 14966587496) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361898509) (lf 136352865214536) (lf 801730897383931940) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 15032762396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 139650863104052) (lf 1728595) (lf 1728595)) (node (lf 17114816755) (lf 103366039068722) (lf 17114816755) (lf 17114816755))) (node (node (lf 3691192343) (lf 774698303832293392) (lf 1062952877964492848) (lf 3691192343)) (node (lf 103915996881045) (lf 136350045421598) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007691) (lf 136352865189960) (lf 1007691) (lf 1007691)) (node (lf 3162411) (lf 792708304966385672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3228021) (lf 882808890587643918) (lf 4630683653)) (node (lf 1368227) (lf 6346436649659320827928) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 954868685393788968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1004392886386851854) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 98966985670702) (lf 93469226237994) (lf 11476885643)) (node (lf 92919873962120) (lf 1144024266716020760) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510062301325) (lf 123157516566574) (lf 121510062301325) (lf 121510062301325)) (node (lf 893009) (lf 122608164306980) (lf 893009) (lf 893009))) (node (node (lf 114908697059469) (lf 17047486659) (lf 846770199574429734) (lf 114908697059469)) (node (lf 26941189365777) (lf 900822184887795740) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 864793395250806838) (lf 134704470204565) (lf 134704470204565)) (node (lf 3252619) (lf 116011631607876) (lf 3252619) (lf 3252619))) (node (node (lf 10330573011789929414664) (lf 6862999522521609830416) (lf 1098981675117740082) (lf 10330573011789929414664)) (node (lf 11437512781245968597014) (lf 7527109338470707314718) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956932425629850) (lf 7822338331533634011208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227955) (lf 846754804666581004) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617368583) (lf 107212047613968) (lf 6272631656766815633428) (lf 2617368583)) (node (lf 99517413499013) (lf 7379472332187444281368) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 819749693805674540) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 1098994317085540366) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787525) (lf 918841538447507508) (lf 10738270264) (lf 112709673787525)) (node (lf 26941055131661) (lf 819741997224149020) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967755) (lf 123158724673582) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724904574675183108148) (lf 116011094556710) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114910844690577) (lf 1143997877899690000) (lf 8781532975879558823974) (lf 114910844690577)) (node (lf 864788446778294416) (lf 139651399090204) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777863) (lf 7822347328837284118582) (lf 1777863) (lf 1777863)) (node (lf 3522833) (lf 1071979320820219984) (lf 3522833) (lf 3522833))) (node (node (lf 972865490711117960) (lf 1144016569597640720) (lf 130854501073000) (lf 972865490711117960)) (node (lf 32439015923739) (lf 1117004868377739294) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826975) (lf 136354475901004) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 882793497290637324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014209030) (lf 954870333587488792) (lf 8707655917696434176020) (lf 79791760605869320014209030)) (node (lf 1035927981128999074) (lf 864790094702608408) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 972888033719779464) (lf 7822257251347178405932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 892973) (lf 116009618112550) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044522893318) (lf 123158390063162) (lf 6494001601647080685604) (lf 81605370723245044522893318)) (node (lf 130304812884139) (lf 123156576927772) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388905489) (lf 1116992775226048564) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130791) (lf 1062965521945559082) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 864777999537651728) (lf 1062952877561839658) (lf 83418980840616371454885892)) (node (lf 31339638579221) (lf 6862945487022662680606) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 1117002671233499194) (lf 15101272277) (lf 15101272277)) (node (lf 3440927) (lf 846758102933078024) (lf 3440927) (lf 3440927))) (node (node (lf 10478164980977407000588) (lf 1008922874427899920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399665325) (lf 7527046293573482151976) (lf 103916399665325) (lf 103916399665325)) (node (lf 942147) (lf 950349690455752712) (lf 942147) (lf 942147)) (node (lf 3490125) (lf 8707628891700623392780) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 7674638245168773726220) (lf 155655)) (node (lf 1288081172555055118) (lf 139654620905488) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 105565801316524) (lf 810740295393460264) (lf 105565801316524) (lf 105565801316524)) (node (lf 1876163) (lf 122608164077576) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325703) (lf 98966985670684) (lf 103364025581588) (lf 92919001325703)) (node (lf 26940786663461) (lf 6863008534118911098904) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 139650863038508) (lf 13893214411) (lf 13893214411)) (node (lf 130307833233612) (lf 116010423418930) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113810124955787) (lf 112163072270412) (lf 6494019616045590200356) (lf 113810124955787)) (node (lf 103915728511117) (lf 918828887084204060) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858316945) (lf 7600896326860307644468) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783927) (lf 116010288349232) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235077) (lf 756683905322778640) (lf 801737494453698608) (lf 117108257235077)) (node (lf 31339638464533) (lf 1116985077168144414) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950553) (lf 1117005969768431674) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 792721504474628104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3490139) (lf 720657313769357326) (lf 1597587)) (node (lf 864779649745617040) (lf 6346391613663047041048) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953559217) (lf 6863008542915004121128) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 116011094343692) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399556) (lf 954870333990141982) (lf 1062939682751217700) (lf 7379454317793767399556)) (node (lf 31339370061833) (lf 900825488791502872) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947084) (lf 136354475638828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983758) (lf 134151156957279) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361882121) (lf 139651668533324) (lf 103365099323428) (lf 44531361882121)) (node (lf 26941189316623) (lf 900818886352863260) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 1008918478797242420) (lf 1728659) (lf 1728659)) (node (lf 1144052310303654074) (lf 1071972721737187378) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 12282175639) (lf 1116987275251908624) (lf 1062946276331290672) (lf 12282175639)) (node (lf 1098981675319574692) (lf 1008905283181117470) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 136353133625420) (lf 1810635) (lf 1810635)) (node (lf 3375405) (lf 103363220275208) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 8781532962685419290638) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 864783497632743448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 1144024267789762600) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 950356287928270862) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559941) (lf 116559171977262) (lf 1071950180540858410) (lf 15944059559941)) (node (lf 90067113590792198824411146) (lf 1117005967486730264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 123157785034798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 1062965521542905892) (lf 7047094321) (lf 7047094321))) (node (node (lf 114909770817679) (lf 6346364587667236257808) (lf 801731996895559718) (lf 114909770817679)) (node (lf 3288702993) (lf 139650459451420) (lf 3288702993) (lf 3288702993)) (node (lf 9003002017000365523092) (lf 918839889314283574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 129756533588076) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 1144013271062708240) (lf 130854501072952) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 900825489194156062) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761933) (lf 1144027568472178760) (lf 761933) (lf 761933)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 7674584206371291693076) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 1116987275788779544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 954857684640055340) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 950356288330924052) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 105565331415094) (lf 12617777256) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 123155905757212) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 139651667558446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641074869) (lf 1062965521677123622) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10134659219) (lf 837748699420655632) (lf 846773498377797674) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 136353266909212) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728663) (lf 1144030865799151670) (lf 1728663) (lf 1728663)) (node (lf 3408153) (lf 130856849883240) (lf 3408153) (lf 3408153))) (node (node (lf 10671579283) (lf 123158188392464) (lf 8781713142954398154832) (lf 10671579283)) (node (lf 12685107371) (lf 1008922875367424030) (lf 12685107371) (lf 12685107371)) (node (lf 8302034753247350751392) (lf 136354475917390) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293509) (lf 6493992581253686394892) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 103363488710668) (lf 1138821)) (node (lf 10805829775) (lf 810731499300290584) (lf 10805829775) (lf 10805829775)) (node (lf 12953510047) (lf 900812289283047464) (lf 12953510047) (lf 12953510047)) (node (lf 1892547) (lf 1071979315988381704) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454789) (lf 113262784528412) (lf 103364025974804) (lf 92918464454789)) (node (lf 31339370061863) (lf 7822239225953552613400) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772246155) (lf 1144024268058198060) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 12617777235) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927820697673220230) (lf 116561320345684) (lf 8707628904894762926116) (lf 927820697673220230)) (node (lf 130304812884133) (lf 98959536537628) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724066449) (lf 1144016572013559860) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712122612) (lf 122608164405296) (lf 16712122612) (lf 16712122612))) (node (node (lf 954846693886673028) (lf 7379454313390888255504) (lf 103365904629808) (lf 954846693886673028)) (node (lf 11363716797751741530132) (lf 7527046288075924013086) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711884953) (lf 1144030866067587130) (lf 16711884953) (lf 16711884953)) (node (lf 3326245) (lf 738665109437841416) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 846766899428884494) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 864778000074522648) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115489988768) (lf 1008906383363850280) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852564549) (lf 1062965519932293132) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 819747502097350696) (lf 91270202982438) (lf 2885804043)) (node (lf 97318121824421) (lf 123158188458008) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 105565196288046) (lf 130306155323595) (lf 130306155323595)) (node (lf 909417) (lf 1004396186398179364) (lf 909417) (lf 909417))) (node (node (lf 82209907429028706310520840) (lf 139651802751054) (lf 1098968476816965668) (lf 82209907429028706310520840)) (node (lf 61026049810471) (lf 837769590141796380) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 1144027567130001460) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816759) (lf 14966816824) (lf 17114816759) (lf 17114816759))) (node (node (lf 6715326495144419672198) (lf 837748699420803088) (lf 103366038847538) (lf 6715326495144419672198)) (node (lf 1499191) (lf 864791194616905758) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 139651802726478) (lf 1826971) (lf 1826971)) (node (lf 3522863) (lf 936852085713534984) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 792721505279934484) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 7822176175558769311768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 1008919577503580200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 116011094360078) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 17046986798) (lf 96767761514544) (lf 42334217805837)) (node (lf 837764100167843978) (lf 1144030863785885720) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898083468) (lf 112163071557678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 1098994318561935396) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 864774701002719248) (lf 91266444886054) (lf 114908697043081)) (node (lf 97318390276241) (lf 116561118134300) (lf 97318390276241) (lf 97318390276241)) (node (lf 680007) (lf 136352328237110) (lf 680007) (lf 680007)) (node (lf 3293453) (lf 134153036005459) (lf 3293453) (lf 3293453))) (node (node (lf 119307280490633) (lf 1144014370574352400) (lf 107764756840516) (lf 119307280490633)) (node (lf 31339638497305) (lf 123158188507166) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305037) (lf 139654621364296) (lf 15101305037) (lf 15101305037)) (node (lf 3277113) (lf 666609717644263436) (lf 3277113) (lf 3277113)))) (node (node (node (lf 22541666230281) (lf 107212584484888) (lf 846767999343181844) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 105563317190680) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485877768) (lf 1008905284120641580) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 950367283447365652) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 123157517459510) (lf 1062957274937262148) (lf 1171471)) (node (lf 11068532859376786292748) (lf 92362064068636) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523156041) (lf 136353669611566) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027414004367540) (lf 1004399485335765034) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1220629) (lf 954842291477118992) (lf 846774597889441834) (lf 1220629)) (node (lf 6863008549520194945170) (lf 139652204494876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630359) (lf 900825491073204282) (lf 1630359) (lf 1630359)) (node (lf 3391773) (lf 1099008065611399276) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 1117002668414926864) (lf 9003083094431732973676) (lf 12550627467)) (node (lf 12550824107) (lf 139653010407454) (lf 12550824107) (lf 12550824107)) (node (lf 843877) (lf 139654621462612) (lf 843877) (lf 843877)) (node (lf 3424585) (lf 6494001588452941152268) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 103363489103884) (lf 1138823)) (node (lf 123705863954585) (lf 900803493189877784) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114292407) (lf 139649251393576) (lf 17114292407) (lf 17114292407)) (node (lf 1925283) (lf 1004392886252634124) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 756694358199435294) (lf 8781713109969049321492) (lf 110511187435657)) (node (lf 57728185999399) (lf 864793393237540888) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 1144026467081486380) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 116012436684880) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 16644595904) (lf 7674638258362913259556) (lf 1187857)) (node (lf 8707709976289488486564) (lf 112155286683676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 954868686199095348) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712106200) (lf 1071979318672736304) (lf 16712106200) (lf 16712106200))) (node (node (lf 954862087250813060) (lf 1008898685171728400) (lf 882808892869345328) (lf 954862087250813060)) (node (lf 99517816152213) (lf 1144008873955655710) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 918844288031883336) (lf 778315) (lf 778315)) (node (lf 3260711) (lf 846767998537875464) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 846773496498749454) (lf 2483134469)) (node (lf 352291) (lf 1008893188150378520) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1116994973444030504) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 950340894765252622) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 123156846370860) (lf 1071947981517602854) (lf 13624254603)) (node (lf 792726454291169416) (lf 7600959361861928157208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323589) (lf 837769590141796398) (lf 130306155323589) (lf 130306155323589)) (node (lf 893033) (lf 122606552809508) (lf 893033) (lf 893033))) (node (node (lf 79724190736521) (lf 139652205404244) (lf 1071960076413943844) (lf 79724190736521)) (node (lf 11142328842871013425166) (lf 136351656099868) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 102762974726246480931749908) (lf 136354475704372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 129756532932664) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 123154966364176) (lf 103366039240754) (lf 31337759285257)) (node (lf 11437233557518980268054) (lf 1116992773749653534) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2056395) (lf 16644833472) (lf 2056395) (lf 2056395)) (node (lf 3260721) (lf 1098981672299167752) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 87970863185940) (lf 1006706695)) (node (lf 99517145063557) (lf 774702701878804504) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 139653010489384) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 1062972117136277518) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 105565197197364) (lf 103366039699506) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 756691601501437980) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 16644571182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 950357389050527782) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773257) (lf 7822104113566684741648) (lf 1062952877293404198) (lf 97317584773257)) (node (lf 97318323159184) (lf 954873077803057180) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038938879508502) (lf 1144024268729286710) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3408145) (lf 1062965523690389572) (lf 3408145) (lf 3408145))) (node (node (lf 972865490711134356) (lf 7822257235954015617040) (lf 1062963873886077008) (lf 972865490711134356)) (node (lf 1405154423445192728) (lf 1117002669354450974) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1843423) (lf 1008922878454431820) (lf 1843423) (lf 1843423)) (node (lf 3473723) (lf 765699906978791436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79790579942186610048679940) (lf 107215269855256) (lf 6567833605142233874452) (lf 79790579942186610048679940)) (node (lf 100616656707719) (lf 136349642768408) (lf 100616656707719) (lf 100616656707719)) (node (lf 972891882211819716) (lf 1008906383632285740) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 1071972719723921428) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 105565599850554) (lf 130852622024808) (lf 43433863667727)) (node (lf 103915460059301) (lf 900812289282998300) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523123217) (lf 17047683118) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023543) (lf 950367284923760682) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 6198817656675055681552) (lf 882808892466692138) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 6346436652957855711262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385289) (lf 123158188736570) (lf 5973385289) (lf 5973385289)) (node (lf 3522845) (lf 8781280757807751200776) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 1144026465202438160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224218816401005428890) (lf 6862963506918730334248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942183) (lf 1004379691844468744) (lf 942183) (lf 942183)) (node (lf 3391821) (lf 6567806579146423091212) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 8707745985290935238668) (lf 1204363)) (node (lf 106113677861009) (lf 123155503087640) (lf 106113677861009) (lf 106113677861009)) (node (lf 139650863153334) (lf 7822230227550390878248) (lf 139650863153334) (lf 139650863153334)) (node (lf 8929278100447367282850) (lf 1004396184787566604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 107215269904414) (lf 801730904363253796) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 7822257240352062128152) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 1144027566593130540) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 129756533358700) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 26939175854089) (lf 139651400097864) (lf 846774597486788644) (lf 26939175854089)) (node (lf 8707709976289488437388) (lf 16643375132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 696403) (lf 1008916279773954100) (lf 696403) (lf 696403)) (node (lf 17114816747) (lf 116011094655026) (lf 17114816747) (lf 17114816747))) (node (node (lf 3691241495) (lf 6862963493724590800912) (lf 1071960077219250224) (lf 3691241495)) (node (lf 134702859460773) (lf 139648580304926) (lf 134702859460773) (lf 134702859460773)) (node (lf 614427) (lf 139651400073288) (lf 614427) (lf 614427)) (node (lf 3195179) (lf 846773496096096264) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 936852086116188174) (lf 4630814725)) (node (lf 1400995) (lf 756688303369289752) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 123158188589096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 950350790370050062) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624500363) (lf 100060054863918) (lf 103365502828586) (lf 13624500363)) (node (lf 96768366002312) (lf 7822338305145354944536) (lf 96768366002312) (lf 96768366002312)) (node (lf 130306155323533) (lf 136351656099886) (lf 130306155323533) (lf 130306155323533)) (node (lf 892977) (lf 950373881590972452) (lf 892977) (lf 892977))) (node (node (lf 88520417992841) (lf 17047683267) (lf 792724797640802342) (lf 88520417992841)) (node (lf 3288719405) (lf 918836583665713180) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 1008908583326662710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 116012436914256) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560988180) (lf 864790094165737488) (lf 107764756545592) (lf 10330573028832560988180)) (node (lf 12282388647) (lf 7822257243650597011486) (lf 12282388647) (lf 12282388647)) (node (lf 1810525) (lf 1008918480139419720) (lf 1810525) (lf 1810525)) (node (lf 3277107) (lf 8781289767206029213708) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 6493992585651732906004) (lf 9597689991)) (node (lf 125906229502117) (lf 7527046284777389129752) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 837764092583591980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 116009215361044) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 123157383241780) (lf 129753110380600) (lf 112711552868493)) (node (lf 59926672416811) (lf 837756396002066460) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967751) (lf 136352864206894) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641320661) (lf 950367284655325222) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6493974569610265067656) (lf 756683904920027152) (lf 936839988938145830) (lf 6493974569610265067656)) (node (lf 1466419) (lf 954875276826345500) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 1117005969499996214) (lf 2023641) (lf 2023641)) (node (lf 3227925) (lf 1098994321514725456) (lf 3227925) (lf 3227925))) (node (node (lf 2080612379) (lf 900825488254631952) (lf 1071986466303623276) (lf 2080612379)) (node (lf 67623924949035) (lf 1144026466141962270) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890961617) (lf 139654621397068) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 1062937482385784844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209028) (lf 123158389784600) (lf 801722101290909716) (lf 79791760605869320014209028)) (node (lf 1035920284480454790) (lf 7379508360984463310872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 972891882211819656) (lf 1008908582655574060) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315497005) (lf 122606687879206) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365067) (lf 136352529596474) (lf 747687701855387684) (lf 87420906365067)) (node (lf 130303739125901) (lf 136350716461084) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448785) (lf 1144014372990271540) (lf 5436448785) (lf 5436448785)) (node (lf 16712130743) (lf 1062972119015325738) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237060) (lf 7822131135164449013776) (lf 1071960076816597034) (lf 83418980840616371656237060)) (node (lf 64325255864371) (lf 7379454321087469649950) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368585) (lf 1144024268997722170) (lf 14564368585) (lf 14564368585)) (node (lf 3473695) (lf 7231790284410349322248) (lf 3473695) (lf 3473695))) (node (node (lf 1279072873654419468) (lf 1117009265484791824) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557138605) (lf 7822194198753371848744) (lf 106115557138605) (lf 106115557138605)) (node (lf 106994141370981130044981282) (lf 950352988990685192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539277) (lf 9002776796880513089548) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155659) (lf 3539279) (lf 8707655913298387664908) (lf 155659)) (node (lf 1288081172555022350) (lf 711652306021744664) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953542839) (lf 819747494782418984) (lf 12953542839) (lf 12953542839)) (node (lf 1876131) (lf 950367282642059272) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 12886237212) (lf 936830091722686484) (lf 110511187370119)) (node (lf 31338833174565) (lf 864791194214252568) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 7822320301741961707564) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233580) (lf 122607493185586) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113810124955783) (lf 112163273834572) (lf 6567806592340562624548) (lf 113810124955783)) (node (lf 130304812916909) (lf 123156845395996) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085573321) (lf 7822257255745224917044) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 122607358115888) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 6641584550441164013584) (lf 846774598292095024) (lf 117110136316053)) (node (lf 64325255864357) (lf 1144006674932367390) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272217) (lf 1144027567532654650) (lf 15101272217) (lf 15101272217)) (node (lf 3227941) (lf 87970057486344) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 846758103335731214) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 711652307095502872) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953559201) (lf 864791195287994408) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 950367282910494732) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 123158389833758) (lf 1098968479770247204) (lf 1138699)) (node (lf 57728186064937) (lf 918839887301017624) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939107644646129676) (lf 139653010522156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976937) (lf 950350791846445092) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398541) (lf 954876383787122766) (lf 936838887815708708) (lf 44533509398541)) (node (lf 61026184060967) (lf 123157382332444) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 1117004869854134324) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 1098994319501459506) (lf 1007725) (lf 1007725))) (node (node (lf 10671546515) (lf 1144008873016131600) (lf 1071953475720249392) (lf 10671546515)) (node (lf 1098981675319574676) (lf 1116991674238009374) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 139651668508748) (lf 2056413) (lf 2056413)) (node (lf 3457325) (lf 74773770469384) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8781587005880947834894) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 7379454317788934766616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172896167502018) (lf 7822338313941447966760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1004399483456716814) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 116561319460910) (lf 1098971778305130538) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 1144027565250953240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 136351924568110) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 663601) (lf 1062972118612672548) (lf 663601) (lf 663601))) (node (node (lf 114910844559503) (lf 684626311284719632) (lf 846774597621006374) (lf 114910844559503)) (node (lf 3288670225) (lf 109964048269340) (lf 3288670225) (lf 3288670225)) (node (lf 729159) (lf 927847088569040950) (lf 729159) (lf 729159)) (node (lf 3293449) (lf 129757338894444) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 7822239221555506102288) (lf 134153036005432) (lf 84122774184073)) (node (lf 31339772813353) (lf 918839887703670814) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755165) (lf 1008922878185996360) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 846758103201513484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 123158389719056) (lf 8707601874500905631764) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 1144008873553002520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 123156845412396) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 950357387842568212) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 107215270101046) (lf 129754989854828) (lf 918828891648401546)) (node (lf 59926672416805) (lf 136350045290524) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 136353266909230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134705544077493) (lf 1071972720931880998) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10403094675) (lf 105562780172304) (lf 8707655929791062081578) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 139651801792540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827015) (lf 136354475720758) (lf 1827015) (lf 1827015)) (node (lf 3424537) (lf 134154579509352) (lf 3424537) (lf 3424537))) (node (node (lf 10671579275) (lf 136352327925776) (lf 1071986461069115496) (lf 10671579275)) (node (lf 12685107355) (lf 1117009266424315934) (lf 12685107355) (lf 12685107355)) (node (lf 1013431976714764448) (lf 139654621413454) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342661) (lf 738667308461096972) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1062926485121597452) (lf 1204357)) (node (lf 8191075032088930599054) (lf 819738698689249304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341559) (lf 927833887449923624) (lf 17114341559) (lf 17114341559)) (node (lf 1892515) (lf 1098994316682887176) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 15033983004) (lf 1062952876085444628) (lf 92919001325701)) (node (lf 26940786663433) (lf 1008906382290108440) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 7822338316140471222316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307430383788) (lf 14161510560) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 927828394321764490) (lf 15033958563) (lf 6567833613938326896676) (lf 927828394321764490)) (node (lf 130303739076749) (lf 100059182383132) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 900825490670551092) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905708437720) (lf 950367285326413872) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954862087250813074) (lf 7527028265980833103888) (lf 936845484885475376) (lf 954862087250813074)) (node (lf 103915996995749) (lf 7822194193255813709854) (lf 103915996995749) (lf 103915996995749)) (node (lf 761931) (lf 136354475753530) (lf 761931) (lf 761931)) (node (lf 3162407) (lf 846766899026231304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 6494001589552452780046) (lf 2483101701)) (node (lf 1008911880453030032) (lf 7379409281792660979736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 565315) (lf 7527109343968265453608) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1062972117002059788) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 837761900606865448) (lf 103365234393126) (lf 9597722763)) (node (lf 92919941079177) (lf 136352327991320) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 123157382332462) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 1004399484933111844) (lf 7449944113) (lf 7449944113))) (node (node (lf 10035389090457605750796) (lf 123159530725460) (lf 936852087592583204) (lf 10035389090457605750796)) (node (lf 61026049810447) (lf 105565330522140) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 1008922876843819060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816751) (lf 116011630624824) (lf 17114816751) (lf 17114816751))) (node (node (lf 1253401) (lf 105562780319760) (lf 936846584397103154) (lf 1253401)) (node (lf 31339772796967) (lf 7527091324072197799966) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 123159530963028) (lf 1728715) (lf 1728715)) (node (lf 3178801) (lf 103363220668424) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 801728704534691860) (lf 13221666949)) (node (lf 99517413531813) (lf 1008898685708599320) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 1008922876038512680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 116008007041038) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 17047248942) (lf 1062946279820984368) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 136354475474968) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695823) (lf 113262583201838) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 950352991003951142) (lf 16846332147) (lf 16846332147))) (node (node (lf 97317584773261) (lf 7379382255796850196496) (lf 1062940778772758566) (lf 97317584773261)) (node (lf 106114751766673) (lf 15033958428) (lf 106114751766673) (lf 106114751766673)) (node (lf 778311) (lf 139650863120438) (lf 778311) (lf 778311)) (node (lf 3162383) (lf 134154580099188) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394313) (lf 864793392700669968) (lf 1062957276816310340) (lf 119307817394313)) (node (lf 11511025036863824265240) (lf 136352328040478) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832804045) (lf 7822347340931912024140) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 8707529812508821061644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 878288798956634136) (lf 6494019607249497178132) (lf 40133852274697)) (node (lf 88859811120685952419553314) (lf 900803493190025240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99135754527527676485861384) (lf 1144013272941756460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 950373880517230612) (lf 16846250155) (lf 16846250155))) (node (node (lf 25840603766799) (lf 123158390030390) (lf 1098986071956291652) (lf 25840603766799)) (node (lf 97318390292645) (lf 810740295393411100) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 139652204494894) (lf 5436465229) (lf 5436465229)) (node (lf 9150688575524852891828) (lf 950357389318963242) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801122323) (lf 123154966216720) (lf 8707664936990316838954) (lf 46732801122323)) (node (lf 8929061901273753084066) (lf 16644833308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023575) (lf 918839889582719034) (lf 2023575) (lf 2023575)) (node (lf 3440925) (lf 1099009165123027054) (lf 3440925) (lf 3440925))) (node (node (lf 837756402512576650) (lf 1144024266179149840) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12550824091) (lf 139654621020190) (lf 12550824091) (lf 12550824091)) (node (lf 876645) (lf 17047683296) (lf 876645) (lf 876645)) (node (lf 3457353) (lf 846767998806310924) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1062952875548573708) (lf 1204359)) (node (lf 106113677910161) (lf 918817891967795224) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114292383) (lf 6862999535715749363752) (lf 17114292383) (lf 17114292383)) (node (lf 1990851) (lf 950350790235832332) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 810737553727979550) (lf 747687708834709540) (lf 110512261177481)) (node (lf 57727112241161) (lf 7379535382582227583000) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 7822347323339725979692) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 122609506451536) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 17047224483) (lf 792723701350400036) (lf 9346855575561)) (node (lf 8707655931444491223180) (lf 113254932529180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 123158188687412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 1098994319367241776) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1116985076228620304) (lf 936852088397889584) (lf 1237015)) (node (lf 134702322573477) (lf 105563719843870) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 927851487286640712) (lf 680011) (lf 680011)) (node (lf 3309863) (lf 747672311913824264) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 846774596010393614) (lf 4630618117)) (node (lf 417827) (lf 1116979579207270424) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 918839888374759464) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 116009215311886) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 123158389948460) (lf 792727003643379754) (lf 10403045515)) (node (lf 96768366002340) (lf 7822320290746845429784) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912724033677) (lf 105565330522158) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 103365099544612) (lf 7315726417) (lf 7315726417))) (node (node (lf 88520417992845) (lf 16644833475) (lf 1098981674178215972) (lf 88520417992845)) (node (lf 1450033) (lf 139650190983196) (lf 1450033) (lf 1450033)) (node (lf 134704738771093) (lf 139653010587700) (lf 134704738771093) (lf 134704738771093)) (node (lf 3195139) (lf 130856044576824) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846101) (lf 136349105897488) (lf 1062952878098710578) (lf 48932092846101)) (node (lf 11437512781245968695334) (lf 1144014371513876510) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1663131) (lf 17047486656) (lf 1663131) (lf 1663131)) (node (lf 3162419) (lf 8781532959386884407304) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 1062937482922655764) (lf 2617319431)) (node (lf 125906229469349) (lf 6715389545532692463640) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512007) (lf 139654621102120) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 1071972719321268238) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787531) (lf 105565196410932) (lf 1062947379332612146) (lf 112709673787531)) (node (lf 1417261) (lf 86864505847836) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 17047224366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564565) (lf 116009617260582) (lf 7852564565) (lf 7852564565))) (node (node (lf 114909770817673) (lf 1008889889078575120) (lf 1071960076548161574) (lf 114909770817673)) (node (lf 105564995944592) (lf 123158724673564) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777875) (lf 1117004869988352054) (lf 1777875) (lf 1777875)) (node (lf 3440913) (lf 1071972722945146948) (lf 3440913) (lf 3440913))) (node (node (lf 972861642219094152) (lf 1008908580776525840) (lf 1071971073140834384) (lf 972861642219094152)) (node (lf 1405154423310975000) (lf 1144024267118673950) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1827023) (lf 1117009269511323724) (lf 1827023) (lf 1827023)) (node (lf 3506491) (lf 792721504743063564) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605864921497911300) (lf 918841536568459288) (lf 792714902036152340) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 139648177651736) (lf 127005875298439) (lf 127005875298439)) (node (lf 7969930299079227113608) (lf 1116992774689177644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 893029) (lf 1098994317488193556) (lf 893029) (lf 893029))) (node (node (lf 81604190059559036492267526) (lf 107215270133818) (lf 1071986464424575084) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 918826688060915740) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 864791196093300788) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 950373881993625642) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801187861) (lf 711647909048991760) (lf 936852087995236394) (lf 46732801187861)) (node (lf 1482805) (lf 756691601904173086) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 136352328269882) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 6493893499862860808200) (lf 3359007) (lf 3359007))) (node (node (lf 1279072873654468628) (lf 1117005966949859344) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557187765) (lf 864785697729773608) (lf 106115557187765) (lf 106115557187765)) (node (lf 942187) (lf 950337595827666952) (lf 942187) (lf 942187)) (node (lf 3440973) (lf 765688906225369100) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 8707800028486463782924) (lf 1335435)) (node (lf 123705863905425) (lf 136349642620952) (lf 123705863905425) (lf 123705863905425)) (node (lf 139650863153310) (lf 1008905283852206120) (lf 139650863153310) (lf 139650863153310)) (node (lf 1876069) (lf 950356287794053132) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 900827138461597726) (lf 90170691354660) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 1008908581313396760) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 1008922876306948140) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877774) (lf 130856044986478) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 44531361898505) (lf 954875282128011340) (lf 7674647265562168016932) (lf 44531361898505)) (node (lf 26941189349415) (lf 17046028316) (lf 26941189349415) (lf 26941189349415)) (node (lf 1745107) (lf 1117002670830846004) (lf 1745107) (lf 1745107)) (node (lf 17114816699) (lf 950367285460631602) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893331) (lf 7379472327789397770256) (lf 1098981674983522352) (lf 10268893331)) (node (lf 134702859460757) (lf 6862999530218191224862) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007643) (lf 927853686309896268) (lf 1007643) (lf 1007643)) (node (lf 3244331) (lf 7674638242969750470664) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 103363623321614) (lf 9463472261)) (node (lf 1466531) (lf 6641584554839210524696) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 136352328122408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1004393985898496014) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 102265520603182) (lf 882798996190953514) (lf 7453250302387237781643)) (node (lf 96768365985928) (lf 1117004867975086104) (lf 96768365985928) (lf 96768365985928)) (node (lf 130305886822541) (lf 139650190983214) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 1004417077119418404) (lf 7315529777) (lf 7315529777))) (node (node (lf 97316511015049) (lf 684626310076760080) (lf 846773498109362214) (lf 97316511015049)) (node (lf 26941189333009) (lf 954865381221548060) (lf 26941189333009) (lf 26941189333009)) (node (lf 8117540287063797563540) (lf 1116994974383554614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3285391) (lf 14161510504) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252196339615170568) (lf 7822230214356251344912) (lf 114361826410552) (lf 84628054252196339615170568)) (node (lf 16577388723) (lf 1008908581716049950) (lf 16577388723) (lf 16577388723)) (node (lf 6241820749) (lf 1117004871196311624) (lf 6241820749) (lf 6241820749)) (node (lf 3309875) (lf 720657313635139596) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 6567779561946705330196) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7600833261072361553944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 900814488306303020) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 950349691261059092) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835717) (lf 123158390014004) (lf 134151156957240) (lf 112711552835717)) (node (lf 24741897609229) (lf 105563719712796) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 139651399090222) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641320629) (lf 1004417077253636134) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7674638247921714299016) (lf 79167924437008) (lf 8781587019075087368230) (lf 7674638247921714299016)) (node (lf 32439284441139) (lf 136353132675100) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777815) (lf 1144027567264219190) (lf 1777815) (lf 1777815)) (node (lf 3277077) (lf 129756532932712) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 918839886764146704) (lf 1099008064067895404) (lf 3959660571)) (node (lf 1414197357163462682) (lf 7822347315643144585246) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 123709890896033) (lf 1008922878588649550) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178821) (lf 1071944681640542220) (lf 3178821) (lf 3178821)))) (node (node (node (lf 84122371432583) (lf 136352529317912) (lf 846774596413046804) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 1008905282778464280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 972891882211803272) (lf 1116994973712465964) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315497005) (lf 116009886548010) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431691) (lf 139651064479802) (lf 846768000416923684) (lf 113809185431691)) (node (lf 103915728511141) (lf 139649251344412) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416017) (lf 864793395116589108) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 1071972721200316458) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516071190675) (lf 1116979578670399504) (lf 1098981674580869162) (lf 99516071190675)) (node (lf 29140480991253) (lf 7527028273677414498334) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 7822338323837052616762) (lf 16711885013) (lf 16711885013)) (node (lf 3490079) (lf 7674512142180183867400) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 1144030863249014800) (lf 1302559) (lf 1302559)) (node (lf 105565801365684) (lf 1008900885805629480) (lf 105565801365684) (lf 105565801365684)) (node (lf 1892581) (lf 950357387037261832) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 6567833600744187363340) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p30779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d940de47678376171c0648767241607d2979c1df25a94bc606481f4a5df12142dd52ed8baa4b8a975c4e1021d4ba604a9212a5cf022c03f802687730ee43e2c3df0f8a1f4642687d0a5cb147421c852ea5c7161c2f3481590ae20542aa52e18dfe1c0c30e48059072201296fc06f038130060b981bc892f125c60052dd81923f7296dc35f03b515060c38540a5b30e240dd52d78dfa1c3a96ac17103ed300e03781ba892f125c60152778a3e49da3c0c7dd0f014b4e86c90eb070e4282963c5cd0a1e17923e3c8430f8d4afe421876697ff1bec37b861c9077210441d4497892e1be4387858517fd4ac638e871b0c3947f6023818b17fb00740744bfb865e46725fbc51f0b9e150229ec51f0a811106220853c890312042654bf58a3e14f21b6c16906d92dd60fb87658eda1d92575c1dd03324a8c101480da3fa06f2052c199258d028e051800b0149125e24b8bf68eff1b7c371861c892f125c3bf8b7504362ffa3bfcaeb101a2ff4372877e901b174c24b86d5101a2ffa5f9c17317e31474958477f9806102c5fa871917e207842e9840f17e647d41af877f03b620ac3eb44979806176436a8bff0b0a179c2de85cb0b9a2ff45fd8aeb17ee102c20892bf17ea2dd40f087190ba6125c4158853259f19e439552b58b1a07525fcc3c9077128ee37a8712904b1754967453583ce03f410744978a3a1dcc408882503f614cc29a85a1092e15d45fd8bff24062fe24c1c5770a3a4ad2406c1dd0b86147411192bf0442260c51d8577033214cc405880d109a210c3bc87650ede08040dd92d1822e07d2967c57f0b96179a966c1e10e32174c0ce835f07be1f44965c84d0ef2080a964c45308f9212e426884aa58f174c0f08202a58b0d7c1c652c38d164b0606486791fb94afe2c2816d02e628ec95ec22103aa15bc38952bb88de4ae640587eb909a1faa956c58d25594ade421880ca56b14cc0de92b3901621343b252b18a664abe40688430ede07da956c21303420752955c1a503a94aa60788130a54f147c37086690c394a96415877e8edb21343b652a383ee1dde3bb88570ed5123624685ba8d1f175434752a18df24a7e372929d8afe1c3a94dc45108d5092601e8248a533173c220853ea52f19443278570a52b19b434e52938c2a1824030827ca52302cc070528f8f6e1e0a946c2d70d0d4a2e3188686a51349b41895287817616ea942c667059d498e05982cc81d708fc93140e781ce003407552838c121a1a940c58d03ad1336326866d099a0a02919c603246549fe11f927e8f3b18dc375478f8cba0cbc05682c68bdb016c19582310f1e09c42f685f3048e49bc93d478f84621e3c3c88845108e1e0c3ce82470bde49ea93fc169073248aa93ec2310c4e091c1e88785108e1f2293dc0ad06560b1a93cc20d083549de2e58540a4eb1624388527381720b42938c42f093e10fa937c79b0f051f9641487e4a4db12cc26085baa4d705a4934c0470315499e217852d0879499611f86090c220a0400b8374a4c7005400e82810c160dd2930c0a90232033a38ac04f0a76064a335c04f0cd51c36386855d0e2907b6330868683d707b40f58026a4bf1e7c39d9224a4bb103c34e525b8c221a7239ac7350011496633382d0a4af04641a4525584660ebc1b252538f5e0d2239bc7370011494631a8686897f19bc2dd444f886212fc227524f885e18b4296843ea49b08e4026839b04cd1ede42287b6a4971eec420879ea49310c4227524780d215c241ec6c90e7f1f8c39f883d0db54916032827ca48709e413d80150c120b52416c2391059489e11c9226a48321143c747938472014431d82648e771cec3c9523f8d0a48f633186650b7548ee11c86390da2099c0078370a4731e4491bc8470f3948b61568239246e098c2ff8601245948de005800d04fa1824168436382c60d8a3dec73f0f7948d621880510c76112a919c6110d0d1d8621880510c7611323a1c7430ec11e6e422879aa46318b429686da8f73211c3dc522f846e00140298367075a09fa916c27d099b005416844c7899a1694263474d90521d32915c6d106e548a611c80510c76098a3c3c8410f0d0b4e33880bd05a520b631c86d106e6003c13345fd8e7620b42fe522786da0dbc007860304cd1a3e2e5857b0bc91a2e34586010d1d489611a805b065609c28f5c7530223215c3bb410f821e005408851e9a3d247aa8f6c9c30db227f28f4d1ed0d5247a28f5d1ed23d5488e02b864104e147b635a86ad23d9488605c866705a9487e32686610d491fbe41c87eea43b175428f857b0ae1486e2ea85850bcd48662ea8503090a1392391c0b305e203821f7c66d0d3d0efe369823f077e0dd41f683ef017d1c862ec842088ff1c8c390861c88f311fc2ad84788cd710c429d8637089d19a633586690b75485e24485bb0cd213a290ac58b03ad484e2c581d8a4232134405520f8b8614c40fa920d901a482e421876ea41317642b8872d0b75481e2c185d50a0e48142d285e28a03175c22984850a021392902c4530baa141c27252038baa142c2e685e2a4033e447cd82951f411a8e33682d48d431a8c30486a0a3ff07048fec77710ae1d8a8fdc58d03b1076e0ef83de83a3076c2af81d0a3f3174c0ee91f4a3ef2abc6a683c91a3147d60ce8202816b02c405a85baa3e705a41b851f1846209228f7c04701c5) (ReplayFast.packedGroup 6 0x114495353b9889a18cc26453b780ca0a029dac09303a14ece37c8732a763024c0ec53af8c7649229d6c09924294eae2b781d8a75306840ec53a78aa213529d2c43724c54e8e0f091f4a7431674100539f8cc21a22911c57b24454e7603082b6a737173490d52c381ce4b0a95dc4390b7e4aec29853998daa14ca9cbc19901e206ec9cad2bf10ad4e4e22880f12726215a9a2d3450a654e4e3f6846ca723160c2f3538f8b8205d436c8532a71b16d4265538b808a02729c4c1fd270f12949c2c7f90ee14e0e02e809ca70315e421c8173264e167441c537f813a4df600b818aa6f71ccc348820709ae4de6402877ca6ef03b409553758986012c22653738b3a129a9b8c04101394dbe00e818aa6db182c37452b9a57214ba42bc77b1006215a9b5c45109a94da60228448a6cf18c43885365890e16ea9b1c5850bc54d860cc81dd04014d7e3bb8200a64f10e429884a1190b1fe44074c838b7e10e499385309903320464147eb88d21fac2504c81990a32029aec167041d32162c28c84a6b710e487653598c6e112a9abc6d50cea1caa9aac48509c51bce34a84d88ddb1bcc30186eca6a716142f541a78b3a13520b5c1a702d54d463268280a69f160c2f144d38d4e134a9a2d2b303754ce62e5857b0bc54b56028863b04cd4a9e24184d2a50b1ffc269527d8ad61c4a93dc6e50e1949c624284e4a4c7162423d856b0e21490e0ee931ca45f17342f152238b96179a90bc041008a14fa907c44317e92fce27786790942134c3ff87f295d71b7495348578ba24d12426c5812671211e2e98aea908b170c5f9483d86fa20f2421c2a124f9210611d922e9073147490748378b924b5241ac5d7242d0efe00e83be8e43176c39042498c5e0922415c23d248520a61789262904f08f49424823846649ea410c62924e1133611e84cc86c708dc1b147dd852e488a102c5d3040909b6119826c86cf08dc1b34365846e0d921b4c23706d109c6119827084df08cc13742c7846a0b1a162c23505890b2611a82c8887710bc21d443d885e10f221fc42f087d091e1188246849b08c412644d58ba21352299c51d0a6514be28e852e8403174c10042078ba6081a26cc5d109b1134e2e884d289af174426b424b8462092a122c23104891f663ee87d88e7b20ac39e477390561dca3f8c82b0fe11ce642087388ebb21043ae47cb90821f2a39bc8470e6d1f8642387e08f0b211c3c247f990721fe23d3c8390f4d1d6641c8758902f210c40b47c190861f0240cc84d10311fd642687f49037215c40d47cf90ae1f3a3edc7db10691f9e3ed87e68ea320a43a8474790521d1a3e6c8370f991d7e41b875e8e6b211439a474f908a1d3a2d0c8270b41207e41185a0903b20842d0481b903a168240cc81f0b41155640c8554902f205c2aa473d90361552004c73d00111ce639c8008a69b1904139c23304e5080e2e98202888315f42e78440a58f1754963534b8b1a4c6a1b6c23f06d9493e01d924e8f1f08d43c75273847a49ca922c23b2489488611e9220a45708fc915482d872e20b291dc39724750fbe32683ee8d4708f435142678472099a132c23904c9111e2188446889b10c4226416b8a4a05aa130c23904c1098e11c826284bf08e412f427f847609fa140c23b05010b3611e82cc8bd317542f445e78baa179a2f2c5d50bc9178e2ea85e284fb08ec13e427b847609ea13cc23b04f1151628f85448a7f147c29f45438a3e150a247c435091d11262188448889710c422544e58bae13922f5c5d50bd51176219845c85ab08f416a42cf847a0b3a168c23d05a1139e2eb84e689c7175c27144e98bae13a2399c5d90e650dce11f837286eb08fc1ba4371847e0dc21b7c23f06dd47ce11f91f2a69306948fd420f8bb6083a99ac58326690b4e11e82d2a45b0bbc91652038b06480a9a3c67921b9115622a8570a62719e498953458402167426a53438cf2120c2505341890a132299fc03f01354cf61c4838b22494cee3e88778a67307540ec818125cd14d62ed8534a5970f2c0cd8982901715dc0ee81990ba605cc28e85c90a664b2c40553378a5a3c5a99ac5d50b9a142c2f24c85990a4cce37c8712a66317240ef81f6a65f1b645f847fb90561fea996c6d50e191fae3f587f4a65706940eb53298daa1c3a993d2b908d14c9605b81ee97e317245f841b996ea06e2991c21503a94c86242931f8b9a140c261531d8ba6066410147ed90861fb23bac7dd0ee91eee42087baa6371bf438944818cea120298cc33f04d642aa98bc43908dd036e06d80268a6314742985315819207e2989c48309494c4664d850719154c3e3f688430ead4c36228846c8f5720e43d58334a6171ffc3a952f18b8e4bc2984c58d0e1d4c1e11c83a497e305dc5f853058df21c3a981c17703ed4c061d29301074d1d0600488290e814c060268262a3eb174c8fa52fd8b8e032409981fd0eab1db43aa47698fde1da292cc5c725f9204641588108eb71f743ad47ff90ae1ffa0e1c23d24b106e60e1854b03714b8e2ea821525c50eee2a585490775110628f8440a5ff0324278812ea533147c94c52fd819207f297dc55f0ade1c3a600c57718014be68aa849d1fdd03f60d085db0422083c0ec81d501fa4be2900d1430556480297cc17f25cd1eb63ee87aca5ef20e43d552f582e607da2a0c51f0a81482e2e4817125aa)) (q (ReplayFast.packedGroup 6 0x47c2a46c06900ca1392939c66705e649caa45c6610c9a138434f5489806a47c2638cc71058d521e3f38748a90b02ac18f82c6a9071c642e481dd23ea1de43b687d1109607e41f082e30e5551462c3821f258d247e490891f004d447e2c3822103a9421e3688370a0cb4194843912706fe46ba887c03f026a5142840c38506f6443a832d06521020e1488f506586f20dec8324dbd89de13cc6de54818cc21a12a3fc58d25ad4f8e2ba93e2816f059c05b8026a8fb400c88982eb233551ee16782d501660c7292ac6c924a943de87b90d10d7243d2a3cc2f7009203a2a3bc14902ae1312a3ac011003e0382a39d17922620b648cc547180820282a37d12f05be404aa36c3ab02d20dd2a35c52d18a1515ea3594571ff20b847f4545785c6515aa35d01722660b7c8bd5469869e08744a2546785c6475263cc00d003a0632581c00b002e06324cec99d1606032463c5465897a1452a31c1cb0135518600c801b25c1517e31a8262a8bb0324099545b8a06178aa2cc63904c1274ea2c80cd018e274aa2cc96501962cf2a2bc2eb2215510e024825ea36719b41675123811e021401351218566097a883cba728862ed283ed07d220e462c16c9120a20f0b74170910ea0fb45bc8b082e7220d417e83e91b322460e2482f51b3870e0e14841507da36641f41c5911aa8ab18d413053b7808e064a2c9c5c7019a07ea0fec64d276d07ce0f9859303f9514e0259451815e038a2a2c04d0a89513e02680510a7d165e3be88050ef6174c0788451102e165c26a544b8af6172c5fa944b0a79513637586370a7d512e027818aa8934a5c14052998afa4a62802c4fd01924012a23c047009614fa040c08d0102009a9eec04927b9116e057810c8203116c08084e4a88b4354829837f2141510e1af8bc0a8834fb421d416b83ca05aaa1fc747106550f62708514a64f120c26b4c878336321a269c4f90906134c99354358b9a50d2a1dc0c91f7d50c60ce8451286150e66f1869519dd50de2c185110bd550d628785e8930705d44c15433891e16eaa18c0f52833506410053e38b7e10e49f1539788a24e5a3a5c7870e951f0e3e192c4a85750aca19943122c950ce16c82e51ff150c616f9002a857444ca15910aa85f0b64173917aa85b0b848cd542b85b63fa2a14c1650359504e02694098c72099a406c199101a4c72a03c5bf0906320c35a9326a72f01bc9cb540389f24aea9f7c5bf094a321429953dd8c6a0c3c133535f8bb6176421152d1887214c2905c00d05a1325e427872a990f06645da49838b82260a63dc0ad06420b12639c2fd038520461a5831c8f8720443e14c71a46e1ec25c7c1df0b9207e252cd41308e91dce1e4920a837b05c40de41958ee61f5a0c7c195001e063a4c1c19b0db2260a4a2d40719024fbc4a28a5919452986425877894b3298410d8b8f0446268452c8ca09717003404e4a598b9207742c2840b081e1be463d8c730e324e8c3bc877d0eda212c3ac81f90192323c38785cd24061b542f18c870e5613ac281806f0d7a4aa464b49459902501c9f7894514b2103c5334a599902501c9f789450436088c52c4a5f8b0a4b5a52ec19903ba15dc0b985c3268a14cc404881302221dd4968820094b3320452c840f17292966640840714ba06642bb817314b231fc638933124061dbc64592bf1805297652c89a494b7206c3b54a5983ba15dc0b985c30b0a1bf438786d50a662024088931c94af15d49934a2581e24d7a4a2c5c30436088c5c58945144a07745328a670b0a102c52b8a590ef21df438c876d109620140fc80c914ba4c142e692030daa178c52d872b09d6140c354940914bd2e2e10d82230aee05cc2e1941b172a2e4c20586f90b0a2e2a9ccc6d526094e060378b7596ea06ea988c76d03ed31c64d2819903ba170c34580e71926032427e867927024f74988901e97172e2c9cc870e9717202440981110eea4cc45c58c71133a0664a01542788a24e5aa12d4010ed5508e02480e0a83f02e401353efa7de3292a0ec34302614fbe64f8a63283e32049f7840d17214fbea0f93ef280e32045c88c75042e268ca11941d18f9508e0cd81730b86077c99888450ede1b5495f92b7037614c4035806f086e498c64454218cce4942a0fcc9f280e506c531541d8816329aa0dc1730b86211aa0cd37909b1260e1e48982a82f16942f141bd879206f2a0ac0b305a1504e0229248a82310d42dd540f8c721ba2a06c0f50401502e0388130a813114407884d8a80f2c1c584858526662c2aa02c34301de04c2a01d3ff27463172a00c1112745295e2058a592746103c52b53ff81de081a9fed2b10e654fee08891f4a7f3078410253f78092099a9fac11101494fce31886610c394e8607893a109ad4fc60788200a7df327c2bb8a62a7db1f9c3c653eb8d321a5c30e53dd89fa120c07882010ef21df43fa8805094a1aa426b41e78e661a449ee84d8820b009c0f38105041d4fa60ee8202a7cf032433c9016a7cb11742b853e38a5e321425453e188723f6a9efc71910354f76403878104094f6e37693d98db205dc84853d78ed604443ff93a7a74e08029ead2ff0d5612929e9c60b0dd54f4631b8446a79f1b3c37553cd815e03829e5c1a503b14f2622984e2a78f166c25253c5810a068c94053c38906206a9e0c04b08914efe2b781d4a77b012c31b844ca777) (ReplayFast.packedGroup 6 0xe84a09545f8c961a7aa0ec1a5223d4c7e110922297e7120c2e28bf2a51f0eac1d186d10dd1487e0f4820ea39301bca0e51bd842206840ec853525cd468e29084330b1a1be42b8515da386403424f91bca0d710c421a931ea07715ec2e58bf49dfb10d430984330c1a142477e4f6b886210d42e6850f09853d9621884330b06144423a4f61869e3d6e1fe842c9e6717342f34f2d8df23c4278ad1c923460a348ae4f078862185c30285810a7e2fd40c386ea9e031c942dd41c7838e15c277ec69d09c53bb682f908b06f241aa771c69d09d13b7e15982629db31a544674ed3a8de45da768c34f08593b2e1f885ba9d8f13ec9f14ec39d7e45cc17391629d7f0b6417091929d7751ec18a48df8e0a237a75ad19520760c848ba4eada002403c16e8ff69d23077c42249378afe14fa477c58d0a4210cc37e88df834a15c2453c1a1256921f630e89110c3a21f449b88fb1d2223bc46f92cd114e24ea748c61d081e24ea49bce910c3921f649b893b0df23c44488887d114f1044453487d90fa244420588fb03c2223c2e48ead260a15fc4988eaf82e6211a756c6d50dca21144984ea9849e0d2c15f4ea18b121c4a74dc58d26093a46205893a9d030cf48b34e7d920e10e4486448b924a247421c893481ff03fc24584e49cb3520434286630e65320e22885c70af210e40b98531190620243ff84d29cab172c29f4b8d818e03245c648458aee2112728c0b90cda0b42723c0f5040916b62d68eed1e2a0cbc723444f809618cc2274e2b859a0b3c0068e2a98e702cc6394e438ce618723eec2330fb938fe94783689c77018404d4e318092517a715c60104c5387605982cc9c3301241314e15a4de524a708c143021d383636483689c0b010c1314df58f161d1c03a4dbd8c121a22638cc711e0e3abc1438ed298e331c475482991db131c614682851d693136030827e8f67196c16340d58bb2176c06a83fd0f652dde1ca83f48f631fb498647218c9a09ea2acc06504f10ae666780f1135d035615c8f2d0e42156406a45158082027a06ac72101aa145475d82a11d35145606a85150ab20edc0aa8e05053e3aea3c7c06104f91a9603082788b5b387470842b981aa0ae42148e908ab3035417782b99e1a3cb41538f4081ab52742ac82b901aa030416b8377049e0d2c1898c710d4a16b472c86b31c8d16b62d68f0d06521b0c7b245ad8b5a524c3c287b124ae3c32352cf3301723ab415a45ad9d963abc3578ec28acf045c02a80748ab317642ea8db68a2b17542ed822a8693015ca5642fd80c2193413e40d581aa0ae61fd83fd0bb2176c20f40d58bae17643c794970bae176435080d4848f015c13940d585ae16b43c7824706ee035401782450f0649043c287b1293e0ae417e8e3a857301ac19b823105ae0c541898e0d0d4a0d2415c85590cc2175c2ec85d50d3618fc5bb87dd0d8a3b7c25e8e7d02a214522acc06b0bae159c2ea85591bea526406e8137027611f474b8dbd189937d608a81290bb6175c057810b00a619842ec85d50d3618fc1388edf097a50f21a4c5d70baa0d2408a81291be91a962eb85db1c2a1a9472c811d069138362eb85db1c3202bc089810f00ca04dc73e831f1d01091e3c785ad066e527c12383151c1a0c4a70cc5d70bb2384490f8e191c860c7c71f4e1986420c947684e119e020c8472c4e0da956383472a85d70baa3d943628df5a8ca3d6a352c6610bae176435242478f1e16b406a82d706ee394417e8e311bea38ac31382470f0649047508e1129463862708c5d70bb61904138805300b6384405c81129d43175c2ec85db243e38641928e1101723a82728c78f1ca216b2756c5d70bb63a8602e81129cab05247504e51a95638ee7b586b91ec92dde7718b771ca138be32e82c69c3b175c2ed8323064e0ca47688e431c2b019405781128f1f1acc2d6c0d506ee3c342d6878324821e3c17982f11c5e385470c94a30d5238c270ac2f10bae176470a8e11292e016c19894ac9c2b0bc42eb85d90bb602e40878113069e014c21086a1075a38c432182728f1f3c341bb80d50b5a1e0c3cd85d70bb2176c390834f0852043c3c786a11d411e3e16b8e150f1e384418486a91ca9385670e83090d523bf2638d4a3056d16b616b82470c4e18ac2d64b7780b609c22d6cf61061238aa06ad49f1c2a3b1c2ec85db01aa16b42ec85db0f670fec20f47218bb2176c2d6c5ad0e41035675685d70bb2176c1fe80d5069e0d2c08786a11c763b2c1978b771309035675682d70bae17542ed8eaf062a52ac765865d064603540878e3b015a31c409094651d7d0356191865d05ae175c2ed811501aa31c41a48003015a1ecc71d873b0226019475494ad8c8609c2a55c5d70bb21a822d6c5ad083d52a65ce8ce901e226e2a53c6810c395296057810a9d8f527c70a82f11d5e0bf4a528ec6a947175c2ec94a2a94b1ae476154a38cda1a92a50c0b90d45303e3e683d68b5b16b42d58c0ea93f093ca4ec5d90baa3152607c36b07e92dde2eb85db16ee03c460746a58c9a1a92a4dc7db0f3152662ea8994a92f1a847184c7198e20d22a4ac64d2489524e01a82449e67175c2ed80b900ca044a1dbc3b71e663c1c14e8eb49e2316343894553870a44da1dbc3b71e220a8475743b785320a9c76143b5876e154c1da54918b121634050453b874a14ec1d1548f805e))) (q (q (ReplayFast.packedGroup 6 0x11b22a0c5810a8151368dd913706f2471a74bce951d2e16ea8a2c3c704d60d7c8a24bf78b02173ca268bf6ab0b09ac19a55838de224dc375558181520342138c05b064a09c2abfc061055e0282894d11122520a4487e5061a0c20e0c896547daafe51f41729016aaff0bac17390029fd344cc7f4947ca7cb4a5c9f2557d8cde0b3a97fc171108d135e24184f101e6135c98592fea9af535c560554982ce062a9eac51f0a461bc28e4c4ff2391157e04c92c889a3153426888188207040c2af82190b4a16a4272856d041d1fd624184f101e2171c06481dd040255243bc877d0fea1d649ea557b8e3e1ccaa71c02b0c42127ca07c46508754e861f686a297e3077c5f840fd81fa07948de46718ce20b42968c17310193176a0783a694c316142f392230b7a17346328c61160219e464084110816103c5c48c5d18b61c647578a551d361b54530872aa4cb039c96e48e591ca069437e92b8a41f1ffc08893a093a71b842bf920e8abf08642af44b18962538a2c5c57513a512a62c592d0877b19c425440eb877a0fb4075926505a9134e22884d2a80f13cca03459789ea165a3b9c19b0ee54d162bb9344990713bc64155798e321caaabbc3972aeb1b44378527d8ab649f2ab9c6d91b1555c607880ef19cd5526078954909ad55be38f93b28f571eac3be556d8c721bc27f4c2e91fd155ae37d8712aad3013413352d98c621bc20e0d2d90381559e4cb806f18850dc6292852306e130e660580f51871081e282815e840b01b41e581c0834f1ffc08880f1040e08142a881a686671a4419955658c921c22a08c5212821503ea0783a2aac7132c26384850a2d52d611f94b4890310dc24052ef810e4852273c48509cd175e2eb92ee888b111429f5561897a12cc271555f8fc220c29d0c0f12742154426c555d81de4722a59c1e129654e9e24180f1274d4eae2ae93aaaab705cc29955598c664922aabc2e1217955560268192a6b314fc9ac853caaa7013412f555184b60c4aaa7cb2b02ea2db213fc06504fd5536319863117e91da60df87692619552e023818caa93201c3c08200aa7f13cc22880f52a7d551e33d90e6aa8b14149385543833a0802aa0c6150d0d54fe34a9418aa7b19d475682e305d2458a379c4510de554ee0cc91ff040154e699d83e0aa6f017401353b9a7721312a9ac08f03060742a99c4b7278154c62e380cd03f154be8f58130aa2b5454102552d8c4e0932a95c3690be20932a94c0c703f14eeea2380e2956b13b49dd45e58a0617924a9c5870bc9110e221903a929f253c27b84ff1569253e4a784f312a51e7629f879d0a794f5e078848327ae07e2a8ec0c9270e4c52383c75b1025135624184d488ab1c1c22a44478c66111aa8bc4fd01965474a8b55278cfa3f72a87c5832a1d123e338848ea397472c24f901294c329849d144d589e21352a92c5630e65548e2ff869ea4ef15ec93b55218b06114c2838476aa3f13ec099551d825e1d6c3fe551b82da3952a8cc57b288e539a9cac4512729296628384530b062964964551789fa032c33e84a4aa2b47ac09754a38ba6528aa89c7050e65528e24180f109e2528c100854d2a2320643bc550f8a0e178aa86c4370daa40eaa85c175212154261d58631251d541e3a08796a64f13bc07a9326aa0b13bc07a820126f24c9aa81c09708f94a9e24187ff103615349535501809253029e9c5ff27a553fe14084590c9a13a2a6ec5ff29b953f630686170e125272780c6170c2610d47804ee38c1a10cc30984351dc5534e15994d2a9f7017408454f9869610b29d7c051275d53de33382d4a9eb013413243f587320fd2a79c04d29853a06161867d1d0153c612783aaa8db51b41d254ef815e0422a76c16906e553ae9ce8089057d1b3636686eb0bfe1c22a74c27904f6019c94b54e78af649dc9ac8e54889711c490b844a8b1f19f41a280cb200d12a605e82d48947128c2c784a89023093c40854e581de0d0c09754e38c66199434254e18c6a0992a6fc6670d095376304868488af115c044847aa9b7180430886eaa79f03c426a47258d9e1c9430093cea9b3017404d54d7959a10e455d54d1a9a24372a6ac6010c221ba2a69c63906023862a68d057036a3e2aa67c3bd06e95336181868aa99706649f854c986121a2aa63c6d1296d531630186110d09525e2e99496a98718d413354c18c720992a5fc6d506ba0e9aa5ec275004d4e769ce82bea1171bb484554bb9d52093c9ced39d01394dde0359376a973018404f54b78c721baaa5ac239074552ce0778204a9630b0c1f053278d2a4c9aa57c00b001a0422964c5830a0e4b22a51c48301e208049bc84d4a78f16449e3549f9ebe1abc7b4549d886614842b854998aae15940ea53bf8aba4efa95cc23f04760f128cac5630a460dcc1e24469a32a467c296907880fb14742df881880f74ae4234400180f6000403e549783c24f7aa42c3ab07461b441ba52d18346021c0e9455f8a1217942ad855f09ca16dc10749d38b7e4b424cec9d313394c562e39314837b066c0de54038aea500a95dc575257551ee16d9484a8c70104a31525586fa49522a9c3890aa550b616c942ca7ff06749ff51a38bb2468aa2dc5cd28b551e60599478a243010c890546f8b0a4c129c7c577271d09261188248905308f4414546585e6209a410c037104139562bd8e54a827) (ReplayFast.packedGroup 6 0x3f5c16b868b275e42fc86190c10c520e74a2c8283055a264aa4dc641075e1194a4d54e38c6a57f2a4dc2472936195a50bc1b512a3254406580cd127d25464a880c7142d430603581d12186412c86390bb217e06d424f852d157920c616b802b009a097c14182ad13260b8c87990ed2bea42cc32080570cae20c441987e10e8e10ec06580769327430c86090bf2152538c2328641132557feafb95fb1fa957f61ce95f8abf73f5c16b86e52bf61a2ca9a55fb884a1012afcd4db0d1957de3868fd59faa031c0658b5eabeb43cc23290ecaa6b439c17190bc9fab27cc06689709fa754d47ea82d91fa554d617282db21313f5e7eb941785ae1a2a9f6c52d0e06031c0658b5ca4270b5c0734fd785ae42dc0738fd6a3f70e74a0450b7a3f60ba417190b6a3f7430c16d90ce9faf3f5c7ee82dd1fa905fe04991fa820b0684a9a921303b20754289808502fe04129e4c5830a0e505c9e450ab8b124c6a21ec62f087a4fb4124509ba156426c1448f84abd757ac2c5454580a21512af9c0cb0cfe128a0aec35101260572af8c45109ea1362af7c5b127653d8e35586b91ec514c60b98530abdb15fc98255eb90121ffc55a55e98446486aaf3c5c32ab5579600a80e283eb170c0b981f4abc7161410d85eaabc304449f440fd8b1a03f2aefc21f2b894b9e9df8f108a831b942a041e58342084429a81e525cd4f5e0ee80c909e24f5aaeed3a70ed5576ea598777171d576604981d6abab162499955af81963f72ac5c19f2569514e25b9452aae71384350540f8c72562a003c625281d000e0038003075e0d9c2fa8272aabf45e48a9832b207d484e04c9212a8bf0cfcac2542f833e05fc95a51a3a3462462a16c0b101c55066ab98d0aa68b279c1a18cd4a5071b646eb5105974e31ae36c8be691bf176446f49ed8caa27b2630cc612135319e171910498c717fc9414c61a16e0b7c7eb4c5fa9aa4a2a62ccdb10db23462530c5710cd2517a3b3cc670ece2954530822119011d9e633876719012c0637e929e933711442e885790a3a05cc2e1934503761b543b188150dea1c423b3c1af14c2088c10d894513362e2458093390332317c6348c59035e29844a293391602086c5c481dd0332088c4cd85850af201bc63185030ece318262ccb01035e29844a2816d02e249dc3728c5898c7266c2bc819918c64fc451d859698bf317c283850b18c61fd46304a6198d22984635535d882a4cf6abe91b30e65447688e942f285a459288ed11322660b7488549fba23a27ea981c0c72b5d447688e8cf2a37b06840ec91bd027e4d7288eccf1223a3cb4539511da67a33c4981842508520f2c1e48c11195e0d2c3718c670cf64474873533d884a10a486c51ff80da15dc8ff80a4a6071c34678520f801e0dd28f9c2931f11471e8a88287225d447634386630cc233c49d98cf29c23421499e91c693ff27fc1be8387223927fe8928381235927f60b491f3080e0dca4fdccbb081e33ca4f1c45109ea03c4a0c49d58b864c0a4e3c4f7241d26fe10a95c49367083470849a1805a188c232852d087a264eaaf865692fb0bfc890496d8c560baca4445e58b9a17924aac6f10e211c0e4f18703081627fa381c9ff13c626fc4d083fd13f61c0ca7c822112da2552381c9e312fa169c207899313661c8413d87030e6526ce4f1840f138e26fc4d083fd136609acaea914892fb27ec4f195a712aa25b490d89fc92db278c20789c713aa1c64208897d03c226fc4d083fd08524e8c4b687790b92211c3b687d1109605b45c783e107be0304160835d26af0c649ab83a6abaf1b5439549a1934227f24f8c0a5267652c24d0c9a113f627544f1896d13e2086c4be89ff28de103c36a9483138d27c64fd896d0b0a26842f385cd13e2039c33f80cd1fba16142f385cd0d1526fe4df89e3081e27fa4dfc9c7137e2754aeb92cd12f9575e4f1841113fd52c60ef94b0abab0f2c4fe8f2d12a9574e38c94b083b71c640ed55d1849e0adaae7d3650c39573618c839b062d572e034827cab931614999525f8346021c9094e3f8aca155c0eb48238b96485ca7340d981b2037c01345efa4be208a126c5ef0bee38fc1264e438a42148c2d785b11c85571e82990eb07124362ae2c5870bd51cfe296873f24cd54ae3cf87870f7654aaae1c65b05910d6e183835aa37746ec8319137070644728ddd1bb20fe0e0484851bb87160dfc8dd55c1802a003404d55bf82c605e2adec6c906cd56ee313824aa90f0ebca4355b9850e092aadbd453221e11daadac219286d4d3e288934eab67087c97652df8af24b7aad8c327076956be0ca81faab5b017422d55ab834207648de81e58282079410755a98d5a1faaad3c22125d94e9e3ff811103ba4e9a081c50902050396010801301c956961cc91f2ab4716242c28518ab43005c00e810cab2f0674acb44a98016005c0c984a8ab3f059c0f7559d8cf22dfa15ac23904760ad2acdc69f0e654e16252938503f535766ae8d85259a34aaaccc0b905a9565e0ee9504ab2b0fe42165593857e0adc0308280a90f49043db82470bea0d9a000c62508ca0004a43843a816f07640ea805d008202daac8c0b90599563e292851f03255636368836eaa870784aa1558b874253d2ac4c0550056045c03b47dd8c4a1f7421d87e10f21561e0918f88a8fb00340864fe9a8fa3fa22a8c54b0aa2)) (q (ReplayFast.packedGroup 6 0x22c3528709118256ac8de88c5118e301a462c8c5180a231e83694c10e1923168d78c14918300940c94709834207643528cb5118232ac60495ab237a0f1c8c7914b05223c52307c41119e914d620888cc88bb085c22e8535244650dc66c453588ba085c0d092e919b5117610b81a10a6a117446488cb109a33aa22ec45f0bb6104420682170342161c463810303b201fc0f2860f0c32231422e921d104a1c22463c8c7104a53f20f2c2170342161c0ec81e52bbd403e2088cf309d626fa0bfc1a102fd3f6e1439190993700341334bf983360d7c5fc4c8b8dca49da601c7f309492ff60238bfd03191d9e0738fda89a7134c3b3481781e2215c38986f50b2e205c2cc93f0934b0774aee92f08f5715e46014767995232043b384d30f56322c4d28223286a1a2c9a38c929917134c3d5841117261d9c80785cd2b4e4fb4532850319364a6c9018c8aa53703c40cc84ff272a4b7a807c11509a61d9c3458c930cf22c2407380c9201d3266933936903a131fe0cc80ef193208023b3c4d30f5610445c98c7f24463284a4d876714ca54d4ad395c519362c242e692d098ff134c2078c770f5610445c9840b18fe07841118221128a4e8c58489a514ca4ce42bd87790ef61724275876d0fda211c98a816d036e06d46498e552406516c21b8c8b2536326aa9dc55d0e6554d626987ab08222e4c9118ca10816103c63f8c7703c20674a4d950514ca53cc64952d189d64b42a79c5cd2b4d526ea0d8b08a84f1424aef5403a89e50229f6c7ab267225142f453e58af24e4e0379392a6b708ec11c82b6a5eb170c97a530b8b0e516a968c509192631bc4d244d389a63202932c20d021d450692393e480f715d421c84ed08a201ea64ec41708011c1e0b9806f0b161c1ca2e44d38f561c3426982212b4e4c7c2e68f2d1946325458587ab0cf21a2c63a89a7286e32349e8935a98eb04549324c6f83ba03bc63a44d38f56161499984d294cf19e4abc44d38f56161463785e70b9a16f4911870d0daa2c2c5338c95194615dc0b9955b1012204c3ff877509a649644d344d38f56488c65181730aee16142f385cd192a16f49a994370a12323464e84d3228131be38686d50f56088c10d894526721b9427592d126162c2c53389a7172a31bc64a81dd0b92032441b93b18ee21dd43fc88550cf24dfe9e3872aa5a31eac4a2933909d61c34372821b04461614901945b25a24c2eae487aaa5a32c2c53389a7172a31bc6468c9d0af201bc0b89426a2831eac2c293532446179c65185cd02e63254a018c8300de327428489a6a24f1ddc10151158b824b42368c6d12b4942c685882a1212d44061ce9458a0db41b48c7914b050a449a836d06d222a0a34880506d850e0a648a047ab8f56329a3b2c76503753e367cd8f93050a3e327c3cf870d4a42b2757c04126fd32668f591c899131d9460040078062001a63ec21d276131d61a180c92a291eae3d58ca493471b940c548b5803600940d6949c8f871b640ba938f07921f0a3d5c70d0df21eac7508c888f571d9c9f68a630f56268c640840b116a31f2636c06f08a203cc27a81312616136245acc8109fe10445c881e12aba47ac98e47ab8df21eac2ff860b116a2c1e37888b78afe1c4a45acc8127da1b9464f85c114c610445c88eaf160d1eae3b388b7116a526c24b8c6d0dc61b7c95893b319020d0434893eb0822103c2058c99172231d463e80f504d61eacaa14c6da936125c3b38c6d1902102c63e94f3081e31d413d906ca9e732042058402a9c7453414e913ca937320437c93ed06a21c4c2bf8945085a103cac9839d2812002c046948785020af2a1fd41b160d4fb67968ca4a5a315d429951af86be0f1c8d7526d8a1a1322913d13f206a0cac8b251598bb21c84af794e8a0db09ac1af914706de0db491386d120da43fc1c59158a4cf013c22450dd83ba15dc9684205833608123e2c5c925fd0ed63e283b4a1af008401281ef2821431e0ee932ea17f01b40dc41bfa56606fa85dc1e12a75266e2e393d6901b01bc4cd454983ba20321dcc549077142e61be95bc87d30f9c1f4926ca1331984945504b836a00b403c4fd782a612dc0734f8b8dea20523a1c83d0e8610fa7c1c6b521c9383601d9266942f058ca434993802a038241fc3ad06e91d0e24880e68db7058c7064629aa6a3f6230fd55721cd00de01b8a1705be0b5c4c940378c523f5c16b87432a6a20fc02182b322423b7c8fd922906ee0e6c1c7861f006e0b8c86390bf209642e485d852d107a208201bd0ed21f2415c86b90dd006e1b6a41fcf8b05c63e0a3a1d5f705ae3f5c31a8edf0c523e24a7195fb27d91b6e29686c902c620f436d843f107e03343a1817a9dbf010c76f4a1785ae4264171943e8c530b5c3148a1705c60b7ca1fc68b2149285e16b86292132264e175868b218520c685e82df214118a67eb82d72bfe4ebc314953521c218d4418804d282653cc13190eb072a0a0c156862d21aa4364857949b21c920c6314806b20a643640e88a168c5318a4aff93af1fae0b5c418868b13254fb631a839d0d1a42ce30886f093270b8c9d7802b00d60b5c8768993073a5164a6890f32bea0a0c15686252166190402b90c18cae50fc03c499385c6415c9d790ed27da43e2418c2d7106118a6aff93af1fae0b5c85e8629106349341cd861f0c6a20c2314d0bd2bfe) (ReplayFast.packedGroup 6 0x173446f892311e2120ca8893a291d314742e481df0e3217440b993310ed6044440d885d090621a449188db844650d2459c431244623ac72a822310fe05b443493310ed6044442e48a581ba1a1a451c19923fd228610c94352446122a44fc2192869222e2e3951c9107120c27685c72a6203349c3487b9caa504c81d487783c254fa437c07d122921b6037886d0b12240a436c431086601ac037847b120521963ff95f090bb0784a65485b886205b40b9854312690e06451905f06fa0e04830481fa8ae134a40ec38521a5153688d918505b245aa03ec07d231d13be37c86130c1a566a03ec8790ba2207403e854d10c6514410f8907090613bc33c88890e32077c40f92231219207e2e2851d103e1fe42508439286e240a2a6c54d113a06848d1454d8baa23bc47380f12a861df4402877903c21c6442d8907090613c42e2854c90b71c642ea88ef11ce03c4aa18779109606740f091a30ade4c2444492030daa172448188598e561aa44f1407d903a01f4ad385cd1e5a249203ec585103a0884ae295a70b5221642ea88ef10f21744241885b1e5a1c6444981df00fa1de445593a311e5216e98f8f2d12692166010801b03424ea410781410219207643c885910b6242c40e88a5082224d240ec87910b2216c432886d09061244009890b004a06342ea83d90ba2008428e85bf103a086c111888301c621740ef817309e203249788fcb0ed6177c40d871721ad207643285bf0a3a21e442c885b10da120c2e8935310de220c0ef81730e32168440e8775256e4c542c5885d0a22227a437c87910b2216c432886d0026242c012818d0822224c20887190b7e147424184910ba2184c30281df0b4220743ba92b70d0a05cc2df85770a62077c9c781fb0b26127c269908f07fa238a436c86f08222202432c87910b2216c485887b10ca21dc436886e90f72294490886d84364e6a432c87910b2216c485886d002600940c683d910ca173490d821b1e0d21962bb858500260084450888b10ca038c10d81a903be05cc7df88e90ee6031c46d88b307fa414a436c58504464b1c45084111249216e2c2889d10ea06a4485888911ce243442d890710da218c10c92c690db15dc0cd817303be10c499888450ede1b5495f87ab0376240c0359262901b2034481485b9216243428e8875111205cc2e181df004a004c0c685d10906216c43192f127be1daa42dc49102e6184c302868509de19e464190930a22240a42cc87910b63bb4485891d1e0221ec42c886d0b824f5a780c91d0baa44b4780492d89da24b2896c1ff11693c06010802503fe0f640f781e10a421c6478085bd123e21aa48ec90b03fe088ca1b88b5123a220245ac5850baa22d248ec893126a320c48e4eed8ba2078424188751dda1de498e4eed8e3201f4485890c923f0664a51485b83c207fc1ec887910b603c448f8f0710ea066427b93f10efa20143ac92031dd93c1e2e685850baa1484012802103de3c0445ac6f9081e22d248fc85b03c2004c0128021003621dc0cc93f11216222c3bc891f134717240b9931090b7004c30980250042181400d885b10ee3c1c911818d11161a1448f817310161ca482b485b8b0a173442d89a310c5216e2e681ff0b0a17541ec8521004a008490d822303de242c42d88590e063c049cc880a9e0f241c11188649ddb240c228806f09b21acc09849a38a1e178a496c5c50a3a10e42ba949704231fcc40484a10e5214ba0bfc21102fd24ae1af907e8a9b174440c854d279d24a642289278daa51ba485c4310026009472a89a32075223637e888c8a8715fc372854290f321e448548f9882a105c45a41e98bb607a4a0848eb8b963c1a43cc879125520461fe88109147417c776837b06fe44b2446c5d50b0a527230fc61f214121e68de8927111a24b445188eb1252175452f88ef0daa202c43c48eb925a228c94d88f911d622348de8927283621e40ce81df04061de43b6933102da4af4494492d882224b295ec58d25794a6e205892ca37b10c48de86e5207624a20d4c6fd035146f68c791af8862004c0128e55263e062a0d4c5db035252728c7c6172297186c30286130c1a21f2836c575265d16ae2d885ab0ae1403e6d6869519ad40061fe84d29fef0bfc8804fe783324f9278ac3f90d1533a606680c713e9336e0a880e699b301341cd825e9993188c2328e0c97e7114421c8bf2996b18e4abb4c0d885a04f410694fa94df196ca3d48c78822231c10d8cf29193013413148c783ca1044679460f87fa0e9a0f2c8c903ca173499a921b19b9079646488c703ca10444dc860f19be33d4672851d26a61c642e084fd0cf22c7c28381df019233a4466c5d10906206c60148c983ca104446489b909fe33d490d8b1f0b9a339433c80c9265a4f8a465c5030bd12326911841119dd231e2048411199106fe2ba81bf0b1523160c9800b28f923068008fe705b23fda412c0cd0196257a384c1df0af210e406481731071085e10b8a3d00de303210bc06d00e229ba0f2c41119e6040c0f2821708222c7ca1a8ce90c1e1c246418ce48e1350dc66f460f99ea209467741e58822079453b4535879205c4828445da60e4c020f2c41119e614d422e81a1081a10442ed858729fa079222ec411119a117420888cf01f9117622e85270342085c204840d082214d4307817f0b1a4ad480781d906da)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c2248ef5007a000a0bdc51f0a4a01041cc819280073bcc73f806b085e1f946f885230a36149421381b31cc6000c1f1839106ea3c0c1d6924f0a5a078c064849b02fa05ec0d881b7000a09cc9a686470c8a15543f7846d1249000e13485630aca0f1477783af0006058c1b1874107b2016c93c8e408723148c29283e307260dca0f1c51f249e14b424d870302ae3bda0d9c51f0a4a01047e140758052112477a803d0f161d1c3c187b724820a1c6f8851b0a3e37f402b8fe31bea01d403b8e63035e15e40d984611de6063c1cf83911e063bbc1d790b924aa09cc0f186450e7a1f5c38c83e088931e2c3a384491c363fac28f86b71ff637f423893691df212d435a8efa9ff700d4143851f0a4a015c7f18df500ea398c0d7818c9fc7045c7f14feb850e01140278dfd1cc6015c0da8df500563f8e0918e411cfe108477546b79dee1b0477c44498f1a1f6c14384491dee1adc77c44498096147c25b8ef9089219047edc45f0cad1ade28f844f0d6e3bea014c0291f97189c77c4029ab7200a401780391bfa398c7e58e7e86e30ddc1bc83711ddd3f4e01f85210a4a02bca9b4fcb8a3e14947e1c1cb03193e9e73581b51c0537d6144802f070a06d46fa95b8942f285c3a24fa185ae0b747fc924d1f853e6e8cd900305c64592756d53d1d5a0b6c8b94f97aa7a464a7c9cf9305ca0ba416d910c9f273e347f582d91ff53e3616e82e71fc53dae31893d49e0f17fc300869c9e03006c01081088703154c1f183809dfb15d497249b382da162a210c42902860834112820d028626cc214822b0b0e516c2108b511ddb2f3c771ccd513ce31bc6d24e118ad61cc4271442188421c4a637c4fd18dd154e708855320c60e1c84849ff93fe513243ccb2910f2349c65889c318de2e9a76cc017003a0422765d2eb0bc538c620d9513083d383624f856698c34c2c11243498cba0cb41a444218dfa1be42104349869248e416343f387e63b2a52bc2b105f9274e0b4818c918323044e9911105b644224e9c2e505be458a475cfd318c1153e2a791a70d6a46a22a7c6a90d5a46920f4c34503d104ee057813b09c2019408644d18a9e13423eec0310fb900060188000911b11444754567807a2232015c02b0acd01ee2df807a891715e4245443d807a10f20aec21d02b914c62bb8530904715ec411493d8e0a4d72474c52511d110fe317843e90ff0b7443f493785f250820f2c21b03c91b6e1c186da926b04eca2949338aee579a492c62d1c192486021957e923b3b8c03e49199dfa01f2247c30f1c6102f605e848e8ce302f433848ff8b9e274a47ed06b00f923ee1a594ba8ed315e43b448f3868a545a478c5d1254d23be00594ea91d715d4a0348e98aca4652473c5bf14ad238e2e59518887f00f421f48df8eee4c52467d35f0502019c92348b98df63c4245ac5ff0c161bec58348ab83324e4a450c1dd2a5122765418173165522667f4831d09a5224e0da8078911b18bca20824891031074463842290ff0c8405687b28e9721fc3a5896c90ff00d424e811b01a121e669384fd1385216e84d887910b6425a43cc28f051a3e32222c5cf088921ae2898f330a2d216e14c90ac909b213442d9201054e0a947cb485b909a3e4c89e82a922992136426885b051e0a447d3485b909a3e6c14b9190909b0a3414a82931f412076426881d22520a3414a9116909b2134a7182990542450a426d0fd21f60a9c881481d850a0a2c7ed47f58c0242ca315c62b291d164687b85910d561abc8794591a19e1a9c866454986fe2072193c327216a0c8c8544327864e0c7c862453f8b1a084c9d444ef8326009c0d1884c87730d7c0f0819d07924bfc2a485910771122e27a939683d3031c09741a997ea0e8429f407d83d206a4245807d1132102c455448b835222740f4c4ef091607a448c448b89de21fc205918f10b6224c43c86130c2e18143fa848b07f20fdc90d95e911721a1c8d788e30de210ac435867b068a24d436c91aa90b7065c0ce888d11e51fd6277887f0816463c44981a910f2004c01280210036122caf495a7021621ac440890b01e2216c0c69026891710c430986050b96173449286850cf21fd44358223286e122c876480d844650da277c07d11fe463c43f807d11ee06a445a95a70b4e13ba2efc5770b861de490889272ab507a643f86130c1a1be434f957a8353228443f918f0352104443581a90c0a184c10d921b0b9a1a14009802101c6104447492c1112506a603e88f70352237c43a886300260094010801b1112242c486818d02e6043446741a990c621e427b85850352239c03e88f700260094010821510ea242c0c68889033624340b9880d2406038c48380c91f96177c0f4871f1231203643a88630b0a2032450c87f00fa228447d84091221228603e858504324b1c47488a11232105c47b48a1843218143098585258e1a1443c84310c1a104434d943711423b6433c91e291d32494208890691bf0684010801b021a487a467c879204a105c07988ce89b304c435784d89167195498648a98b9e24da42dc17110b6238a452d18f086210d430986050a1e3dac2e688a5098922460cc81dd281921fe48a807d11fa102c49e486f8446488a03ec07d112217240ef871910de21e42e886130c2e148430d84330c1a181443e893d082222a445989330a3a23a443f95a70b0e) (ReplayFast.packedGroup 6 0x386c77c86251de200b41c8839b071e398c777852d107a078c73f402d80063aac77983731df23bc40168eeb054e155c2b1871100ae386c1238ef50b5e168c31a8efb09960ba424f8c4904a6324a1c8c0031d563bcc06783731e063bc42ab85630e22015c70d82471dea010c2d785a304ce0c3477d84cb06e2127c777837d1a4d0dce291851f0ac6155c31c839d072106ce0018eab0a46147c2b1855706e606cc78183998c720e4638986ee8367091c77a80cf1cfe06cc731852d0daa0dcc28f85630aae3bc4388839086e7033c779802d1dd6015c70d8e7f0366398c1238ef51df218940018eab0a3e158c2ab839d071e3c0c77887111dde14b4153883d18a2493c12780cb1941015e77c82471dea18940018eab019e010c779830b23f63c0c02b839b071e0dcc7788e631dde0454296803b0e850e461c48d3086e7000c75580cf00863bcc18591fb1e063be41238ef50c4a147c1bb839b071e398c777852d00761b24381873f029a118c77b424780063aac06780431de600b477582390a3e158c2b285570ec218ec2388ef706e60c2c7e993f704c647ec720838f055e025c3888121048d0dce28f80031d561d8406784711dee18ec9d780431de600b477585af0ac615942d185571c361324093830d25aa098c8fd838f055e025c38882479de23bbc1e28ecf075e272a067cef11bfa3bcc0018eab0aca155c1b98e6303ae06d477c8391048e386c024830b01a6033c8fd8a7d07123c0a123c3911df2000c7558ef3005a3bac1cc92d5061a091a1ccc02d1dd637f409183911df2000c7558ef306e6398c0da85570aca075c15285611dea11ec0008465093e29f477d83891ed63c0a1c8cdfd00063aac77983731cc606d42ab856503ae00b477582a50a3e15842b1839d1e061c445658a510a5a093c77a8a65275e1d84069847d1c3612d41748efa86e7147c292804d0736064a1b8c5230a4a0f8c1b9435b849e134a139c28d04d30ebc613424b827a53620dbc13d017d034e28f85610aae11ec23e84b7275d015e0168eeb00063aac9ee8efb0d723be2018c51f0a4a5552016c0031d56092c0018eab006200b48808ef2805b06dc6fe80031d5600c4a098e63005a0a0c1568ecf1de23be402b864101a63bd423288930e8a490413983ad075e48ec77740d380ae000c75594131cc600b428f876125aa117c1bb83971126285c7774031836e000c75585630aae3c0c13480d305060ab47678ef11df21c4431180310c76493477940319df219046fe805700063aac2b085571dea11ec01884650cae20bc41992410e8e09cc03c83c9075e347c1ca8eee81a7000c7558dfd0ac2158c2ab92291dea3bc477c871108f60aac06942699de206dc6fe8e63005a000c755851f0aca155c0da81d704d20a0c1568ecf1df2015c320862313423bd43b0845f218109a60db8dfd036a000c755851f24523bd42968a4d05563be20dbc0031d560acc0db826919b23bca134c00304963aaa0dbc0031d5606dc125c2ff1de506de7318ef100063aac159851f0ac6155c76f92290bfe18e477c8ef51e061c442968c51052a1e3c76741b18c8209c2067c51f036101d623287dc8007000c778404f8626134a001c0031de500e6330869e805312f4a6440039cfe00e40018305029e10ac1ab4003807201d470d8035000637f414f8ef92b761e2c3a3804f1cc606d40158028809f3be46fe804f005300a4720404f8a3e1494ac4802b08ca06bc77a804f0319000e01c8e7f02aa10ac77c80031d9e00e452b8eff05621a9c1ad8efa807339fc77580391df2033c3628ef6819f033c12341b188be11942338ef52a663bda067c311097a336a01cce1b006a01d4775829905ca09143c487cd07ae3be477582990072090428f85250ac2158c2ab81af019e37f415f81b51cc60e7c0c68711009e3bd423d80d388ca310a067c1af1c36000c767823b0b6616bc290851f0a4a018406780d31dea011401380bf027a4e0c3818471024e3bda069ce1b006a01d414c82e5048a1e2c3f280031d9e147c21e882108c63bec77b81570e060464720948b0361033e0d98e63035e00d403a829905ca09143c5874d02e64984720813d01a6033a0d8c6af1dfd034e10694ae819f00d403a829905ca09143c5874d24c239040018ecf00c208ec2908525004e4e0c05380cf01a61abc0938eff1dee11c4a458ef5093e3bea01cc0750a3e158c2ab81b11cc600e40db87111a6205cc59441b7836e3bac1258ef882f70c5c2694039836206dc77582991cc600e403a8ef902f656ea0dbc1b71bfa01d40018ecf14ae0ac477f8ef9054209a47b586a71df509a62b185570e223082125cf6b048f1ae477d41b78362398c03a85650aae01ac0da81d7036e158c2ab8711150106de7b58efb0d6a3be20d8c0750a3e063c0d78525032601046fe829f009e3bd4317817d1c3600d4125817b981e1e2203ac377070a0e1c1bc8e631e063bbc77c82a102fa386c292871502f63bd403a8dfc82fb011cac740759ed63bec77c846505d63832001c26900060ddc1bc837111d23bcc1f18eee80073f2c0014029884239fa001c003075e3bbc29183ad0a4a0dd41f18ef28007000c70d80290f06490414382411de609a42b185651df219049a6824700b637f47208fd3026a4ae445682b7084a0c141ab400380ea08c414380290f161e0c92087b70f12)) (q (ReplayFast.packedGroup 6 0xf64004803504820d741d183a906ee0b6c123878324821e6c3c5874d015603dc11d805705820cdc06082c9074e3a7a164c32103660f64004803504820d741d183a906ee0b6c123878324821e6c3c5874d015603dc11d805705820cdc06082c91cae0e9e326817b06d3148c29093f285930024120835d0746109c0d983d90b620834718824d841a109c2b285a30aae093409e814503ae178c114424d841a168c2ab8ecb045503de1ae85630aca0f1407b831f06420da207bc35d0ac615941e280ab05b6015c3d982c70be60b247738e7b1dca18c407b811906ca38f207bc2db01560344248948080130ddc07b80091cbe058c1268ea7063e0ebc22487bd06ce17dc2fa947b24720b22126c00901ee0d7412683919d921abc760424d85b60b0419b80c1049a01840bd826d8cea198421e424d9d820a9c72f83370aca155c6fd81d7057e06d4a4a8a3d064238e2004c0f706ba0b6c16083370182148c29085650aae08e4126826d0be200241d38f4b0c72193430e83db0cc2075c7d3831914a9002607b824d04da17c41bb85650aae0e7400483910c9a0f6c0eb83d687b70abc3c743d786ee17c41ce839107ae0eb416d83db07ba11840da8e5d084e134c1278c0a88c3046416d8e0f1bf21b240b183670f6e494a1eec2a7054a382a1edca5507fa29b21ebc2db0ac6155c390824f0e2231a21c8c11905b602ac28f8e751ede00cc3648391058e1e7c3d1883b0e9a034424893af24623d5a1c8c65b072100261ce80f7049a09b42f881b307b60f741ec82db0156146c28f80090c5e37cc73a8f6f02c611841d690b90f7a1e843d982c71d3e3da432f820d061a2e2463293f90a565442004c39d07b20d7416d80ab046a38d472b8e5b0066058c32683d7075a42e43de87a100121ecc16382750cb210f22f8c23903660f641ae82db01560b0411a80c10b6616bc2908525064211841d685f1073a191405f8e351cae396c01981630c9a42e43de800904aa52f2004ce350aca155c13e878f00a6075c6fb8009054a06d443846458b6218bc74f8427041a38c2317c2db06b65252316c20d045117c611c85230a420e9c7a586390c9a187433084679e7e1ae47a2446187ae3d2c0fe8e4c87af0f5c0fe83651d3d0f5e72b835b0e4109b60d983d906ba158c2b283c504da0c7c1908edb06d338f473d8365884e49e2136c0f706ba158c2b283c5049a0ddc1b2828d075e0da41eb84490f7a56f4002816304da39cc3c8923714dd11263ca87a108370b242f9947a87af0da41d782db05820cdc060837707ae0e7418c8c5a87af0ebc73b8f6d02c629bc3cf87bb0e760d9c2fa82c886d30ebc11c835d05b60ddc29185210c6a0da41eb86610c3a18fc16487910f7248dca3d85f706ce058c735839d1ced0f5e7a5839d1edd0da636a83a7061a1b542b185570e2231da1b2c2db1db6118435c8ee0849b03dc16d80ab0646015c3cf873b049a0d9476d84490d563b921b2c28d075e190c13742c9851a0ebc137425d84ba1a4411c82c10ac2158c3298365061a390a126c24d06ca0c3435786ab1ebd093612680ab05b6015c3d1879f0cba125c91482a7015608d41bb8e711e7e3d4c0198163073a0b247b3424d849e0abc71f824c86cb1abc79f424d85b6147c4a286af1d3103de16d80ab046a0ddc07b8eb3049a197402b879f0f4639a4795803302c60e7479c835b05923cbc914830d0d563cd2164c6c90f7610bc31687410bfa18fc420424d849a0b6c055823506ee39a47958f370066058c1ce864d1e720d6c13e827b00a60eb4ade87bf0f7a1d043d085f9058d093611d85230a420c8c1908f371c961934a4a82570c3a3cc433086b91e69078e2d8952481ef3acc0d983d906ba0b6c05585630aca3cac1e28ed7063e03dc3d984491e6903de18f8f2b01561e8c3a88e89084e106c0ff820d1c96046402d80f683670b6c05581b303c609347598e691e563b5c1ce831f1e721b6c92582c4849b06cc16d80ab06ee00d412681631cd1078e0d982db01560ddc0f18e691d6600cc0b1824d849a54ac16441e3836639a412081b306ba0b6c055803302c6078c3de87a100ae119c79b41e382c600cc16d80ab046a0ddc36d836906c617ec2fb82c90f3e1ce40f1824f04aa3cac8fd8f3883c70eb4029827883670d7416d80ab046a0ddc0d983d70f06091c1b2803302c6119c36d836906c617ec2fb83ad075e0b243cf873900a64d440f14467846a1efc3de87a12b860b2416286590bf20c7c3a08053087a3b6c75384619dca112618684d2887b148c290823b0c9a09f430e8257075218c4762436586ee0b6c05581b307ae1e0c12385230a4239ac72f8239073a0d943de87a12b860b241628e730cb20c7c31a8e610c9a18721b2ce770d920ddc16d80ab07ae1ebc92a83651cc20eb40fe87211c6a0a0c190925687af1e6c3db82c9058a31ec2fb831f06ca0da41d681631c6a07f473041b383660b6c05583771cea3d2c0b183d71d92091c3c1879b0f6e0b242fb836887af0b6c055839d1ede1b6c3de87a12b860e4674f8f69061a109c6404247806a0a6412241e39db63ba41ce8ea683670b6c05580570d5e1e7c3dd878706ee06cc7388f3f1ece00cc0b1839d06d23b042f8829923e106ce36d86af1ce1033e16d84d280af0c8c717402d83963a3a001c0031d563bcc06783731e0606cc1238ef500ae) (ReplayFast.packedGroup 6 0x56c21b1c71f16822c441b1840f16590d8e2d3871f08222b740cc95e912ca1be41e493ff0ef64afc96f8ea116750d26593871f16422c8c2088ad903c2169c17e95e912c257545928c7f16190bf65948b5108222d4438f8b4315ce4b342078b3485f705d45a642f583be171c478876b25e50b2637683ff18b24242162c21d08590a6694b88ce84e31614389426f8df222dc0c7426d985a0d7c6194195a66206540ed41f183e2454a134c57b0f3909762c0879c849b4d3c11242478e263c442c28228848b0cac197915684830c4ca1584d2846f18d4318855284630cc419690372b3245b2101cf9d052e46620f8c2a321fd06de281848526ea4d0207bc21f2769029e33c8b04809f0d7c8d64033841a05141154005800a00cc07b4005809e001400180a70d7a00cca4f41b388e24da2027c04f00660b941c841b180b6541a0bcc2e91e89033e7398f6d0a5a3d52027c04f0066527c00289370005029e17d84d281030be42694057847a148c29086670c6a1872027c0331ec5011614881b0806700cc0028003008a3cac17d86bd1e6901160278005000600cc79582f500ad00ce00280030cda158c2b280450482020416b82e91ca246cc16883e507da00540538e6b1e8a393479f8f1d04da00cc153823702c63b6c1e2832500b606c41d788bd2a0d0206022800500060204055c2f509a5020602284d3000a000c17c846680b30a341538ee0808b011402c83a3000a0fb40014059866e0014001823d008a0eac02780c1063a0da4326881d0c7e0b5c1bb8525294252141d68eb9048e1e0c920805904e23b6a02cc8431c9d01160228283051a0a9414c8ea705fa37ea022c0050006013c16b83fb008a0ea4291852506ea0eb4a50837700b20f443e487cd0f0a1ed41238e391d4e0c9492b4059808a06cc1d44053802a1a8a022c0050006013c1fd83fd05f60b5c022833706ee0e4c02982b7103a02042b18565078a000ca5082470f061e2c920874d00b202a408c80d1184e02ac76a81b11e4102ae248851f075e3b9424f8edd0d4618dc006924880b3158c2b283c51c9209a471e4053800a000c1c9804f07f652841fe82fb05ae01141bb864d0d460054053827d05020a0c04080531ca61ae47274053848e1e2c3a680030cda08f429085230c3a18dc08c80d1015601640298f1e815739cc24f8e6c80b3091c3c5874d24c21e243e687830f6e08c41d680030cda147c0f8816306c60d9c2fd86cb0e820f8402c87d7254a080c34e83cf083205cc5e540819d8a1ae4760404f800a000c027805787ca46ca027c00500060cdc1d191b306d6133402782e51d71013e15b881d092d00261fd8c80800b015c0048005071e013c3618ec0809f155c1c985630e220e3c16d8337053240040d982b7187d001600286c31ce100160278057000a00241cb80cf049e155c2b187110a3e3d3c0408f3f1e760a9ca3540818a3e4ebc25a846680af1b0c798404f85b60b04027400580120b6c1608337018205e41c7800502f5011601a80331cbd0016004817907260e3c11f800505b602ac16080c106ee16bc29185210a3e158c2d185570cc21c44122803304ba3d6475e8f5d049a0a74a96878b0f1a1d343f287db1d2a02040918e09036e3d443198057008a18749dc863f1fb506de927852d01922daa040cf59006603042d985af0a42147c29280d10922015c7a8852d19921c0c6288e09036e020202bc51f0ac2155c02b425d85b602ac28f85610aae049c3628ec11e62091c3c5874d01a2124424d80571ea5093631386231d99091673786c51ce105e60bc8f3c809f0cdc060804e82f31b1479f400980121b0c7904057aab2111c022847c80a7124424f8f230c625202002c00905b602ac1bb851f0aca014c12280f7071e0e747928e671daa3c6479383230cba015c0198643051a1e7c1a485ef0e761d746ff8e49295a00147428427027a083411281af02f214b478f8761275a097424b40f781ee3cfa122c05300120b6c160833701820ddc1268245009d093616d80ab1e4a3b547588057050a3852122c2db01560ddc2918525048a3b247598ea70646015c14686430f3e1cec13783ad07c60dd2122c2db006a09343c1824705920912126c2db0156148c29292410f36015c79b8ee705320c7ca3d82c50be60f6441f826e80a7002402982db01560ddc126836507ae0e4c7b78f39074e3b321ebc2db01563d2c7958eb9074f015c937824686cb0e5c1c78f4e849b002402986c3049a0e3c79f424d80121b5402983ab0367148c29283e3299d03de3578f4a80a73c943578f208013014c004824106ba0b6c05582c1066e03041bb8e690752091c3c192410f36015c73a80f71cc208ec1d340f7863e106a029c009006a0b6c055837701ee014c02b879f0f0e091414e8f3080a703dc00481b300a60f641ae85630aca09347958e891c960f141b2424d849a0b261428ed6849b0b6c1bb85ed1dad014e07b816300120ddc2d78f370592014c7958e89049a392a164c64d05060a6c3c78e0080a70c84076864d006a0b6c055823529261e0c3cd87b7058e19642fc85f70e6a0d9c34f8053075a53fa07bc163001200d412081b307b20d7416d80ab046a0ddc291851f0ac6155c12383a307521e0c3c592410f361edc3a6805701ee0b243d982c70bf217dc39a836700a60eb49a88f690c621c4c37442c98366))) (q (q (ReplayFast.packedGroup 6 0x1c6c1b7841114660a645148177079e24aa137c2f50752030c02782470e361c7c1b5826f071a289c51a886f244625041a183dd06de28a41af8427230d0e361c683dd881e013a1edca7518de25621c6c26f05ea030c02782fd048e4b342e4871b0b4e29a4547886f129203140b683db04d109be027840f06d60bd412382fd0b921c5c13792f30ed61f3c96d87c5176909be38f871b06de0bf417a817106d60ea4061804f048e172438b95ed0daa0e34979877510aa1cac35e83cf04de41e21e7c5a7084e486a1c6c38d0f8a2eca1c6c1710b920d7c1e4838d0f82213c39586bd0d6a462217ac04f08220f3c061804f0b4e0f7417a8a812bd229fa1eeccb12bd232ba17ac72f07520bf412381df0e2e169c1ee82f5014a1de43e883e108360c8c36190f48837434435690cc87bb1cb402783cf05fa088c5d28d35283622dc69743cf81860bf412385a7079e0f7417a95c9044d0fb6213831887bb0bf40618247079e077c2e483db195e270453f80c518de31fca0d816d1a4a347494c8d2e87b71cb413843d78cf6134a1e7c1df1a6a32c45d389c3150221e463f92031a3d0ea60278425009e1cbc21483a8876b4a2c343863513fd0ea687483a78d5a43921c9c55329da27fa1c7cfb50e523ec217ac2f5174d0dae208804e86cb18e4ac94363a79a002c22d436197621b6442241c5878e0d7c0e242f5a4362e92163c59727e10a663768c6b146e05c488390828463002c9be420b82e20f3485f41c584d60ed2062c1df254652ca061cf2d048e013c06285a72b4e104420780c2818b013c2d395a71e5a34d2061cbeb259a359a027c20b038a013c061934b1a95030e10580c3038a013c38f83ff048e1c6c1d6836f018a163437c81a1075a1c7438f85b10bb21cbc14c8230818b091c061820b259a2f32061c1c5009e16340d782fd048e077c2e487170b4e235c4698d1725c656cc9a58ba1137a33dc9d1819d0ef21df43b687d11096201499881f9262a54a41f081db018a030c68883612406516c6878d1301e221dcaf8865d0d260b1c3cf875d0bfa56fc33b86d70e5507c60f88f94809f013c17a8cf714f6071437c871f07fe0bf412381df0b4e0d9490d85850bc624a468a8363083208940ad850f1a22396433c91d90d86466a1b2cd1705eb082c55682fd009e082c6a584190f8a2f32105d5c90389013e0e2871f07fe0bf4123871b075a0dbc17a835f009e4b341b48a2d0416063c555817720fd082e2d3921b0432253443988750b0a1be438d871d06ca18741058aa9041a40dc0798a6c86d3077c0b883c9106e1dbc3e0836928dd013e12382f50e3e1c6c1d6836f07fe013c55643698daa4b1217acd1714f6071437c82fd048e077c2c282f51a2a4ca442242f5838a16142d385e32436235446c86f90e3e0ffc17e824703be172438d871d06ca187417a89bd044a082c689872f041a0da4656420b8df21164105921c85eb1c5c10c850f0a122e8472c8d111a26174c9d1867909061e047a185a0859305dc0b88aaa84bb00349b742319a96334c1af91b90462451a0e2cdb505fa091c0ef85a70592161c97195b325da178c68c8eed0a16140c17a81c5179e4b346a641c58b4e1c6c12e81c50e3e16c42ec870506d50bd66cd906d1b610b2668c871f05fa091c0ef85a70592178c27582f50a12516c2838aaf106e4d143b889e71b3636943ac806f28b90bd62d382f524064d3c6d289e7071e36aa17ac5a70e3e0bf412381df0592178c2f383ff0e2e0bd42878225155e05c441b876f257e279c6cd87ab03360e4620c8d4c85eb13ac289815b155e077c2e488370ed636946d585d103be120c17a881b0d663c22164c5730af64cbc555818f02e20b221c7c5d1022a1c7c1ff82fd048e077c2e4871b0e2e13c4064931509061dac3b8881b0ff23a3425282250e5210647a6836f296e3adc78d83791e510dae8a0825d29da0f121b1c57f06c90d2636c880a848f091c38f8cff069210445cf434986921c7c1238cff05fa17242d383630b0a57a44dd871f0b4e569c53c85e303ba1c5c1b58d0318de32aa1b5d31d0efa1d644028779033213ac285945b1a0234142bc806f13c603c426884d911550d8e38f8d09048f0d241b1836b0e3e07fc6ba85a724361be4123436b85fa0d8c0ee83490b921c7c38b85a706d6569c2c295e9081e178c3e28a85129606748fa87790eda212c4ea9315153a2a64af6850b28b61b5454b885915350dae1a48f2d05fa0d8c2e4871f25fe2a7a1b1c36b0e3e0d8c2088bbe86c70dac17e83490e3e169c20895a72436103c1b18bab02e20f24213834904de42121b5c3490df21c6c38e871f0b7216d42d885a707fe23d447b8bb91aea486c2c292e304322a544e7872f0832082c10692091a7633044c18d7306ca187422c8d7106d31a54079904286cb1b8438543498e3e35dc38f8d0b05fa1c7c2d383492b4e363a1b1c41114550d2638f85b51542363c0b88411178207740cc88370ed61dbc08892bf256e08049c780ed1b1621bc4ec80f10f5636149028d7a85fb0d2417e8f2d16dd0d261a48a1d05fb0bf41a4871f0b4e1044ad38a07141a284420792cd141d0d261a482fd85fa57245a7434986920bf437c871b0e3e1c5c1b1840f06de1cbc208827106c90d9e0f08c7e809f0f24027436596362ccc57283c906be07848d891ad07be10943e991850f8e) (ReplayFast.packedGroup 6 0x1cac19b83450d86328c2a881c11eb634ca3d7d1d922620bac80a47a3863a0c4caa694de878702f41f943c187820f0c8a041d38b0e08540d081d28f43004400c858d0b1202723cace55092f12dc99c42fba8560c4c24b42c985920bec5094789984e0f2452247818f0244ba32cc65920f91e1e10e93b48cb307341bd865881d3002c00a80e8865345f419490328f0345dc16c91968ebf10cc21a84e300f91d7688e84d28e771cec269474b82ae0af22dfc5bf1df91d0e0088023031a52d23a0c1dd033232240fa473f83be2efa39ed19f20360b6c8bf473b9f361cec39e82db202d1cf68bd873b85d20b747fc4739803a003c07446598c861964355c6ab20b90c96192913a8e6b0e2485346af8892134a322c8eb09a50ee60b883b8839b1abc32241c7839a563c0e34717802e002c0c946458c8a4442385c25f19b2022a377c4f90872128a373c67b0dde1b9c86746ef8cf6430a373c2d9214911267c984488db70ba48b046d7a2d23ff417491828da71b4c16d82e320f51b4e7e282dd1f9d1b2e16782cd0c02326a364cead1f2d1adea018bf48893112435b82eb18cd1ade7f282e11fe51abe761910905ba44aa355c64305ba419a353c6a70d5641dc1bf91848d570e141bc90748d4f4444840905c8d27007400780e08cef55242dd465f85d23c1232cc2c105b2196232ec1e12a724e8a32dc63927ed1966322838520de191e170907a8c8b3afc8b14643a0e641bc173905a8c7f120c4734463a1e643b423190f08c4717fc9b645fda672172c2bd851f0baa485c04e850b2a1e11c472a85fb84ba5524a1945f98bf242c485645f98bf2436c14390a28bf30a2c14a909e8bbf43647c482ab21c914d6a9d94e887c315d40388655262d09b603683cb1f0d07560ea819f2909099613285f90816103c208834b0a41099613685f90816103c208834b244617ec2ef82651702288c5c2946f15aa1b547484265869617e41328411081e102c13685fb0bbe488c29a85fd283629041f08a508bfb103c1a58c2b18a20f861f0858522b1177e9118c09184a2dec6188a4327fe30d42ef8af28bf717e4ad385cd04da102c208834b0bf630245bd8af318de30ba2fdc5f92b4e173413283fd04da10441a585fb15aa2dfcace86428bf70d2c13280d50bf2569c2d1840f0b0e53a42e6826d069e14d41f08c070bf6576a29ad5c915f90f869d187790fa21db41fe933103b60f840b694be84db09941fe85f90816103c20880d5069e0d2c4c28535131225d44c5819d27461de43b687d1132a569c2c3826d0b462574a74862326620f84873816d0daa0c0c1d545f98bf209941fe834f0696266431f8c4b15fe17f4321c0c921ce0c247ec463f8b9a486c62b463780de2df22fcc34b18a917be3508f0714b1135e34a84d68a6b0d3c1a58943132a488c1a5834f0e0614d44ba8411133114d61a5834f132a25744cc840b131602942ef899686db0674a82426d8b9a4cd42f4898d0a0621dc4c8426584da099420384250696307c1b685350c86571c00790868a6b0db44fe86d10c0653d4969426d86960d3c212826d04ca101c20589991846488c29a85cd25da486c0c786ed2b8d14d65c38aff1896077463785ef180d09961368425069e0d2c1328987180a305c5bc80ef1846103c81594af1db214d429085f7a446064a29ad4b30efa1d6429a940500d607445778a3f18de557460d8c192406307a29ac4ff09fa30642fb8c1e84cb0db413292d324fe17e2132c26506db436486a837906fa0dec87590a1281e414a136c4250696102420686370c7e0db41369223031e571c36a90d50a6a30945788a41185615dc5f8453586be290c29a8af286db0db4ac695c68c7f10441a7834b0c7e3152321d5c7298217e2136c26d21a918fe0d092232b8a569c2c385a9223e083c0ec839b00820174283809e8c6f10441a58c228c5f182c92d46238cf2263a2fec679189517ee4c480c9185117e686c90a1070a414a132c2652b8e48ac007838c84cb0134a76860304c917de99a8c1a8beb168ca74408b843a022c0e845f383464bba2f8c5b50e5e13a22f7c8df23f114862908b828a7b1f64409452198a630b46198afb187a148462a858d22b214f49668c1e8a7b304474d86d50e3207742e4853d092e17b6ae9867b0f9e165e424872a8a7b0ff49d1933b07c31c640ee83e10582076c2e493a30ef21db44258b8f0e56030433a8319085214ae86c83af215d148662a8a4f0f8a506c60f92a1189d146e0498351057913661b7958d0da64c221cdd5a1118903de10f80930b0e31f41a880f7033e0afc026922303260e6c21644d1a246074223bc1d703a2068411544618b0a516a224cf932232459c16f9006874b063c4e983a4887b0bac3a5441b8ade15740ad815903b10f762b1866917fd0f3e10a88a6875348342c5438d872e53021b5c63506063b7c25a847d0ec10da631382a323e10d86505869514310bf62ff8dbc85eb04e422d42998cf63f7486182df214909be2bf8570848f162423b40c38dce14f2027c0c304de0bd4027824705fa0a6420787c506c24b3454643618b92169c0bb8361018a4b3454789492bd22a421b0d2cd14d10a66027840f018609bc0c782f5009e0bf4123836b071a1c7c38d836f0186063c02782fd048e077c208829906d20d821c6c41117ca1f0c5d9436b86d6104451a436b8e3e)) (q (ReplayFast.packedGroup 6 0x7740ce8c6f2a0a1c0c2848de287bf0f7c6f647a5834607621efc40b02590d76110883a83cb101c096408b8306022a096c12d06ba10446c6412d87da1eec3d2870303820d7427e80c903be084c0d085c707be569c20885a903ca37b41078343255a14fc076816d00d607ec3aa812c8f4b0d741f687bb10060f7a1b3c0cd0cfa0b0c19e82ed0f4a1ea43e787fb278e52c21aec3ed0f7607041ae870306ce2ef46378cc286cf1eec1b38be918de33ba1b3c7bb081e0d9c7968be686cf0324637881719710d760e0835d1b1a3cb46c5435d838208743da83ed0f760d745f48cef1bd650dc6e584f91bda57149a585091aca50e4a188de286bb070410e87b507da1eec1ae8f2d2b8a103c2848be719da37841b68d6286bb07043da83ed0f76087420785c719d6358438c86791bd2163498286d50e5617b44248c9f0f9e3d8496d8d2e838307041ae841116d90d760e0835d167e07042058b6c86bb20dc0e08ae30e06078438c83ed0f76171450d891f16c606641ae84fd06ce2d542c1950f0a0e114c2d284e501da08043be875916325014035847c86cf07045718a1b06ce2c6241bc35d04460704571943703820d741118a1b03322d5458c887716c614249a98b6a8cbb002caf241c18382102432e482f8192171c24193a71805197632e81c108162b3232ec3ed0f76197438180c9038213f441b8551105d20de2058cee9067141c2f5455181de1544a72465d83820d74111865d081650dc6e5482f88162fa232ec35d044607042058ded26a613ac2848de317d233bc32e93790fb91efe066952683830d743df83ed0f7610445668d8d10061c0c10d84111bda578c275882f0382378a417c1df090619e444548038e32077c10d8411081a171c08194371bc61a842e884831aca372c6778695156a20043e8881925b6574c7a490011a651efe3da835d07da1eec4018a9d177a36343df924319861de4637876d0e0654c411188d290071ed41ae882f10061c0c38c83ed0f76171c98a876b0eea044442a88330cf21cac36a946f115920ce38c85c714be1b54967480386ba088ca1b93530a12200c5198acd156e2b0c2078a8d106e29c2401c22326a614242c2871907da1eec2e3883310e2378c40187790cf2212c9cc872a90e3088ca1b88c51b9619e4441887111a73d8426948c584464d4c27595e90b4e171c9d9869111e2212433c85c7117b249c395483384464d4c2849437081e2fa46e58de3033221dc677482f8f6a0fb43dd88330e064c543b58111105e103c6f648339bda2b2c1ae83ed0f76088ca1b840f1b9222f45f38de10cf213e4419850921e2438c1fe868a917b2f9c643887719d922b65f493a31ac9229e37c883da6ce396240bd425171d200e6ad93a317bd1ed60ee81df17790d7641d835c8cbb33bc4488de286bb2da46c48ac907da1eec4538d6106ba2f941efc4111bd50d7638c81df0b8e197496693a3108e0b04697877902da1db43e8884b262a2e3ca9883df0e060304269835d069e0ff49ab460f8b92077c98195d28bdb1c642f643ed87da53cc3078f2d1bd5183e1f694f31bd10fb61f687b5286a1c0c9cd92031bda104430747b5907637a46c48ac907da37ac37c841117ca1ed47508dc68f6b1c645b48ceb13e21ed426987c50e060d3c7ad8d2e87db205c1f6883d08c222b21f6c81707da20f42e692030446086c3818bd3115a102c9b184eb100522b69018dc891571c3437b86f0902f205c1f6883d08c222aa40bc3ed107a086c2058be9107a1734456936309d616141f6840b04461c0c6f18817159922b61f688ab881637b241ec3ed1077102c6f54817833215e42e98451102d1d6e078845109ea079a1f6c3ed04461c0c10d875b240617346f6846126c613ac5f48803959a372c6f1883b0af201bc07886ad08d91d6e1f682230e06086c90195c90c1f2b2c5b5883d17cd0fb66c48de91bd60fb42088be488db13fc22895f11006201c3f6875b08da1b0c09843ed9bd62da40ff82270c1e371c207858907da3582307c1ff044e37ac5b485c90e32077c5648931125e15e44538d610ee64e8c69788470ef205b43e883df06ba0fb42ad88ab1bbe14149aa8ceb0d321a5c4f8877f0c1e134a455c19910ee33aa1f6d3a30ef21db45c780c110961c6432e82c10b924c1436a94830e56134ca34867507d9229e2078dea9127067416348719a6635946e588598af21dca421c2c30cb921063aa8132907f55f49d9483d9b921ed4676483b959a372c6f18fe717d120de0ce88769067358c9668d30905f358c9d18be69043077ca9447ef8822089a3f2d40f0bf11f7607a86f28fb318e438840df89d201f206dc0df2aa1035e06b80da8f9312dc18e47bf8822102c59f8bbd153a1f1468347bb9baa1eec5ec8da1082237623ddc7bb157a375c7968dd88f77375c3df8c471b421eec3818223286e36ec039857926a613ac28486551b9e3764986840b0fd24fd46bf47bf9bae36843dd870304460d4421681992bd22d742d385bd03ba4fa43e287791a4637643b68f6107ee4ecc0fc8c8f0d1646cc85b47bb96ba1eec67047bd88563f723ddc7b51bb236ecaea8dd68f7305c424547b7818e3efa3dac4ff01de55742a8d1eb26c107060e08dd908c237b20e0c1df0e3217246f6935309d6141c28486791b961c0c2bc931500de1dbc3b887750fda4afc3ac885528ba) (q (ReplayFast.packedGroup 6 0x4764898843d2029188631086272265310e60c91d891d323a4815428ba14242bc14590e4986b053c5de4c2b9856207a603cc0723a930c661891311f1e0aac8924c3198620a7c1508fae986347041518fa4985f476c8bc832f207d30ae14a828b224930a613d82790bfe002c1314c27a0323fbc1968ff8984b091424ec4210201126624c91d5093a405a605c82b04f209ec165957b0bfe51820f8cc0b03e10cc68ed8331207d0bae8208fbb05d640b260dc7332af655f241fd56f107d306689882e122f1302e605828b052e3e3a60bd4ff050216d43278732981f3e647d9832f1ef130361968f94981744c47d7828922a509be28f826e82030404857481fa2a643fc1509148893b126c8e7431b8636207a24cd1cb093a12648084245848a455c89d832f206109166058245065a410a605d17d066240ca603d17705c244ba5eccbd9180e466a34bc69710f9133626690ab175530268c683af227d301e35a919894fb29f48014c05a3320a548c64c03a31a44fc1d791869803047c81a4afb944201bc5ad41c9839e07242b840a1802a003405043c38dba4a7205ec0bd07862bea5fdd2230de10a7614e8285052244c214ed0ff053a454a5fac6490e252fa612f826317cf1b8c3864be5882a52825efc2d7059d2f6635e86c323b12f4e45a870c977b551c269493d82ea414a266cae326962eaa192c93d09990c7e1929033063e40c2192c32106492ee67bc83211f312ec6816903706fe409a094c1291f5a04847bc4bab856e1934ac94ae395c60afa5cfc0431c752e5e24f8aa691ef23dc2ad945a9713012402884ca97032c1c6db4b7f8ab615745bec65327f9026e02f809b039210b23d4c2150f512dee0028e2496f33dcc7d8849f1f55047608e8f7302323de239dc3190e75047608e81231f752c1e38693b30df21c6c5834b6d851a3e92152c2a5229108b6106822c86533d3c79d852d1cd50aa61548faf054a4702154c2a9054e3e92191c32906460c848214b6ba3320a848c64b6985ce476214dc29b1f1e0aa4898429b853a0a6c7d74b6388ca159a094c129023a40f25aec15912ea55cc208835896ab25d420b9572969b19b4178c2f128292cee02e8b3a906b20d42dd85f10d392cfe31a83031dbd2cee0a0809e964b056428c4b2393ca0d1c61e4b21807e5362029c05326a12c5e589834312cd20ce2c188328f5306843d44a2f8cde566231bc637145e01c4511463780da18da15ccb17057203bc07a89e0962f25ec5e480f3172d25ae58b896b01ea257a58bc0ef01e22c5a58ccb1f0d2a2d9a586cb6108722d6a57ec667077a2bee94382d493a7259c0788b4a907b363c4e98cf08d571be4ad1883c814f19ec05344bf877a12fa323c67b0cf23242321cda51b36320c6d542d98d56190c16c864695e7161c0d0932285cb0b94850492ba1ce24ac8504ae3807e4e7256ec17320a52b6616b8402959709ac7f64ac98a12407c9e091e093bf031c06689de958744d480c82df22f92af633f93e2956f1a2c33e8a1a942f4a8c9b048c58a3e285a182c5cd060e0c144624ab5ab0e3f62478c1df11e12a760b983a89537269c1fc89da95331c646c94a9786825612546c6791b490406874832d2179035e24285050202035a542c25309a529f67ce8117206929e6066867d05d929c65448439151529be2e185c70f75074e9b4926703a529660b988f094ab0c1426947a98f524b8a526c18f2115208e7578822934b01bc0388a5291c715ec2e5944701c6097447144f189e22692522c2e91f1910f6054843c9487051ca1e4369805e0da2519c397298d14c62e18530945704b45a649a18b0226824bac14725d504164ba81049437124463a40b98172303247cc5d911f1228631895f8863b172445043158b9615ec18e831501664eea50bc0b52775283696a887a93fb55c45cd80f317c104ce03784f5026511160c4844481af035c0af4317a88e513c18b49bb890626ea4f1c34d09a5037e219843501bd274e1618ca484eb47148b8832f207106ae0d58275078926f638c92da937713b49b549a1830a111226ac7ff09a9264628f88ff0b9e11fcae7498f8df62ffc23f9364931b0864911498b8a3e553491f419586be06524c4c4e500f9261e1af81710329261691e868691e3170c478470789f61c1a4bac093275125862e893c2926307740ef8bc0925f18d4ac943a981920ea2495c2eb1fb10ea61d481f2895f12bc073492984d6249678294e92279210600a828083472104410407f834601fc0ec41b78b9a06da237c4fd0aea01c432a843928ba4c3c23748f78a064d523d8d2972b951d5e3d8875691eb173418d84cb0992142c3b0489d82ee2272478d2af0b1523aea8289f68e4f1c9c25048e9a15e0cac85e48df8d06529a46bc55d0ade57620f3c0f508a213cc0f347dd89e61f72469c5cd118b140c9a048ad8b8630049598530911b0b4400682629107414c870852d21d521c681a8bfb22c920eeae684d2905f13c4417475d862a1d7241bc44902f5205e0bb888c90074ac49d9420f8b66083a3fdd1530f6b1ad48aa47a98b52083a26bc1df12510fb6287922e826301bc27a813087bf51743aa9314849b09349c8435d8686135a0f2c12d1b6107069939379112104b609681e516da3cb40e041e596d604b60e0812d07be07941ae883b26a604b4205840907da1eec5f48d6519de) (ReplayFast.packedGroup 6 0x3a401a8ca3000e0d8c820400781d200d465191d906aa0ab426982f70c9a0a0463a8283075a295c7d880e709221a4c02a8c671fae473c00384650fc61f9c3e6874907a20f548258377035e49a417040e9806a0824651864d06620d440a9834f04fa10fc0744331806a10f41568301066110f601a8ca314ae082421e84bb98621eca21fc64d04fa31f463286a0887b134c35a8c18866305bc70c801518a1082601a8ca3066208241b1c13b18cd0cc60a98c66841300d46518a570c9a0d641ab8283055a0b5c63386b51e7e44c47d7903f005e18ac02a878b0e8e0824872432ba69622e414042f78016264a146c8c712ed047608e8a7c849306d4847423381660bdca1140bb8b760fcc05d86a281f70c7c6694035806a2f62068cc01232d00d601a87fa815f4a042b78f1080b71be46db4035806a319c0ad8cb8807b45dca339012806b00d45ae86b50f9500d601e828d18ce328c01a8b55294100d6651835705de0b5c5a68c670506334c06891d9202e410489986410c42016c01a94890f061e2c3c692410e9a1d1c3ed934d04663ec48e183af0cae46dc22f93a1002a0034057809c81a3328c1ab82ef05ae2d3463382830d6a40fc80a9131015225b401a878b0e9a1d1c1198faf049203ec06842498922127c5928471239908ce05481172b12034422f84910a3102be6da8f110df602ba07dc2831e7e3d0481f9015066210f4872811723a608bc1158faf013206840e7851709ba15c432480af8e624a5201ec03d18ce328c4ba84e10a2e1a84aea84111b6900f6146803d06360acc057834b09a6189c64d86b5202e41047d88117136902be146803d06360acc64d80fb202e41040578fb081f70c6c15986b5106a40fc80a80af822e26ba01ec28d007a02bc1a5836318ce138465140af807a02bc0b7828d050603ec8998c67194624d42708a4306ae473c28b849105ae12ea07dc28d007a1ad405780fb02df0c04a1140fb8506310c8988c67194624d452184e109b6473201ec28d05061d148ec917b2082190491287910fc203ec1a580e7092200f415982491f6100f607384910d26134c8bd91d90c82410491287910fc21e14195805b015a08cc8998c671fae473c2178075007a10fc7d895bb0e6e149c01f837702de064c17040fb850645ec8ec8641244a1e443f080fb05660c047d880e70922092600391cf1fae319a07dc28322f6476432092250f321f6c3cb87510f221e14195805b226618846338fdb22f602b428b8519099e12dc07d91cf03fe330c12447458d6a1d145aec42921c920d635a8fae8e8b1ad4aaf8cd28057045c054822f045606bc0ff874500551f2e21490e68f3f053c873474581f21d3c3a240778c561e2c3a3874d005e01dc815845f0a321244ac08fd88acf16346da44db8922145c25dc45f0acd12661228cd2824b3f6408b902a823f047c80981172079047e092811f1f750826a55822f045606bc104807908be145c28c84db09ba12ec41a43d385ae0d5a18fc31f244d0e3602194c0850f3c347858286851b0a3461e8c5508160a96207829188221482146c38d051a44fc35e9154851b0e346028291051a4702142c28522250a3e89f82a51f290a1e0e490ca8407080c1478b6c850b0a1c142918c871b0e3424c8c350f3e2d7462383d306361ecc67643d387a61f2a623cc5316bb1e7c5ae815918cd2d763cf838d16ba1be47968cac96bb1e7c40f835505de33c46338ca316ba326a3cfc38d093230d43cf8c77069e134c62983d3188d31de3cf84990f970d543d9c42904c91e7e66d849887a71be4205834f26790e366f78c5518ee12646488ce1008633b416b82ef0e1a328c64787fb281e53041c686e516ba0a548468377236a04b4aaf903f23b245e41d78b1b015a1ecc0b9879f0f960f4a676cedf19d718e43864ce1903e3152441c8830259336e21490af23e64362664c4e90a2d31de24c842918ed31ae7c48fd9024a438a325c6710d424a54728864a84bf098412f8601241512666358db71b6a1be424c871316f315fc2c4876089330d6424c8c6b186a131c0a3835305de326c669457d8b4e4e3224ccdb71b6a1be461e8c6b186a12641ac81590afa368c5bc915d052619e48aa457da75e48d42be8712893336d461e8c6b186a368c24c8793275e2c046698d4b04d64be48a84cb9a1ca1ad48734a7b859229ea63bd0e30d76439a635c359187a32e463b428b83e205541454c359992053c61a834f177930d6664814b029e30d41808c6b187930d661a8cc986aa0d641808c68998708acaa34cb982b6056463548418c9e21041664ca58c9a1c84652827c995b1c4c2c480a29957103c3524ca5802a10543514c9b99361fea414c40b1051328e6448c9e99433e9c7954c9fa3b21aa48ed4c9baabe1ad48bd832b208132463fd8c8f052a0a4c7d74c8fa3861ad48e04c898d5a1ad48ee4535881e14d263ec40f0e4131ee0a5803f297131de63b86bb2266455414391c298ef471c8df42e1a0e2418c170908e98eb45c48e182e1224931ae8578f8905124282325c64b09c931a6214881f04c90dbea36836e98cf319c8ea86b523a5319e35d86c123b13196242948c985710a430f4c0d9f3230347d9481f903e30ac8e082872261316e89a82e122f931462ff827c989f3eb47b9811b1ef10bd603282f4988f10a43144627a3b245e41719014887b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10447968226853b506c096428d8d2607ba089c11305f9049e4d689ab051a4b344d441138232001c0808127053a0fbc08984ad097212f420892eb05520a1417d8c13017628041a18f0a8227040414e8119287a0fbc00381270816103c24c828518260c7c63986a3003a53145008375022630b224cc101000e116633086350d0902ee2ec872f01750fbe14e80070202046409382b708224bac154c93705510a7614e8119081610b4208840f02ae0fba14ec74b0859049e08c800702023cb4093829d08b2126424ed5d50a2d126625e84e10a02028c101811d132911663558006853b049c08c800702020a7425c840b0df21764003842d0e261cbc0a281570aae080c57e831f18210a7600381010273198422c412782323cb421682bd0822055c11341199b6e046414e8127085a0af40ab82fc82330a746f78127000e0404330869d0c92046415e82b70e263c44021858927050466003829d024e04e415b41138226300c08c86c3207d11661b48684887b1084635429d824e001c08086611e0e36dc1a58686824f001c08086611bde0a74670812700ba00bc37d869c824f049c1018c54864f439436190ca85fb0bf436386c123310bf68cb86c323a50a760038ce1024e04e649b829c824f001c080866105fa49cc093813f028604e41938121069e0cb4269432798820d4c18181f085fb001c08086611b6e049c1a786a10d3a1164aa282fc824f001c08086611b6e04846348354824318d4181868682370484093811a859f10cc21a8988824304847dd41018202048a104c667047a4b84abd9220823740d408d919682030c9c00381010cce0bcc104840b059d08260038101064e0bcc1044327800e040449b8327056e0c9c1428c548243400c0909012864f040400382f30cce37bc170c3690d0d0aee00a8b8a824f049c08c903c82273fbc80683af20110406080800702262cfc091429b9d420272091c2bb064d044e08982e1000e040431a81e30bb24ecc2d385b9130a0a6c208840f0816048c12283ef84061482170c3ef04060af462a429d863e33ca14dc113000e040431a82e1053a36dc07d85d903c64ecc2d385b9130a1be414d802f808600ba14ec007020218d40898db72766169c0f185d90b7226141708203187a0916127804e82c318b40b04123860618d42ec81e32766169c2dc89848227044c091843d19e20c7c122829c887b044c6788a0106860a721e8cb7b1e150c9e8ce86ad23310aee35986c323b5048e0898123064e36d42168cf1063e051415d42a9863e33c2091c2a9064e33c46138c0d02462802193c113053a33c2154c1010226001c18782a919e20d0c50042a98932039c25e9196851f3f1c808852d2035080e101828e848b04f41934113800e040431a82390606127412281470ebe0aa41a88263001600341e88411022610f433284850d110aa61548244893b04046da8007048a0f4420581e30bb218d411c8411021e3b6478094cd090a10f426f84b9093a4c9491e443d89c6384422c93fc848b091467842bb893210f2080c2bb056e040224ed2e116f9126635886c7233910f635991d68577040415d835105c10aee080800707de0b841a582bb087a127467842bb82020fbc00380df048a0aec678443f88520cb221ed3b306d2198c34343ef87de127467943ef848a33ca1e8c49d19e90d8e36086b123b50aee37c82bb06d21c4c3d08b7e82030f4440f83630482040460843d186c6207c60883d105390f5625e86aa87a330441a1899486d318c43864363903e30946084331a262405416f9178865b20c47ec4323831e220a07dc05d01f5040618f813702010a7689f9165065a4672142c29d050a44fa170c4990553127466942a3895a3322074c13701d10a6e1278b0684df210460d413b8ab21c8407c41298816103c4154117956a432a07cc32310e1001e0038bd881d3019410694ee81a30aa48cc918d05563e72054c6a500a901de5b5911280ab0a6c8898f9d0546466201acbb91f3900ae09480d11f39001e01a8007245a03a41588ca3169a0fbc32684cf252a0c9416b834d069601dc015913323b23ec409d901720820da402a81ff0152045c3c1874f01f101de5f281fc805703a401a80071946193494a832506960d3416b83ef099e2d341588283245a1ad463390151f5e40fc8988055022e00ac03b4249845e04960928f88841320fc6da411f823e313a09dc22b21cd03a601a8007194601e63268ca5252901a69a58cac800f00d4003831b055a03a403c8ca30e4201a41a78db51b6e4d2c20c822921cd01a607480351946295c7d88007202e0c6c15694952082045c326827d00ce01a400b800b0e423d1c500934b0dfa09bc0c689570492470a074c035000e0c6c1568ca30e4201e4074834f1b6a36dc9a5841904523e0a074c007063600d41568ca30c9a5254390827d00d2019c07494ab002e002c35a9015207e045c50086fd269609bc0c68957238206d484640e9806a328c52b883480f300d4003831b055a328c326827d0016098c1a98c7d1e0d00bea488712800f03a43cf80e9006a001c16b83012266082414182b1069647647d88369005e1e2c3a38ca318ce04ec820807908be119428c84b7239d01e602a8079035e08bc873420981d2001c180913305ae00d4651864d14ae09f47d883590cba124421f91d9096e0a8c5b191ce800f) (ReplayFast.packedGroup 6 0x1e3c32786a500f201a202ac0bb006a00743c7864d0d4a01e4003840f00a633d46298a0501f20cfc094807680a71e3c3278061065632b200ec0350176018403c80070072014c6788def140236d407c85d903c6051c207840b085a199c63982d50ca2193c60b84110236007439981c90a2e06b423985aa80a7001c05d8079006a00e4030832b00a636dc66986f92766575407c957b0cc60aec16a4053817600d4030832b00f210b43f780bb006a49f4003836900f200e406f823b19e6280c07c866718e62ffc342811b1d420a8a01cc2af0cc219345d5869d082a00e42078db480732eac9a590ab099a0aec16a8240806b00e401a8079000e0d641aa8303097500e6091803500f2001c01c805314020d54184820280a7280402a8c52807300d405d864d0e42001c330807900a649741ac4035814200e405d8035055a001c6788def1b6a0d2c207840b09a61a2c137808c814302ec01a927d000e0da401c80df00f208ec05081192baa4ecc30485f10d0e145c1a58309023e2792050c039017600d4156800719e636dc1a584d30d1603ac046cc2f027212f40a74039817600d403c80070cc2193401c869d014236d41a5868b090a140407d808d291a103ca7f40fb806a02846da8079140210a409240a1800e198405d864d006a1a7403c83690df21a1c788834b061209244f240358246001c01a80790cc2014c500802b097a03ec15f40538176001c03c805301421be432686610476102c1b4842d0822103c9a8801b0c3a148c467858d044d014e05d864d000e198434e403580f202ec003811d006a014c4f38a05136e103c20580f9020209ba029c035023a01e40038053055226bc07c883f02030be415f4053823a01e45014035823a01e44f2811d00f22804003836901761934330811d00f2280c343869f2902102c37c840f0a02014c3898bab1d522de40938eb5020200d423289ea840704741aa820318a50406080919884070c0c61841398d5a2b0a07dc635061e1a3206bc1df1115015608e848f00a9028603c80071b6e279401583d50239023625e851880f3001c05d808d00f202840a58309091e0d4c10182e1015330c462a40a1800e023403c848f017631cc07d80a101f2334c608840f01510286003808d00f2123c05d823b0cc2193434f878f04fa005c00d80d700aa04e4629407980f2023405d8007014209dc170835319a60bcc18182df187a09d41508c2e85c3078c2ec834f081e14d413d85a70b7217fc4c2427784ee36da16fc2df226909de13b8dee85bf40b4197910a84ef02841a78079011a02ec003836901d633cc62a868704ea1824949827d181e002c14f82ab04c644c2075c66705c1028603c808d0142334c07c82df1b6a02ec07580070252037c11d883f06d20464aea8c0b187a2e049a58277186251c41d142df814236da094c66705f218d444640a180f2023405d80a1081e04a435280f901a23042050c42d043a01e406f808d017608ec0038def19e631541b480f901a2199c3528bff0e26101c2c480a105a901e605d8007011a01e4101800701760d4c1818a57040f30c461e42038c9a198463e869c80f302ec04680070cc201e4326869f0f1e081a03cc07908b209020a7c3630d5a475a046c08d0406054c0a783b4840702341a684d306a202ec156800704060a2c33382e11b690a2e56186ad06610a1681982df2059080e046834d09a602ec15680070cc2193434f869d064a0cc410185050d823b4a101c08d069a1a2c00341579f1e3dec1bf8fa2820340fc1909178811b040406f80fb017608ec003808d1b6a334c37c93b306d2046407c957b0cc622e449b80eb05aa1c3458383a3001a0074372818c811b001c05d80fb020210b40a385ff0c12193ca6e87330b4e16d4027868701ba093c7548241012e02340ab947701d614ec9dc4147881e102c06f80bb0476001c08c828119e20054a7b80f882330da4401410181f602ec003864d0cc204046da836929021a7c2828485022749f427241018c9a198411d840f0d3e4d4400b801b00c2035c497868481f702ec003891d024608ec330864d1e0e18bc30e40bb822602ec080835901f5040607d80bb022630f4003835306060a2a07dc119022636d437c80bb187a001c1428203126e03ec01740bb8226001c08086611b6a051c05d830905c1051e08c81131b6a1be408080bb063e051c1938f11045e0ed2193c00724e619841a6814309a61a1c31a832c828f051c270849c863f02ec08c81131b6a1be40038101063e0c9c3868f1121320bcc1b78cd2864f19841a6868b0d0e17fc9b380390ab649c218fc1010232044c6da80bb000e0c7c669835705e61be4788836e863f19841a683ee81770bf405d81131b6a001c080866109c21a7c2ff86872ba22f4a05dc2fd022636d400381010cc20b8419380070232044c6da86ab095a12e408086610d06334c18f80bb087e145c34f858917e910fe48786990d2d02ee29180ba864f0af40ab8326876b438c36090e486df08bc47442fb826a56b2089c00702260bec18481010cc2426438681190d0e18d4919840b081e0dbca3683b51a690bee08982fb087e0d54003830318d110fe00381130696040433086870232134c31a840b28ca10fa17dc0070202044c1a786610d0e0bec1a8881f06d2314a1f7c68b0d0e1414a9142fb869e198492842a9885a)) (q (ReplayFast.packedGroup 6 0x2d444b38b471696274c37c8145167204645894145882a1c7c597819d0eb616749bd413f801253cc5a9412b8b9a002497194f315bd047e0f389ae80130024a1a83ed04461614557800907da1614287933903ca0fb42c294350432088c09e8b5082331f749bc93f880d3167c39540098b9a01a42c285e7084e002208bc31d0eaa07a206fc1dd01e24fc48f581e88013173403485850bce089400480df129a480c552858528b62aa422885d1082e2a545098419150e0ffc9508aab0a3a15d45368343022d037e20b83ff2542037c381896709ae273a06fc41707fe4a842c2841928b6480c06f806f0232047c6a38d711b52066c05d411f80de041c09581df027e066c08f8cd0827f106465b412b882e3302083c343020d04665a58b171626041e34a8c6c81bf0ffc2c28b471ada077c98292a10daa21146cc4009956200241ff85cd00d216142f382250bc613aca2d920316a6104c6d689e91b3a353c68d80df08a215e4037819b037a1dcc0b887690ec61674356928480132ac42e680690b0a179c1128b5313d217242c2945b240600240838dad1b3a353c0938db30ba211442bc806f033606ec5ba929f0ec616647c54107960236ca004c1011b3a353c037819b017604a46bc80c70011040637e84130e1e1b5442281df1af101a62e6810100d2140c21385e880d304042e69203023201a45628ab912b22b4c2088a3703ba13d42e48107009e2a04207875b20da2a4437f812d033a09a49f8816d2545041e1fe8a6501430c740d3876a80d30464080812b082201a44bf8139053901a60808139020204ac2088119240604b4034817324060fdc49892f50ede4afc0508dc317c206643d540a187ee24c497a876b02220ff42e1920329962f540508bc1172613d40834139884e488a095c12b1bcd04ce0ee8199023d04ae08c8101240604ac5029223043604cc1fb83fd12622fbc654831d0eee532a099cbef1a721ee46e6412b940a0464080812d02e6480c09586ed031e01a410d905902631b6469c406982e601a2095c12d02e60ff426980c703e61dc43ac8dcd068a04ca034c069271e204c3ba92f503e6077449880c707f22e4a08cca1f0202480c5ac897116ca15e403784f508a22dcc2088ae7033203c4245885702da1fb423584371caa04b40ba85290a5a2ca41fb83fd034e2d0c584875310921c64098812b05d21caa083c345023104062e692031b7204e4281848528b617a42ad82252432105c0838401060a04049c589e7155e366c9a284ff00de3e7a09cd2030272089491181e5155e2d440b989e71b3636ac2458bce82732abc6dc813908322d4490189e71aee366c6d58d4d0b9213fc0ef857900de11440cd8b75017605b40f28e55086e11ac66a87e901e61a5443241398272089491181e516a22abc09ed41b179d04e620b8db88073170401c406390ba47ac08d406195821714a6b8acd09423214030405f80be018c90e4135819235ba094c57702e61d940f9412782da05cc6458db2824715dc0b981ba824311c4a8d411f8aee4bd40b98764823713dc9544119818e068a08bc0f30d2a57c44008807100a1f443d681db066a0ec41d985548203130c18884c481a305cc068905681f733a47ee40eb9a220f246a240e9806e3f7206fcd1b0792353a06ac587279503465fe8fdc817715dc0b98765266102e66d88d9b19aa36ac03b8da48153316452640a197aa01bc4bf409b979e00d4557408d96161a2c07395ae80f335ec6c58d85198e01de34a8bf280d3270c5d38d1f091634aa032cd551aca18fc6af40618db24e3c2df8aba80a70d5c8674035842a00d201cc5c50f7500d62c393a8805f2694622401d8ada1ec2003c0bb003a00bc003813f05620d6405d801d005e001c09f82b100a5001e01c8035040e00e46da8db70df2176401a801d005e001c141871306d2155c72c849100c24ecc21085a70b72261416b834d0612279463584b5214243947c48b6321c1018600380391b6a02ec017801d0e1a522c84c834d061210f44f24039806a02ec00e80390ab2103c0544039806a02ec00e802f00ca001c1a580391bde318c207828080731a2c26992730e1a49f484c828b2ac20bd201ac0bb003a00bc00382ad248a1824090402f8176007400380350072491494985ff0c1a018401794951b6a36dc343806904120c4a017d2450c9e01940178db480c349142ac8065085a04f4a3180610c9e19442ff848f008638145cf94e12972026c0e7828701aa2dec22a4069826a2c849a58135164222e413f4039806a00e40688c3c807302ec00e80350ab2103c0688c54806b02ec00e803500720abc0308db4807300e415f4055881637ba01cc0bb000e18d401a801d00ca36d46f7840f00720a04304864f0d0e091439940398cc2193434e840f03f900d605d801d00ca001c01a82af065601540308db700721be4aea93b32af62b8c517824080c302e421680e90481015601a801d02820bf201ac2bf000e02ec00e805500c201941958db713ca00d4140822d083253bc08b406180ca10b4106832b044d015602a806900c100d61b48609006a2f4a034c6f9000e0da472c80bb003a019419581230cc2522c34380dd02c101866db8055885a00740a282fc806b093c343401d817601e401a801d05620d6401a80bb003a0ac403c80539956014c6f7401d80aa36d405d8035003a) (ReplayFast.packedGroup 6 0x488c0968b3712e6066c33c808d10662d6c57d824d1656553c1e481be849b00e4080821b244604b40048b0d12e60ff40d680e71616092634580cb2039023601c810103ce25cc33c821b081a2cdc911812d0aee578c2758b6709060234595954f0db21f0c9f78b4501960fe4585408d8202079c4b98679043600241fe808c83cf040410d9223025a06bc206800916c235640b981e70206374c67286a10d2a09240c78d2907924222124c3fd192a1a2c33d833d084a46a20f3c0090202086c2068d5916c2488c09689831a520ff40738c9519d21a2c0f34245abc614fc0a087a8845b286450a836117e5080e4cf89d106ce26c20ddc0c902e608b40f98203037508b607387b709a5081e073868b09a619ec7e741fd83be206a0f3c17303e63f743b7872903f906f638683650de1053e33e938482530d0c66841278906035a080cb53001217246d3810107fe346c0938bd1025236740de814f13d2509cad995df1b5a172c2758679090636cc0bb88e6829f077406484fb03f241b43b887751b661fe442a8679029e128a0dec12717a2346c97f8ab082532f446d3820717a22ac412685cb069236ca093cd1b024e1ea497180ed0b9636cc0bb81291b3a162c404880f0ffe1fe44dd8dad284e27a406486790ddd04a668d92e30b9636cc0bb82150f5226fcada8507095227a4ab9839b08b603248078fd0824f2ac40b881271b664ce4911821913d204a4064876f0ee24afc3fc81e71b3a15e40de84131a9d079e2758507262636b2093cab102e24e3c4098775024e04a692c89e882032d4c0048da70b9200e42c2927b1b6614740808bd10ba604a41038d9d0aea10e411689e92696509c6a78dad0cf2067451d81e6845b2f440ee931b262a353c3b5819d2bc1081e33c820713d2082628895de840f077406484fd105e4c546d687710abe481c3ac8c4101da0d1c097412997a22ac4996880a820300e493d8db303c62d4c55880091b4e0404093c1032b6a36b46418d9c82032d4c01c8ab1024e00246d3858513d2032408083a903e604d46a78d9d0ede1b540cd92b7025214c403593a484071b543b781fda56e24ca09ac93310261dd40b9884503e6077c4ef8c8107f604d44e741e78906114427688150fe612820f1c1a3079d06b69e8870c83470e7c3864039834636e45b9803910de04b40048a6f101a06b40f38ad32bbe13ac0988dcd0b7e4adc42781e909a60fe40f141e9819a2af20f3c1ad034600245b98db9007221bc0968223101a0ff434581e70872134c066867f15a6577c2758c99094640743fb814d256e26cc0e841e7901a37320d6c1a31b722dcc01c886f025a002453781ad026224cc40592b717de213c20481e395324b3a0d6c1a300122dcc6dc803910de29bc096880d07fa06b426941cf819a19fc9b98592835b03340b98dcd087206b42c5859d101e1fe433f84a6807300e450241c98a4e05cc53d41ad8872069e0b98531241a164a0b0c483125900e66dc81390071053e9e3950d0e55051e48f8b66807336e4004803916e604b428e814f0442068c0d386ed02c20fe454c81ad028e0c449e081c9126204c487c90ef262a3a9424a8a5a839308842c380090f52068488781d8828f06b46dc8b73034e068c064814f044204b400486ed028e1ca47f041ad96e6069c0d18db9029e088408a8833027e2fbc4cd8de682c32dcc0d18db9029e08840048160834f00245b98db907fa068c0a7822102c1068e0048ddc829f36e45b9812d0012053c0c786ed0346069c0d68ad3037705cc82c943b0e520c4482b41ad82c2068a0d3c4271b71068e376818f025a2afc693928302e615dc863905904362f6a0a7cdb916e600241fe8ddd029e058608a92c2829f00246dc8b7307ee3774096814f15a6364c3848dcc829f36e45b9812d00120fdc6ee8a990072086c49893150a3a1dac4b0811115a62fbc6f3936101da481a0a3c6ed1fc23f7436c844727c2347a09fc7a903420e6c88f412b8192171c28e85310b42258421b84931b56481c9bb9520823f01bca8f40098b9a0024ad9811f29e604ac4e792e30b0e516c90189dd13c225ec4d782b9023104ae2e68009025653cc2c3945b023e051c6b892e31792053c6a393a30ef2212c908876d0ba6077c9018d971b5604fc1ff85410b921c645c78da928de030428e85750daa206429784810e55053e00494f30b0e516c0a3934b1b55051e09f95c9023e173400492e329e6480c6bb8d9b179e03c408c8cd4823f04fc09580090b0e516c2e692e329e656cc901871f028e27744bd89e113ce077437c811e828f04fc38f812b0012161ca2d807d0b9a178c27592e329e656cc90185d5028e36ac5e48d9712124ecc0ee82b9199e0f9c1a19515018e32041fd8d1328de41b445a8aeb1b51051e09f95c924060024a7985cd25c6161c095813f0e3e10542f184eb1b362f3c6a681dd0142069c0ce875b19021dac37a86ff07f60b1c2ba85c903ca07dc0b68bf6827f0024a7985cd25c6107c2e6800929e656cc4f480090b0e516ca798dad025604fc0ee85cd0012161c2f184eb29e6480c07880a119020fec6dc81471b3a172468d8d4f20da06746d982010ef21df43b6884b100a07dcaf8936b02da1aa42cd95d724ed051e9a58008828b4de4723413f8b9a002497194f317a104ae004858728b617342f184eb29e656cc901812b027e))) (q (q (ReplayFast.packedGroup 6 0x1b5c4ce82c3104903ee01c95c916a101a65ac816116c901860308065ab9200e2030cae7007210445a8405d80122d24004803900ba01842c2806515c2486c2de83f707fa4c1459e8b050daa2c540f085ec80cb10445a4406180122d7a02ec42700122d2201cc0090072040402e814701f64d4c91184eb025a29bc030806500d2053c0ee81a30a12069c69681770db219e40ddc58b11ce4adc2cd8c96834f10e428e84830e1a1b542df8809101e25843fc87268347051c00480390202017407d806100ca01a4911812d029e06fc9a984eb034627144ad81770db24d2c2c581e9139a202426987cf07f226f44ed41a383ba032498a87710cf21fe4377414f801200e4080805d028e03ec030806500d2488c0968a6f26a613ac5d481770db2162c0f492b7172a213c1fc8a67178501a6911812d0aea2f748638d2880cb0184080803901f6488c096814726a613ac1fe8065037a134a032c03901f64d4c032850902020ff41fb9223025a01842ba8009028e29bc275805d17ba360c64a8dd30e3219eca0d8ac10e1a1b541cf872b276a07444298c4b00d61fc4459406582020ff401c806101f6488c096935309d6051c0328069037a269a034c14701f60404911812d00c2019421c845f019206ea032c10107fa0fdc0308009028e03ec9118a6f007204b402e8bdd13ea069c6c18c95158220849a5876b28023562030c101007203ec911812d26a613ac0a3805d0012068c034880d0a122f5c6e08d211b8a077433c81770db2120c4058061029e4d2c646806507f24b346be4069834600240a380fb244629bc0808039025a4d4c275805d038e01a40ee81cf13de271441981770db227e4405848312b6053c9a589a7139a0fe496689da839f077427580c9133607e43b887750ff221540f18833039e34820f1cd2d039f19e436c937e80d313ac4c08bd71752032441981770db22f8c33c8483094a1ff43fc877510a201a40fd41c797ba27d46e08d2903ba20cc86389d51ba6152c51241a3820200e407d9223025a1474004814714de4d4c275805d07ee0ff426981a3101a14246e08bd71afa3714066867f03ba06b638c88cc834703ec08083fd09a60fdc01c9223025a1474004814714de4d4c275805d19d2068c0d6898113de276c0ee867f10661c6446689f8835b03ec08083fd09a6068c0a38009156d068e01c80fb26a613ac0a3805d00122f744fa8dc1106602846e94147807204040048b610b8a03ec9a9922309d604b40a38b2b0db2068c5ad8b0d0b7e203c3fc81ad12e614249a18b66835b040401c80fb244604b40a38b2b0db200245b081a316b616fc95b884f101e1fe4586935309d61714af98b0b07f2299c5a241a3820203ec911812d028e2cac36c851d00122d842e2805d15d220cc5b386790906068c1fc8b450e32525c2cb41a382020174574880d12e603ec4198b6701e200245b084830b8a23cc5854147820200e407d9223025a4d4c02e8ae900122d841fb83fd168a051c5ad81ad161a068c284816116cd068e5b08b0b0cfe25cc0738248828f00e4080805d15d20fdc5a281e10e3203ec0048b610b8a20340d1883312e6051c510414f8b8e03340a741bf83ba29620ded32d03d106ee9118039020200241fe81ad0ecd069e02e810100721614004806f02e604cc0d38bbb07f20fdc5c68ba303e648349c741a78266077c05d884503361b5496b8bae8347068c973413f89d64ce409640fb884e0402046c1dd142d017601c81010436488c096808d01f601744068103048a2aec563807714ed01760d380fb011a040410d8039081a488c09695e309d6175409f81bb037e073c29f87a9255a010402e8515084a137c0e386fb0dee06f20e7c95b15762a0c06486d90cf24f8a0dfc101043600e409f81a701f60234911800907fa06b4073868b0cf206fc0d192ac837f256ca6b80c9203906ee09f81010072086caf1858510d504fe0d380fb011a040401c821b244604b428e921b0b7a578c27580090a0e04fc563895b0cf2174424180c9094a1fcc0dd8aa307f20fdc44e818f040d06ee38c81fc834f03ec04680390202086c911812d2bc613ac0048a210a7e1ea495688c7048a01ac0d9842502da25ccab98343027e2d6c58692bb0d5a468209fc1010072091495687a90436488caf1850703c60e6a07dc08d0202086c01c840d244604b40048b611582356420492ad118e09146c1816d13ea1c643078c9507fa04fc69488330db24b6c6e0853d22290236080821b0072486c20685bd244604b4af184eb001206bc0f3808d101a040c07d8173034e063c0dd84390b16203c40987f90eea073c26983f9037e320c6c387c31a5906fe33c806483771a846aa8dc519be348433c86950f86425478a8d7c834f040401c821b244604b40f3808d101a040c07d81732bc613ac1fb83fd0cf206ec21c88e70b3a069c26941bb9afa337c1b384d281f72d6c5b38b1917e5023601c810103ce06bc10d840d244604b4af184eb0012023407d81bf031e06ec4e689ef138a1b643e181e9153506fe1fb83fd01ce1a2c33c92dd1372276c1b389a681f7040401c821b244604b4046817303ce15dc0d7840d2bc613ac004850701f6063c0dd89cd13f2271424186d90f8619e49f789db019a0fe44d340fb811a04040f3821b00120ff4073868b0cf203ec269408d8202079c0d7821b081a) (ReplayFast.packedGroup 6 0x13ac01c805d01ee509c004805300f2026c207886f025a29bc406841101420fe40348ba717aa205c5f040698cf201a403d8177037635ec9668d5280f7347c6108d2b0caa01ea034c0692831029e01c805d00c201e44378053081e04b420880a107f2029c5d38bb5146e1f0c5e040a7a8362a0454892cd1541028603c80b8813721bc0968a6f101a10446938bdb1b7e4a0c0bb8575101614cc55f8809284e1ffc6e887dd19c501e602e805300c221bc096880d044600e4208800907ee0ff404d80a1284e577c27584d3126204b428e8a6f0cfe033403c8719119a0d9c67340a189a619f4269868b126229bc06680d10a3a2ae407d843909f22b2204dc05d07ee014c030886f025a203401c841100122f6c6c08dbf28362afc0539427033a374443b8ce280c300e402e841100a60024030931f0b0e088453785eb081e02a404d80ff07f202844bf89c313b24b344e540a18cf20324208893109d604b428e8101220a02849f1850717a904060648411126213ac4cd81f91aba1dc428387590ff253943778cdc81ff02a405cc0b90805026e054805d00c208842c385eb09d600e42078053263e04b420880091a4e2f6c6ab8147259a141c6c083f9013502e601c840b00b902a602e80610442161c2f584eb00a64c7c096800907ee0ff40548507193202e4269868b019a19f4073901d0872286c10140b9807201741fe83f70822014c0048c931faa338c4f98bdb2bb63602054c00900a601741fe80e70d16018411085870bd613ac01c841109a63f54a93809a81432f840d68bc08137026c5ed406180ba04e4030409b93e637440508c9280c300e402e841100a60024096809b081e0184054941b07b502a651b8ba713062ed2030c0611a4e0d2455f409b80ba014c09683fd013602e4a0d80a881730024073868b09a6256402980c900ba19ec3de858e8153026c004805300ba0ff4073868b01521efc26940a980720174208809b00120ff4073868b085625142c7897e81370174029812d001200e42088bdb28362afa02ec0530072026c02780090b9210141ff84150172105c05493b307ce0f94348805d2b66509c10495df0b9613ac08081dd023e03fc6a48cd106da36a207fc1dd0cf2049c36c817701fe06740dd8ccb2a0a365a093cd1317e6343a08fcd451b3e3654a188ccc82032f1c5e58bc917e62f1202ec04f2766161445385c900ba040409381dd039204a40fb8a8727f61daa054c0a92b66509c10485cb03ca34646d28d9b102e36aa054c417082a47dc05481e5267214445e781dd1a32353455788591b3502e601c805301360ffc20a80090172105c79682252446040408f812795561f1468a4101945a2eb45d08983179502e6029809b0012040477640a98a4e0724054409b80a600e400480b90136087cad994270412577c91185a709d657242e48da5151a36ac6cd81e50906114421c857517e6239c3f5869102da195439988d7187d026e02980390012026cae48ee281af4ec498a409b817200e4ae48587035e014c01c80091b4a244c4f38bcf122a026c0648215083226fc3d481050d4a4d1466a83591a9a443c5658c3e8173014c2e4803901ae02e4093812b25422aac029800900724a843dd867903ba490c3bc876d109654c464083fb1ae61c6445e412b80a600246d28aaf03ca4ce42848dab03823352093c053017200e4ae481268253249c4054127a8362aba05cc0d7017201945e7898d03c902e601c800901ae149cae48bcf2b6a040c05c40d780a6002406b81ff03ba0894911811f0f762aac3818199224e4c5208fc11f283625346378a6c823f506c55340d782c2035c0938053007204ac9508aab17961c0c6cc8417019235cc5c787710eb204a408f412b93ce2f3c5578d9b0192105c6bb9345171e1d5408f412782c2035c33c8053007257244f38bcf03ca13f499c8507082e36ac0938d7681af0584029803901ae04ac4bd894d13ba105c0b988f1139d04ae06b81610cf2014c01c80c9029e04ac5168aa5082e1bbc54a87fd0eea2e3a0a7caaf153a366a06bc03901ae04d6ae489e681af035c5e7812b1459035e029816109fa19e401c814f19020fecae480d6825700e402980090269035e0648aaf1aee035c0ef8719171e16543b5876f0ee21dd495b875902550586029803900122a9c6d292a10f7604d64938134829f00e416b8c9c828f0774693906d1b7d01865d180611461040601c841707fd03fe6a395eb1a8503ee5508ac515721c6433f84ed1199029e2078d5680d31b6469581611a3d01864c18bae80bb175428f93392446172c288850902b619a418b85fb26b1014e01c80fb0816014c20784112b922ca45738b43259a2cd2029c1472446017401c800900a650dc030858524364d4c45385a7276603fc1fb83fd1e5a04b498291b3014e0e741cf806881ff01740a3922300a650dc01c806126a6142490d85a727661a445a38a2b17e62d2a034c509045a53440a681590d5d01860a38053286e488c030805d00122d441fb83fd025a1a2c03485090bd6156c07f82cd084a2d0c5848e811639014e0a3805d0072002402980fb07fa039c34580a7029e161490d93050b4e109436a93b323660404269414f801203ec1fe8147014e1a2c07384d31faa3f72029c00907f6029c34583f7028e2c5c029406980d22d0a0a3c42701f50406224839d2046)) (q (ReplayFast.packedGroup 6 0x2c3c0f08c7f166a5754598429188160804911812d08220f2c148826b02523e1c03989712baa25a2148c95f15ae228c5884201882224fc5088a0f140e282c0ce81e101de287c100921b0efa169c97b93b30d222a5a146c28d18aa0a34132959505210a36150828d1ad1081e103888085430a340628ad105760f2c86489fb04d604a4501428d818a10441638a8f13922ecc65d806d05420a32163c0c505761044205824907964324150c425000d092654f826f058d081e135812883ff363c5f592cd1a6903160628265062e07fc2078c5483ff03140ff83f90a42104462a41ff862203160ff934b018a07fc90d85a30baa1634a748f2d040e108c57987e50e19081e0ff80c52436168c2ea80390b1a53a42d485a7085a4b9c2fc82ef16ee0a82062c1ff269603146b481ff000e03142c683f900a60aec679826b084a4d7c49283c71a6d0316103800707f2014c0ff858d260a10448ac82492b1a109417980c505fa2eca062c2bb0b920b8465d8cf9139203140b686a685c30b849669319195d0b864da914513810a86124870c840f2dc40ff82070b1a45640038053084a13641708b1b16664514593420788162dc20ffc1ff060a081ca0e816d081a103c5b98d930b922fbc67a80c51409081e6f7840f03ff0c4c01c8311062607fc18e831f082235ac0ff8313063a0c7c0d08587040e231c01c826b2292454c15382a1227e43fc18187b4863f25fc5da85870072175418b8b9b2b4e09aca7985a317b653a4184c0c90cf23fbc1849154863b07fc573841116e50c4e0ff8beb082237ba17ec1df17321c6400381c500a62e920ffc30503fe0bf413283170a410bf618283130baa161c18e94f32b4e168ca7482fd1396355c6378cbc85fb077401c82fd23ea1de43e8831f064314ac0ed431f998e31bc6c042fd833a077401c89b705fa09ac41989ed22a50c76189830512e22cd45a1819d03c253ccae2922316be13ac0968b1d2a0a03bc5b2954310661dec5ac87ed07c10c5e01c842c86270c145b78d8f1ace2804678826b0b924b340628d3502da014c0e886a5215d0c46132842c860b0c142048312860b0c14205831116e50a764cc829d18290c4e2058bee862337745028c6f19e90c16a79805485fb27cc47589b685f3359c1dc8bea85eb2e9c67d8d271a560db465842f393ae34f498c8cc485db07741058d0c84b7096c00680390af6172c222827e85c32594588931916590b7e58f826b166d0b1e53f92cd14690aee1a0834713690ae61a0834712bd05a60b485f684171724105428d867e03bc7c2828d20510ac6096818f27b5085e0388ab30c6e31bc10b42a9896a1f22151ca23147a31bc524429d98de312a146d5c129f50a1e1a08347135509fe9dd87a284fb3c0448e4277a85a262a13acc210caa347a137c053000d09b684e837b213d09a62078dee849b0cfc4944249a81e0e340e84245870e4122116c0711165083e1ba80fc8273002c00b8138840f176c2ac820f29d1080e305862303c507f62ae86ff0f3907ee67e92f31a8104ee415813a814f0d0c05341f984d60d0489f41e981620a320f3c04917d103fe17480fe83c7014ca3641d580a652120d9c44b0365073e029845c8393014c56c41c780a653c20dfc0530e85036e02980da837b014c45041bb856231ea0d6c2af173d069e37b83c2834b014c1d541a380a6100a0bec0530809058602983fe82bb014c7b5414f80a605f20a3c05312f904e6277818a8257158c4c74129875a09b2093d2ab03a9047e1a3846e8013002447a411980a61c2a080c56907b903fe7d08a4481fb014c62e40fb80a6542207bc053251d03461b593ae8173172c13440a9916a4f4a053c3471479028607a811880a7014c01c80a11b220fdc6db40a180a600e46db8053007237bc029803916e20ff465380a7127224ec05080a907b2108a054d2ad01fa231c0b6860f1405029e02980391b6e00e40298def0072014c5688b7100d21c32050c1a528fe0e7c03cc427256901a636a86e51d2204b202ec0391b6d014e02980691e5a0172034c0611e5a014e054840f00d202a402992a1025a0fdc05080b9007230cc54f8d3d1682029c5df40698152103c05480b907fa014c950812d00d200e403c8a8f14e628d438c884280f31c6402992a1025a170401c83fd00d219ec06886d51d221cac599807910910346386805280d300e40348a628173104405440a787964372050c0a1081e028403080b900722f345568b01014e36ba05cc41901430284054409b8072026a050c0530e1a0e7437183fd0df21c4c2ab84d3014210945d540a18bb24ecc41f85a70b72261405040a9807236d455692a11b5e1c3436a80a9179a202c5a740a9807236d438686d5254236bc20b80391aea2ab47488b4e814f506c5a740a1884e1094373409b96822a7c4058bbe80f31c643e7807916362b9403dc1e12ba501e63e7811129624e8c5cc4069807250fc5c84061807236d202ec3fd09a600e45b783f70072363c38c805307fa0fdc01c867b00ba28042088beb081e359c01c8cf1107a0cf4a5887d50fae1e9c97b92a505da29e4aa180c11bb603b407a815d1bca314c282826b0666139a02ec039081e359c02e94250639014e01c8b6f07fa134c030805280cb120c9c3406187ee00e46c780390e3233c44f8805d88222faa029cacf0073019403080a72bbe) (ReplayFast.packedGroup 6 0x506c5d3405f83c202940ce821b0246018c1a5840b0baa02a412881b90a3e15ec0c393d30d9a0654118805f29ce0af4a2d8067228102a60ce80a50436048c031834b08160adcac9864f0ca202a409d81b883f310cc218847483c302940ce821b0246102c0f085cb2406543c5b98bef15a607743e282f483c302940ce821b024600e4205920316e60ac443c41b9825a2dcc5f7941b15a50676052803929f2018a0cac09d290d061e2bd851f0baa512c93b801702ca3abca2482bc8277512c93b81652439048e09180a4824f02143d241238072018c1a5822108590296091840d024e029409180630696089c2078f5b0b9234dc56892ff17d9049e062934b024709bc09d8127014a048c2088ad11ad236444c38d368277049c0528123018a4ab4208816d1ad236440ca8d36824f048c05280c500c60d2c093822708461be4216809b8e1a1c4c36a85730afe04b404d8e9117e229fa093c0c502463cb4211412387f2001a062c26f1bde103c0628dee8243359c6c78d3505f20922062c40b017710440ff8d66814b2dc42088b7115ca2dbc37c8ea1081625bc58d8b4103c22d5c7968c7f143901a60c3812680c702940348063018a088410d80bb0242297c36a840f024649ec0968a53170e29744cc41238b92294c5c38999182a308c0778171011904860528069081e315a05dc0a500d2103c57f40a7a53a04b2052c06900c6031410d80bb014e02945c38999035e305414e8123240600ba05dc0a700c6031410d80a500d257244cb8c13170a048c637956724063122053c063018a086c052806915e22b544ae8aed01de4ffc3be88050eb2472457a920315ee13f4993940515f201ac96440a580d2018c0528221043628244a18a23148228f415193ff24061df452388050fba292c2308a50814b01a403180a50a42102c62a40a58426293a034c063014a031405d840f04360884053812102762fbc4c08bc314be077c1058069175104ee20782710409048620380ba814f2b4c4ad8a3914ee161405380ef080e2a8caed94b301921df456087592406516c55d894f281502ee03180a5018a0934090813b043608840ce81b900da07e45e180bb176d07e62e4924328361de4096876d24f607ec03680bb05d906e64c087c528360a420ceca0500da364c05d8d6a827708841258ad28243093403180c5014a04ecae4821b0442067403681b917822ed405dc1df0b9200e40cd83cb017604820dcc06d0402077403685c900720f2c86e8121825a3e940dc93390242028a0cec21b12fe272c4db826b033a175486e812d0af610a41a089248277031401c824d00c6086c11080a5027616148ac842903f2029c10b8a2914d231bc0778a8b206a11840874217844200e40fc80a70436085c1328a26842f088401c81f9014e07748fa87790fa2085c5358c0903b5085e0ee91f50efa4bdc077826b28be1a4410b41f9929207e44a3426584d644fa09dc9591522029c51b81dd085247d43bc87d11542076c8c683af227e04ec53a424d80c6031410d85d5014a09942c2840b04960a341e584290542093414342a1851a0f2c4c090dd0f8a0a46096927b13890a364e68bb700da048c65f4287973a077410590dd025a49ec659424b8b0a086c11085d512b6029c51c8a7701de2a4c13591f90efa4bdc19a86910852085c2ac8e4529d1085e11080a7043640bca57810f049611849e482171f21099603180c504360884052840b15a62fbc102ca0500da048c67a4201824632f209fc70d109a0e3440e40c580c6109c00340a580c608141108201144204fc062842904362ba44b9806d0572088420380a524061184051926512d63dda052c06d168a2c7c5b080a501de13f4a9740c580c6081410d8221040203144b9420596e2080609f95c900c61fbc796813f827e2dca062c0c5166d04fe2078b6f00c6086c110840b0bb210a44b88a1f00da2d0c15c8b35163a2b9c1e5826b01de24942b990ba8247066407793610ef61df495f8759024604fca02419d8796272a094c6fb1d4103165108b1f15d20b7c1e593ff0ef64afc3e383bb0409018e062812900c609942168f5b081a103c01c8c1f149e2bfc3e28b8280c704a4062819d080e018c100840d00722b4450180531a6e082c3e2873e8403018c094819d018a10340039223025a080414382718dfa09c2143d41b17dd0806569895b27360802031c19d02520314031820780722dc2031c407085a103419b8a2112e62ba458f8b4500da2dc40f08c7f00c62d6c4198b66833b103c094c28d00720c44094819d051a0a841038287244604b40b989cd00da35ac9cd935309d64bf46ac420785420a440ce828d0796220413582bb040e281215dc5d5243616142fa90ac854306740628a93052204a40ce828d007217540628ad312b610b49cd921b0b0a22042d194e904d600e41848ac0852304a40ce828d018a0a841489223025a10242e18173108e2eda148c0c5051a0674094829105432b4c9cd840912b6080651c8a7718de2b02094c19d166e03140ce8a2112e60b7c094419d851a0314208840b244604b4100819d05220a8403695c91a7e321c05d42a1a83625e2148c039079643620cec411033a28a44a48a6918de2a2c9cd8a90833b00e420584112b92256451b8a75033a4fa407787790fa22a84190855920550806205841104020a44596896315b6)))) (q (q (q (ReplayFast.packedGroup 6 0x134c07280cb116210442058895259a22ba072c615047a08e411d8607047e090c1e38c71039a23042a691111d661a341af833907d222fa065c02500be032c20381a28197009401c88ec817b1094012c007017a186411c8607047e00942148bfb13fd009602f84d30c2a08f411c8011003e181ca15911d004a1a3205ec0bd00be134c30a823d0472181c343911d063610a40a988e126a6237205ec8bb019602f420488d08197217c00f8019112e0424077805f09a618543038687018719ec82040bd80be134c161885f00be134c11e888528ea031c7fc407d802608f4a0f4015843a017c1a887870126005415e82bf050217fcab440158026005409c402183c6073c907826280371244065867f0d16039c80b40138036017c269867b0c261814343918f002601f421880210a123d941118463123500868c788fd0042017c26980390026039443480cb202d009646d80e08043004c491401b922a004e00988a5231e004c03e86130c0a00e4284858512320b3c3af86850df2509c9a988f9026e050ca50873a8027008405e88750042218c009888902da10c40b98171121a150c46c4013804202f403e80130036009404e858903f2141c48840258042184c30b861b0c1a1814436887d004202f403e8431002600944859521031a240c7be84ff1cfa140c7bf40218c0a017c30986870186181402f861300420b4400980e104ce014c08e827d123a134c10686288187184c02f802105a21814343805f0026008407084d3018604842158298823b1be43898585231d030e02f84d30026181439d844900a6099a05ec0bd0186047409d805f0b1a01f430986050072179418b868d024233b40b3d3ab1e2104ee08e805f111e02f409d80070346102c13e413b8c26181402f868709a6102443381a3018e048e33d9016823b030c05e858d00fa184c30288631112463c01c85e5120e1a149f340c3823a030a090c61300420b4418d40c380fa10d430984330042183400d810909d23cb434e40bd8b1a01f4009802101c2038c02f80c3017a047630b82152295030e00980210b1a038c03e85e5231d02f6a2d822a817712f491740b98aea066c0b993808153102c0d140a78b9a232a052c6b30d7a479a04dc24520a102467f48e1d223901a67f492912239019e96a86b6805f00bc4cc405f812201a402980391a6e01a401c8091014a017c56881710b92026c033405f812201a401c8def2696017a04dc40d00bf017c04d809100d20fe40298039014a37bc69b8d691b22231c1af81df0e32076c0e287d318aa1f043e3817f15a20f240b88bf9258a1bd405340a58122081c034409b80d20fe42118091881e0294034805307f200e405486f90822026c37c8091116e04b2053c6d50db2029a054c0a5082201a41fc8053007204845b740a59e5a01a41fc80530072103c05d406980be01a4111800681232c9c5a08a1d0f862cca034ced100bd019e568884717d9018e30586fb12a9017e031834b014a019c02f931f049e096c05492032739017e052805f00ce15ec98d80a500ce4c7c031834b00be101c207840d0af6172c99c851f00721754034825101220974aa4811d0baa480ca2d80c28123094499c857b0a3e02e493b86110e021b3c51981ab0bfa02f42ea920328b60242034c039015201a41548e54823b47bc4c58319097e0b52061ceaf012102f605e850729cd02461e082bc80d302a40488eaf057d019e02f80a50072018c1a5840f081a10b411082710371017e052806300be019c127811d00d24ce4061818900c60d2c12780a9240623ea061c5cb0af6093c01c834b1caa030c15481b31d5101a62bd8039044201a208ec06300ce093c02f80a506963d6c110821b023a048c581842306961be415f8ea126e1048e1a58f5b0436088412781d50846003c00b834b0df20a6c15f411d80ce017c031824f04060d2cac94067814a018c1a58039085a086c02f80672b92108a033c0a500c60d2c01c842d0436017c211805f014a018c1a5804f00ce172c08e81fd01723954399860b0c224ce42bd869f28b6141c91a80a8823b013c01c8063069610b41108231267204749e994db0bfa521a08ec5cb0af6147c01c85d524ee40eca2581670b760ef425884ab0239019e0528063069600e42168221025a086c09180671651048e0c786ed025a0ac436c950b143d02f62e5857b0a3e00e42ea80b924ee184436794c5017a047646283188153172c2bd80390152003413f40918a3e00e42ea929908820974a6d87252b3e0b549448eba80bf0294031834b00be024412785852ad6564a048c091014a017c0318bd306960c5c10d82210b0a102c2ea827d023a147c2e59339034e048c411870d0a260ad415f86e108fe187412884890cee4d62091c1a70696102c2ea846111fe564c35082391322237c23f861d0b6e0fc4339411d814a018c1a5805f17a61614ac9825301ef22ac3894091814a017c0318bd3069600e418b821b0b0a102c2ea92031d4209f49ad95930e1a1bdc12982510de2187423f85cb05962314a8783190d4249944c581eb0112047407c89b880bf0294091805f00c60d2c04880f704b623ea07bc063049e0d2c75488ef15c64dc407d88108123018c127834b0b06024412d92030153172c01c85d5062a09dc3d1409180c6093c01c834b1d52564c04885ff0c460e9407b40679502) (ReplayFast.packedGroup 6 0xb5c0ab42a185ae510a034c2d700d1004e00984d280bf017c269429d85ae318a14dc2d70c950a6616b9474852f0b5c17b429185ae306a146c2d71c090a1e16b8e1883d30b5c0f4428385ae12ba140c2d70c8d09fe16b923284fb0b5caa9427b85ae55a20f3c2d703cd09e616b8bfc84ef0b5c50641c7838e134a004c00909a5062e0c584d284e30b5c4c241c385ae070a136c2d70e71036e06d84d284d70b5c43d426985ae196a133c2d72845099616b86ca84c70b5c349426185ae336212fc2d723f506f616b81bc84bb0b5c9cf425b85ae3b7a129c2d725a9094616b9458849f0b5c62f424d85ae4fda125c2d72af9092616b9590848b0b5c338424385ae502211fc2d7251508ee16b94c2844f0b5c413422585ae38aa10ec2d72365085e16b912084270b5ca2a420b85ae504a103c2d723f9081616b922884070b5c169420185ae48ea0ffc68109a507f618784d283f70c0c26941f984a2134a0fbc2d704cd07c617f84d283d70c2c26941e18602134a0edc2cb09a5073e16b8260839b0b5c13141c585ae0d4a0dcc2d706a906ce16b82cc835f0b5c168417d85ae05f20d5d203034717bc9e4401b822a006c26940dd81ba134a0cec4171b6d01d67e48fc11ee201d47e6419b8e7a11a414782db20e214b48ba40d988d20a3c174908f239e14b48ef4013802603620cac01316fd062e00988de8257004c0954189802626420c3c01309a104060098100820b004c08240b7802602da0bfc01303d505ae00993ea8287004c3bf413f802611fa06ac0130c39009e009802681271ab47d7407f8446017c03f94350d1501fe111803900be2ef200ac223062d000610e800106a2017c2698015039210b200ac00101260d4415a821d085a014c00a400181aa01fc09f8aff101a21bc10e94511932017c3458039058a577c0ac8153000104fe06a807f18a9035603f821d00be0354012868b0822102c2078521101a21bcad38317025a3264aef94270b4e056420d81530e660744000869102da2bdc57a95eb15f10356205945100fe0a92054c05f015210b2045c3e507c61962000c07f035e017c26981150cf63ec480b91cf019a00048ec407f843a017c141813f0286022c2c6934900fe4eac0e8827901aa07c20abc6072a8103563ec88c8813b155c2b281d88117022c02f868b28a2055a045c157011604fc04e821d00be134caef81531255022e09f8283043a017c26980d50092022ca2a825f0c51035602f8283028604fc10e82630c6a0354614816a81ab0354134416b82d605fc8e086b5052e3ea20bfd14d0d6a453a0b5c16b05560a4c8a9416b9f5e0a547c04157827e001a0a1c09d027e0564aef8006827f109404e4139a2622da48cc409d843a0274216411980be505204ec28300be046401c84d300aa068c203840b07ca02740e683c71ad1024602f809109a504863c483c7079a2a1a070c0e1024215fc00981390c62038402980110dba04fc3308bf50c3904fe02a80391b6e0154ab78160827304e402a817d061a0e040b0409b813604fc1c28734827f437c1c5909e827704ec2a4826c8277413c82883792091026e04d905881c3038409c805502fa0c34183816100a600e420a838125b21bb4305959304f604fc61e413980aa014c01c8139031e159c02a8039027636dc02a80390df236d209dc05500721c4c6da405b80b622da09cc1210afe015409bc03900b61c4a090c05500c1038601c80551b6d019e78793371cc901562128121003e015402f923300a6038496c857f004a173c033815d06d21a1c33386630cc2039401c83e707d233cc2eb83b70b5a0bec15f8c548243038402f923300a64b6402a83690d0e199c21284270afe014c02f80250b9e019c322411da53a4c240c7405580720152084c301245103fe18082ad1c31039e1f1816a81cb004c63186870c2a19844014025804a017c1eb40e381c603941bd80ff20dd039636d8ff481c71b4c16e82e306f63ffa012c013084e009400c8053002200e402f80e12202504c8fd800d001e010c26880e50816038a072c02500be0384a0980530cb602f400c882d084a017c26986cb0195038ea688ad081c300e4386805580aa007a065c6c901c20dec06540e1a316402c16d916e81971b4c8394025804a02f602f84d30392102c04ec053007234da012c01f0816017c26980250486109400c803919e60ce43239118804b007c1f28039003e008c62a84250032014c008805f09a611240738025002b101c00a4025884a006402f84d3089200e45b8805323fa0b640b88ad08047102c00fc05f0345006602f868a8023009411c823f121e235401c80bd002202744ff8025110e226c0ee886111aa186411c801f0c0e08fc00c86eb0b9223948fa87790eda07dc461810902da03bc5d84011804a00e446a82390046004411f818b288a027411240bd804a243c0708025121e2354065821f0179038644d809d804a23540118011017a08540c58887007208e4008823f0032086410a886110e605c4070920312020274037815681c3004400f890501c603247e340cb804a221c46a87c510e502f691180390472008c008823f032646ec30c86070de10096012803911ba032c05e805f0472008c008801f047608fc15a80e501c2146c0a6818b20ca1b1c35340e58472017c2698615047a181c34384488197032c05e802500be)) (q (ReplayFast.packedGroup 6 0xd62002c03100660e5c029826f000a000c05f846704723f4c11a848f055e39ac79d8f3f1e3a393476d803b085e058c05681b1008902fe0188337015500161378031000a00cc31c80670ac2158c06d80bf1c5a015c040828d055e050612e8652817f1ae47144033817e00cc03385610aae078423d814b242502fe01880bf00a63c2a05fc0330062014c19480bf04b2054474740bf8a3e1c0c06d803100a6019c05f82810676006466840bf8062147c02f835b017d036e0339478817f0d1c61d40338ac2155c23d803100662cfc055c05307a1026e28f809b06521eea019c03100ce014c28f80330f763d1404dce25093e3cea019c03100a60ca2018c51f0ac6155c04d80db006209bc0218033048608ec15a80ab017a0b6a055c2cb04d207ac70983891c6500ce11c809b04de010c2b0855708ea0ba4055808306e600e402f80310b6616bc29282f3010e009c05f8033007208ca041c5b30b5e14940418141017e009a179c05f045e08ca174c5230a3e158c2ab83990062147c2b185570e220ca40f242dd8d723a7216dc0d903c909be2ab856108f509a61658e7307123db20f5c67505d20b2c73283891e2d06467098e330706388206dc5610aae11ec2b08557042e0acc23a805f02b20d6204dc5610aae026c0f0821708f5026e03385610aae026c02f82a108f6025c909409b8ac2155c23d93dd00ce15842ab8475029a484c0f580db150a4f5428f85630aae3cfc785871118b2026a06dc5610aae11d40a68067242607ac78593dd03d6540479f809b0a3e158c2ab871318b1026e35c8f6c80cf08e428f85250ac2155c12c850d0a16036c13782db00924f7413482a108f6115c10b8099004e0644059800300ce04b4117809a80cf033c16e806685b709bc06d85af0ac2168c2ab84cb0476010c23d426f84b2142c13742c98ac615941e28e231c3e388470b83af068a272a162ce2505b63c2a15fc7111b69036e06d80310b5e168c16484cb0a3e148c06d92d9058a096428582338a3e3a4c75182bf1cb9036e16285af0b460b2426581fb0102017c12c850b0a1a117c2b085650aae036c1798db5256a08cc23d42f38a3e14942b1818d05af0e849848db4858b017c12c850b0a1a15842ab82d7058a11ea16bc2590a1a017c28585af0b460b2426581fb0a460204070851f05ae4b647858b171a2e4f646d742d780be08ac11782390b6616bc29280db0be6009c10680be85930964285850d047214942b280130592021c90a81eb03c2147c29293b706b6017c5918f0a859307ac02f82590a1614341178e8e846708bc74984910472147c2928043031a3a6472e8625007610ec3ef879b01360b240fe823303c23f4c74e80031d0621fc71b42c98b5e168c26580e11d1d09662b0855708e9027628f825900a2013412a809d025a4f5416b409d809a027428f8e5d1d1e0b2405e409b82fa3a3a014c5570b4600a42f18007017a05740a7817d0856026a142c10f027e0a12177c24100be1514028804d033604b201bc037074e3f7a176c7810d8251ca172c7312ac909d6172954b267e069423c827485cb0ddc4ff926b0aa50b86196805e85bf19eca6842d98c52017a16bce931cba14b475142d58c3e017a0ddc1bb2972010c18d4285850a3eea13ec635009a07320e4c1c900bd09462ea851f0b96092a122c24507e6092a091d41724262544091424b848a092c94381b2838b33a480b40e3817a0b540e280e3017a09dc49b825304a209f406c812d1a2907160e280bd0bbd07160e280bd147e2bbc9118c1d031e2b720e2c1c5000206e216ac0bd05aa084c31442d5817a0cb2169c58b190a1bba168c377072508b6279822c859f13cc37941e783ce017a0dfc1bf00210aee0d7805e825715a4095413f93fa27dc4bf80f5136d035609f848d01a90a060018f0b05ba3d1213fc73b04ce1d7211fc0b504cd072601c861e82f73ae47a282e71e15038e86582e51fb1032e105805301c605ec65a956d0c2209a405e823f059e032a0bdc17b00a6094c10582ba837b3c8c1bd8e7282f7038c13f805304d2097c1058a330dda536c0be81c9050206f44d0840b080e05ea140c00d017a06bc065417b817a00e40bd40e3859e18e433a827f041602f4029826901c6094c01c8a332aea22a414042bb91520aea0bdc17b15a109fe029826904fe1b24167c3e503910b2e711865f1e6909fe105805304a6014c165941704fe22a496c42cb80a6536c11f42bb804a05f20bdc3c91acd0586212817c826f017c09b8160829305540a4817a826f105415d405b80a60b2c09b805b26960b3684386d12b1504de05e803900be04dc5e681f98f8a2ab209bc03900be2d3a080ce791d160de4743405b8596038402f813703e218e40fc805b0b1a049c973859100be05842c68053002205fc78880f70a72040202dc05b00ba1be445b80bd0592415482b86b92099016e029803900b6063a09bc2cb00be0b1c166857f026d0b3605e8053031e04ea165c05f007208a4163c58d26660aea162c1cb045d0b0e09d80bc857f017c2968dae857700e415cc05f1b6d038607080bc856f19ec52a42b580861f640fb41818302009a158c039169d02f60298039017a345a00fc01f02c10aae31a928c855306740b042a58c6a07b2151c4c7098a18d4243928c80370b5c00d402185ae00820f6c2d703d9039616b80e482af) (ReplayFast.packedGroup 6 0x12f4087813f01850086010801900720124615805e8043011401040498816017c10e8290808b017c143835124250086024857b0816017cae480450e66103c38d86e9009e00841568194808b102c2148044809310a4205805f0bce17ac2d387330066011601c805f043a0064314403b83a20b7c091403382a6484a018c6791d8d00b62a786c30149009e4ad802708222532013c027128225342058947129601ec3eb92a5081e24fc8fc8948804f017c4a640058b8a0842001c0030a3e158c2ab871303c9000e0028003167e014c016863503f607dc04e842b0ac6155c0ae871100c1001600285a30aae178c0034005804e001400181fb02b60f4a013c429000b168c2ab85e7000d000e28f85250006009c28f80050ec200c41948cb5000500c6001805306e1009e02683950325000e0018f351e46009c05e81f1037a0df41058f6c804f3d14001c031004e0ab49168003008a00cc156940f007500ce9168003055a011401985af0b46147c0028761099601440248e2480a348b41568005037624840aa94988093017c28f80050ec238fc79d8ca1172d011605e81f104c23fdc1718190804f147c2928027009a01140298192808b01142b18565078a16bc2d1851f000a1d8401884cb1db63c7479583af1c4a3cec701849f1aa2119479f4045804e16bc2d1851f000a1d8401884cb028e0acca078044804f16bc2d1851f000a1d8401884cb0092051c15980270c720a3404b40498b5e168c28f80050ec200c4265804903e2389401885af0b46147c0028761099601240f880270daa158c2b283c500a2015c7368e07036a3cba02bc1f100be127c02b835b01d63caa02bc51f169229bc0b98d45259630da028c5a300be38fc2d7851f000a1d842658b971e75012671f85630aca0f1428f80050ec2012405e80511e5e388c7008e691e62127c23281751565014602883c900b2015c710405986f60ebc73040578a3e00143b08f1f1bfe3c8424f84651565014628f80050ec2014402b817506f629c478f40578a3e00143b08e6d1ce237e424f84651aa1014628f80050ec2389c709817514e1012671f85630aca0f1476d8f1d1e560ebc650851f000a1d845078a8b14e20334713403183c200c40a7820b1e8a00ee3948f4e80630784024851f000a1d8401d80cf04be00c201dc2b70063147c00287610ac6159479583291e763c7479f863929a603fc71f8e0319420f1476d8465075e2a22016c21303f5009e2d1851f000a1d842d784cb01363d12002c00500a2147c9d785630aae009c102805f006212d401d802d281e1c4428f8525031a168c0e58056805b00140138793005a147c018844f015500ee00280310a3e4ebc25a85610aae11f2018c005004e0814018851f275e08e4292801301ba12dc016805f01a6021c01d9203045d00ee2d985b10b5e168c74b8e830d7e3a72018c005004e081402f851f275e16bc2b185a30aae49b426484710a1600c4a0782be8063009c0168005040a017c2b2921500b100b6002820500be147c9d785af0ac2168c2ab80d1021249b41ac4027800a147c9d7863b0a4615842b1855700ce009c159803108fa142c1e9835b005900ce7a282e31c49009e01d851f000a4ebc11c802700a6094c0708080804f00ec00280510a3e4ebc11c85af0a4a168c031808300660af42388089099202cc013408380c600ec002851f275e08e4040c2bd0b5e14942d184710112004c264406380ce001428f93af0c7608e42918557096a02041ad818b0de2018c62c8f171ece1b147ae4081800a24dc0194067800a017c12980530a3e4ebc90180068077147c00293af0ac2155c15682af01a611f425a806700be094c029803a80cf147c00293af0ac2155c157847d0a1601442b180671c7e0b5cac740678a3e00149d785610aae0abc23e850b00620ab402cc22f00b100b6378802c80b3147c00293af0ac2155c23e84b51d060b7474c405792a636d2019c51f00060a0422782c4806315842ab850d2a0500b693a8db4800b00c402980571e1600c40298f2b000a0a9c79f4005800a00c4019835b00be019c33c8c36800b015c019802d0006020478980311e6a0d6c02f8005187e0a9c7af4005806200142b183a10aae1c42016c031000a0e5402982c10ac6159402c83c50066013411c85610aae3d140fe847b08ea020c01681ac80b300c40198053015a000c02c81fd1e8902b602b803100660d6c02f8005072a02047898f351e4602b41398ee4815b15842ab86a508f501660338031000a0e84019835b00ae0164160883b0ac2155c23d94dd18990166029805f0ac6155c3888f2b1e16016461f409780be158c2b283c51e763cac78e8e251db6127c1d78d4480af15842ab847508f60564018803306b6017c1ac40458ac6155c3888f3b1e563cfc7128edb093e0a5462440338ac2155c022847b167e01142ab8561006200141d0847b0566158c388805300ce00cc02b82e31e763cac79f8003093e48b462482951db5015e01880531e8900ce019867b1c59011601980050062014c022827d007700ec71240458ac6155c018800507421c442b0847b00a600cc1628003072a019c12b8097055e0b2401d814100ad00ee0bc8f0a8067019c2b0855708f611d40a69212800b15842ab847b000a00cc31c803100a600ec12d8f0a80770014018805306b6017c7858e8f02aa))) (q (q (ReplayFast.packedGroup 6 0x30e414f9068803b091c00e8030808b07742bb817303ea20e43b78437256e091c499856b265100c60cc80311872018c02288ad22b60a4c7db40638e823fc41498f74808b127c24d91e522be3ee40fd8289227100c6823904509363ef200dc1730b8603b404640139b72161400489e907da369c02b8db31b3a10e400994270a12040c55885e317a214c42d2880902224d8407681128027015c6d98db90b0a00244f483ed1b4e10e427c85750b8636b433c8bf309061144ad4400980122ac46dc85850026369c901945b1b3a018c6d6401380ae36cc0048ab102e6170c27e80c90cf201cc6ce81ab03e601946d6400980ae36cc6dc858500da245c0228009042a4b8c4df85cd020900266dc858500ae36cc036956b17ce245c2e18bd103ba019c6ce84ff0aea00240b68183075211346d385cd28b636b407881170026297c9848d4f0dea224a009c0f10daa050c299848703fe202440784cb138e1d6406086b3025d002602b8db317a2019c6ce8575008a01b46dc85850072002403580131b5a516c6d3801b00621b540e3401389fe03c423686b30d5a1d5c08d40099b7201149e28bd100ce367427f858500ae36cc036956b122e4cac9408197033e4bec36a81430dbe00c46d3945b090e36b406f835b0316004c00481db03a900c6064803080cf01146dc807d013202ba022c1151b721614620804500f60f3c5e880711b3a480c0338da70b4a266c6d692050a0e114cadb8359200901c608a804500ae36cc6dc85850aea01c408f808080f704546208045122e015c6d9806d1b7216140b6818300f62f4403e8d9d0aea01c41d480819b4e516c6d6822d261e046a03ec16d1b7216149018da709e236b4419850708a6072c23e407b8b0a085497181a1137e1ea49d480b70b4e2cec2c28039042a0f3c3d493a9285e4d2c92f804100fa1c341fa841c80db346c03d8d9d2406369c27e81770db219e40408bd103ba01b2040d2031b4e032427e85c300ae1ea40d580ed1b5a120c9f784a50a8e13543f9407b82ee15d41d48da70b9a4b8c8638bd080e7032438386bd05a5015e6dc870d0b96015cad989e925c636e436a933909d6161401c8bd103ba01b46d3945b1b5a03c4350810f201e410a036c5c90192035a033d50f240636b44cd8da680af36e43728d1b267213ac2e58ab102e2172402b8dad00ce480c9a78da713d2032424186792711019e6dc86e51a361724558922300ce086497f8bd080cf367402b8dad156227a4031c10719ad015e6dc86e515624ce42e585850072543c284945b1b3a27a4471882300de3dcc0648da680a349a43ca4049a4064c842819339277901161a389e88077279409a89e8805f00bc01d89ef00da2aea01dc02f134a01cc013403398b64772014c67b01d10086909805e802b104402f95c9007200842ae86ff0e0a00540148019017648bca2d84b50816089c01982850c621734100820b04d603f4ac140338052017c010855d0032516c20582270b9a179c91784b52b9253cc05d80150ac6104401c85d9207604b4019863504e210a40cd8c792b3d00ce142805e8053102c0148015004215ac2ae841100be572401c80910066080c1248829043a13a409f82ea8067017c01c831b242610a479940298042157401485cd0bce00542b1805f00721764205824b08521cb439d80b504fd00a6205802100be005490986ff2b9200e4014822100661cec12482030366099412883bf008900ce21480298042157400a87050dfe15ac20895c90072488c21685e70bd64ebc17285a500520acc23d93ab0a2613a4a578ed9031a00ea014c05f242600e402840158042157438286ff00be572401c8015044621bc1a883ed081617ac00c803302b200a40248051844a18a2024c03903c60b440714029a9aa1ba45ef8639063500860108029044650d400c80390c02012402f80510c72187a028c029044650d400c8015101a57241a8840f10de000401086030816017c02893c10c7a09b413c820f054101460108029044600e4a1a80190c02012416c402980a200843008049005210a40e48051085200a401c80210c02012402f80570c5100ee02f80390075015e02f805700b353cc9094057804201442149223081e180c205805f000657242ec921302de098c2e68375016a01140274051805200e401086010092180c205805f2b921764216875d0e760a0420782210c72099c31d826306ea484c81d80450b9a013c05a404988162f7c02f40298816017c11380210c620064221920329e618d4319805f2b9200e4014824128e60a5c13184bd15c609d2014c0210c6a18c400c84430b9a53cc20584112b92012400c805f0bb2098c259802903d2552c2dd80fb009d01260108635085200e4170402180be00840248157007208e411e805f05320c6a024c00110de06fa010c40b00be00e42ec805100420054216840f04420244024821d0e5e1cec140827f2426173405a4049ab9200e439982910b4e1c6c027873b04fe484c131837500b2011663c80fc8043017c02880210b9a01140248057085203fc0ca85e680931cbc02440598af64ce425b81a880930084022805f00061734024805100721764214943500be08fc16c4057a4061ccc214857d24461d82022c04900be014401c80450635014694681ed0e3a1cca022c0210b9a104402f95c9007210a4a1a85e90a06) (ReplayFast.packedGroup 6 0x175402f85dd048a00a200dc06100be0174008800f0036480c12a802300b6086c93286a1008b24dc02b80451371015e031834500ae03bca54406393022f8c1a2805701e652a2030c0150021017600c801a80ab155c138404f892e09aa00ec01d00a900f601e86bb0d82013a02dc5cd28b6140c242857b2771016600885cd0baa017c138801a800300041454057800240d202ac001193d014e000817a807b000401e405180020e3a027c00123b1012e000819a8093000406c40478002024a022c00101f100fe00081248073000439d403780022262019c001239900c600091d0805f00047d9402b80021d72011c0010859007e00082d48037017c33d801a803b00046444007800217ac003401b8002017c003801500fe006c4b9801d2426071200ec001000e0054000800723b2000464486c10d42140c8ea401b8002017c1a287cb2335005e02f9213002e0054901802e802f016402f4013800224aa008c007000300e40008db7000200e46f7805f00260044065870c8003008c00b8061000200e415880311799005e20b801e80271094008817d03e100460088013003a017c02980bd00ba1be408e8381003d0046009805f007236d4000801300be014c00880bd007201742ec804f0df24ecc00f83e307ce105420b822900b604ec00b818f046250a47448537034e1b8429c816b14c1004e00f817d002600040b0801a80270584029801302fa00ac023926b031e081caa48033003700e400d80a91bdd00ce05e8033084e0402019c1a70afe014c008956b031100ae0be816100c5004e0158161002620da00bc0bd002e0482018c0bd007207e2015c3e5003d009e0048b52804b18c4020400f804a003c2c29223006203da007c033004a488c018801500fe017c008803900560114024827b03ee073c12d800b001a003c096803f030e24f40138c6b024a55cc08688f7006d012601292230dda00e40128049003217342f484b529e6488c19140498072009402f892b008b011402f8031049a009401c89ff0aa6011c0b44045804a488c37640438b9a17a2015c317004b017c0128277006200e4021802b008210a4120402b804a172c02f82770af601fc01c84290055010e012822100fe017c1318051242500ae034944711310096110818f0056009401fc03f0062017c0fb800d0fea0aea01fc03100be07dc006825300fe00e40e181af007e1c34033403f8b9a0192012c03100be00ac0fb824d04a608840c7812d0436005403f8039007e00942e682a30bc2010c177873b0fea0aaa021c24d04a60a8c275849103ee010c0e7818f055a03dc5698a0516e62fbc0b980c70aa201d2012c05f0032009464491d8807f0054018805f049a094c096807f007207b431786a10de2234c3868044805710a4018805f007200ac02a802b0032017c01c84bd18e60bb2015c02b00fe017c01c80690eba00343fa81ae8057086c03f805f00720124034889900ae002c01f804b2426173499094a500d64d8c01591ec80d7017c03f80391132484c2e68069001e00343ae817b04361754141806b0cde16ec1f881ee80d700e444c81190eb90126018805f0072006402484bd00ab0104120404980be00e4176805f0083199c946403180be00c413b8041009208840c7404980be00c413b8041009a00e42fb842d02ca085c0c7858703b101060208039006218e402f825304ee01fc024805480cf017c02ad213008a04b2024c015008200c431c863500be094c13b86010bfe4c8434d91e9026204b2022cfd5051d0106675803180620da401886310032110ca79818f007208dc019c0151a7100c6300801500be01fc02092130bfe00c4024869b007200cc62182f1027100ce02f86c30d5a153c1788032808317fc02040318bfe017c01c863d006201fc02f80390096484c0348723096e301c3608c428083017c01c80318f5e00e418d8015252a3222012c6b50d520112000c001002f007c09b840702f90006386803100a6005c843800f298256341f58025000205f40709087033e1b442c682cd0292075a012c70d00a6005c843819f0da201e43868053002e009401c822b059900963868053002e009484386d101ce5632012c413003d005e79680170002017200bc017004a017c00d8166804b005c38680310b1a00e423b940f003e017420b841506b24564115885b1879005e163817d003e102c018802500aa006c00f80530e1a0e3401c82c300ce010400b925f0e2e1c5429c95628083014c3868031003e01041c6809f0252101c626801b007217e462a40678e1a014c008803f04c60a5c0bf93b70dc214e40958f1080cb121c5c440318b1a00c4033930526124efc01c806480cf00e4033817d0552016a033c03100ce10ac973406780be00c4065806380be02f400f80e1011500c601884250e1a007c01c817d00c500c678886f700a61bf42b485631172004400f80670396023c042817f0e1a564cab686390a72035401840679e221be401c93ab00cb006c15c4063833a016a02bd1df226e0b9c8cf4031806216040934045a0420b8c8c04031830a060200ec05f00c1006e213817c802701540be40099b6e015c00489e91b7216141f680130346082455895b517a206646d98173269e168c2888da70baa1a84807801b026601ac02280c1019a057c4f1801d086e4ebc29888ad101204449b0870d0cd6)) (q (ReplayFast.packedGroup 5 0x279c003850926710036000800913ce040c6da4009802200045a8800900022d4466a800d00160d740078015179e480c002401580022d4466a800d00160d740078695002a077490180032862028400c400d800233545a88017179e0034637800e803335dc20a8d4c801b000408a800d18c2005e0008b5100120034002820d240d005627e84ff001e004e9018002801b000466a8b51001a002c0538833001e36e40028c6f179d0036000811519aa003400785cd266a4d1497680030d2a31b4557400d80022d441ae8cd4801700046d54007800236d2002c001002257245a880010022572400981e5000a2abc00585c903be000c003803b01720e42003c0010019001600080112b92004c0f2800b0b921c640ef80030b0e085400392e30f5217340e9800f087200146d584e100621ab401940138022172c97180010022004cae48aaf00020044ae4857b28b6488c10c803b000633540838daa802700040089223043200ec99c84eb0016077cae48003155e01bc007934507bd003e0008da4800b13b4241851d0aea10e44b08004801b040c44f86428017105c0008d752b9235da001c0010022009cae48d9a8003004403f80110002000c005802b08520004001801f0017000c000805f0016484c00980010016000c02f9213085200da005c5d50002000c2e6800b0baa017c21482450aae179a005c05f00a60912000c00300be00640058011001e53cc0008667004a01040d781a5088631e2000c05f002a000c00686610001003614e869d0001002e0088019000612f4260805f001e53cc9b1933901f6098caa54003803610a400580170006007449b805f0e1a18e40e6800d004219b4016401d8006079c00b400b8022007400b800300be18d407281cd001a002c15280190036086c47b810b0852011200ec0170006079c00d84290071005e00d805f000603141108017018a017c001820504d604b400e8023040a00e413e824f00950076001805f040a0314135801b044224dc214812d00be081400e805f0c7253540e6800d0041008e214801a80430aec01c401d809200e40268c79039a180415d401b80be000c0dc8022802f0a1c31c848f002e008490180a300a1000e008801b00be1754007825704ce484c05885cd0006015405d400380c2017c00d80032426003c12b804f240606dc350802c8007004400782570036000c02f8267242602c402c401b8022006c21482b300c2003c12a801d29e6480c9cd805b0d422b4c5028dcd00de011c017401d8032007400c806100be00a414d803c8053006c03084290566000cab9805700524a545fa803f140900a600d8429003200a402f40578032) (q (ReplayFast.packedGroup 3 0x5143ee400f800200244f3800f2bbe36d2007c001001e2abc00393391b6236e40008b51083204f2007c0010012279c00b800700262f3c10c868f1b62010c0078015002e0004003800913ce004cada8bce80270004557800d001633545a880130382003a009c00119aa2d44557800d001622443be880501ea001c1678012802f000400489e7002e087c0084017802200046a6800913ce1a3ca288db1001e005404a8017006a2f3a00bc001001a002c66a959716a10056000800d0016335403b8002801b000400489e7000e142400a8b51001a2f3c0ee95df155e005c4d18778802f00049218b50802b00046d880010012) (ReplayFast.packedGroup 1 0x60044ae48001004d000e000800913ce003c0018bcf1b6a14440028db880070004006800b19aa2d440ee800f0012279c00385110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30779 : (runProg 6 (evenMask 217) (s30779,get4 s30779 0) p30779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s30779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R Z6972 u92 92),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z4895 u48 48) u60 60),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5324 u60 60),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u113 Z2507 113),(R Z5990 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z173,(R Z4120 u63 63),Z7242,Z173⟩,⟨(R Z988 u87 87),(R Z4988 u60 60),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1890,(R (R Z5468 u32 32) u48 48),Z1890,Z1890⟩,⟨Z2770,(R Z6244 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z333,(R Z4554 u32 32),Z7405,Z333⟩,⟨Z1133,(R (R Z5088 u78 78) u87 87),Z1133,Z1133⟩,⟨Z2076,Z5599,Z2076,Z2076⟩,⟨(R u107 Z3041 107),Z6440,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z489,(R Z4783 u63 63),(R Z7624 u116 116),Z489⟩,⟨Z1316,Z5202,Z1316,Z1316⟩,⟨(R u107 Z2272 107),(R Z5729 u60 60),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3467,(R Z6765 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7028 u116 116),(R u65 Z30 65)⟩,⟨Z822,(R (R Z4920 u63 63) u78 78),Z822,Z822⟩,⟨(R u95 (R Z1623 u87 87) 95),(R Z5349 u60 60),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u49 Z2523 49),Z6058,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z4224,(R (R Z7298 u16 16) u30 30),Z191⟩,⟨Z1004,(R Z5009 u60 60),Z1004,Z1004⟩,⟨Z1964,(R Z5496 u60 60),Z1964,Z1964⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6284 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z363,Z4628,Z7440,Z363⟩,⟨Z1151,(R Z5116 u78 78),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5624 u63 63),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3150 109),(R Z6514 u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4807,Z7670,(R u107 Z545 107)⟩,⟨Z1353,(R Z5237 u32 32),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z5762 u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3522,(R Z6824 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7141 u30 30),(R u65 Z63 65)⟩,⟨Z883,Z4940,Z883,Z883⟩,⟨Z1768,(R (R Z5381 u32 32) u63 63),Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z6118,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,(R Z4380 u87 87),(R (R Z7327 u16 16) u116 116),Z247⟩,⟨Z1042,(R Z5035 u63 63),Z1042,Z1042⟩,⟨Z1989,(R (R Z5532 u32 32) u87 87),Z1989,Z1989⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6330 u116 116),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z386,Z4734,Z7506,Z386⟩,⟨(R u56 Z1208 56),(R (R Z5143 u48 48) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2204,(R Z5662 u63 63),Z2204,Z2204⟩,⟨Z3325,(R (R Z6584 u30 30) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u16 16),(R Z4833 u48 48),(R (R (R Z7736 u30 30) u92 92) u116 116),(R Z590 u16 16)⟩,⟨(R u95 Z1403 95),(R Z5265 u60 60),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5795 u63 63),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3566,Z6903,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4010 u32 32),(R Z7192 u92 92),(R u65 Z117 65)⟩,⟨Z931,Z4960,Z931,Z931⟩,⟨Z1841,(R Z5423 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2708 113),Z6178,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4458 u60 60),(R (R Z7363 u16 16) u30 30),(R Z294 u78 78)⟩,⟨Z1102,(R Z5065 u78 78),Z1102,Z1102⟩,⟨Z2032,(R Z5560 u87 87),Z2032,Z2032⟩,⟨Z2986,(R Z6382 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z405,(R Z4755 u78 78),Z7567,Z405⟩,⟨Z1267,(R (R Z5171 u63 63) u78 78),Z1267,Z1267⟩,⟨(R u107 Z2232 107),(R Z5693 u48 48),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3418,(R Z6676 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u45 Z634 45),(R Z4861 u32 32),Z7819,(R u45 Z634 45)⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z5295 u60 60),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨Z2479,(R Z5840 u60 60),Z2479,Z2479⟩,⟨Z3633,(R Z6930 u16 16),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R Z6983 u30 30),(R u1 Z18 1)⟩,⟨(R u95 Z753 95),(R Z4905 u78 78),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1601 95),(R Z5329 u87 87),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u113 Z2511 113),Z6006,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z177,(R (R Z4152 u32 32) u78 78),(R Z7254 u92 92),Z177⟩,⟨Z992,Z4993,Z992,Z992⟩,⟨(R u109 Z1930 109),(R Z5476 u48 48),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u120 120),(R (R Z6254 u16 16) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4562 u32 32),(R Z7413 u92 92),(R Z347 u87 87)⟩,⟨Z1137,(R (R Z5099 u60 60) u78 78),Z1137,Z1137⟩,⟨Z2084,(R Z5603 u48 48),Z2084,Z2084⟩,⟨Z3047,(R Z6457 u30 30),Z3047,Z3047⟩⟩,⟨⟨Z505,Z4787,(R Z7638 u116 116),Z505⟩,⟨Z1323,(R Z5208 u87 87),Z1323,Z1323⟩,⟨(R u107 Z2276 107),(R Z5738 u48 48),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3493,(R (R Z6770 u16 16) u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7056 u16 16),Z35⟩,⟨(R Z826 u78 78),Z4925,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1659 95),Z5355,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u49 Z2528 49),(R Z6082 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4244 u60 60),(R Z7307 u16 16),(R u1 Z195 1)⟩,⟨Z1008,(R Z5014 u32 32),Z1008,Z1008⟩,⟨Z1969,(R (R Z5507 u60 60) u63 63),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6296,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z372,(R Z4656 u48 48),(R (R Z7448 u92 92) u116 116),Z372⟩,⟨Z1158,(R (R Z5124 u60 60) u78 78),Z1158,Z1158⟩,⟨Z2173,(R Z5631 u63 63),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z6533 u30 30) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4813 u87 87),Z7682,(R u107 Z557 107)⟩,⟨(R Z1357 u92 92),(R Z5246 u63 63),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5768 u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3533,(R Z6844 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7173 u16 16),(R u65 Z67 65)⟩,⟨Z906,Z4944,Z906,Z906⟩,⟨Z1779,(R Z5394 u60 60),Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z6126,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,(R (R Z4402 u48 48) u87 87),(R (R Z7333 u16 16) u92 92),Z262⟩,⟨Z1067,(R Z5042 u48 48),Z1067,Z1067⟩,⟨Z1993,(R (R Z5541 u63 63) u87 87),Z1993,Z1993⟩,⟨(R u49 Z2902 49),Z6338,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z390,Z4739,(R (R Z7522 u30 30) u92 92),Z390⟩,⟨(R Z1222 u32 32),(R (R Z5149 u32 32) u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2213 43),(R Z5666 u32 32),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3359,(R Z6589 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z596,(R Z4844 u48 48),(R (R Z7754 u92 92) u116 116),Z596⟩,⟨Z1416,(R Z5270 u32 32),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5804 u60 60),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3582,Z6910,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u60 60),Z7199,(R u65 Z130 65)⟩,⟨Z936,(R Z4967 u87 87),Z936,Z936⟩,⟨Z1858,(R (R Z5428 u60 60) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2718 113),(R Z6194 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4484,(R (R Z7367 u16 16) u30 30),(R Z298 u78 78)⟩,⟨Z1111,(R (R Z5072 u63 63) u78 78),Z1111,Z1111⟩,⟨Z2048,(R (R Z5571 u63 63) u87 87),Z2048,Z2048⟩,⟨(R Z2993 u126 126),Z6394,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4759 u78 78),Z7576,(R u65 Z440 65)⟩,⟨Z1279,(R (R Z5178 u48 48) u78 78),Z1279,Z1279⟩,⟨(R u107 Z2236 107),(R (R Z5701 u48 48) u63 63),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3436,Z6690,Z3436,Z3436⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4867 u32 32) u63 63),(R Z7844 u116 116),(R u109 Z660 109)⟩,⟨(R u95 Z1496 95),(R Z5302 u63 63),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R Z2485 u128 128),(R (R Z5854 u48 48) u60 60),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3652,(R Z6937 u30 30),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7002 u30 30),(R u65 Z22 65)⟩,⟨Z808,(R Z4910 u78 78),Z808,Z808⟩,⟨(R u95 Z1608 95),(R (R Z5335 u48 48) u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u113 Z2515 113),Z6032,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z183,(R (R Z4180 u60 60) u78 78),(R Z7263 u30 30),Z183⟩,⟨Z996,(R Z4999 u60 60),Z996,Z996⟩,⟨Z1943,(R Z5483 u48 48),Z1943,Z1943⟩,⟨Z2787,(R (R Z6260 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4572 u32 32) u48 48),(R Z7424 u92 92),(R Z351 u87 87)⟩,⟨Z1141,(R (R Z5104 u78 78) u87 87),Z1141,Z1141⟩,⟨Z2093,(R Z5609 u32 32),Z2093,Z2093⟩,⟨(R (R Z3102 u92 92) u116 116),(R Z6476 u116 116),(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨Z509,Z4792,(R (R Z7647 u92 92) u116 116),Z509⟩,⟨Z1339,(R Z5217 u48 48),Z1339,Z1339⟩,⟨(R u45 Z2300 45),(R (R Z5746 u48 48) u63 63),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3500,Z6794,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R Z7086 u30 30),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4929,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5367,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z6092,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4310 u63 63),(R (R Z7315 u16 16) u116 116),(R u65 Z225 65)⟩,⟨Z1021,(R (R Z5020 u32 32) u63 63),Z1021,Z1021⟩,⟨Z1975,(R (R Z5518 u60 60) u87 87),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6306,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4676 u48 48),(R (R Z7456 u30 30) u116 116),(R Z378 u16 16)⟩,⟨Z1167,(R Z5129 u78 78),Z1167,Z1167⟩,⟨Z2177,(R Z5640 u60 60),Z2177,Z2177⟩,⟨(R u95 Z3255 95),(R (R Z6550 u92 92) u116 116),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z568,(R Z4817 u87 87),(R Z7694 u92 92),Z568⟩,⟨Z1374,Z5252,Z1374,Z1374⟩,⟨(R u109 Z2323 109),(R (R Z5776 u32 32) u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3546,(R Z6852 u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R (R Z7178 u16 16) u92 92),(R u65 Z71 65)⟩,⟨Z921,(R Z4949 u60 60),Z921,Z921⟩,⟨(R u43 Z1789 43),(R Z5405 u60 60),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z6152 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z4426,(R Z7340 u16 16),Z270⟩,⟨(R Z1091 u87 87),(R (R Z5050 u48 48) u63 63),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2008,(R (R Z5545 u32 32) u87 87),Z2008,Z2008⟩,⟨(R u113 Z2928 113),Z6352,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z394,Z4743,(R Z7533 u30 30),Z394⟩,⟨Z1244,(R (R (R Z5154 u32 32) u60 60) u78 78),Z1244,Z1244⟩,⟨(R u43 Z2223 43),Z5672,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3388,Z6630,Z3388,Z3388⟩⟩,⟨⟨(R Z612 u92 92),Z4850,(R Z7779 u30 30),(R Z612 u92 92)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5276 u32 32) u63 63),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5820 u60 60),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3591,Z6914,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z4059,(R Z7218 u30 30),Z160⟩,⟨Z959,(R Z4973 u87 87),Z959,Z959⟩,⟨Z1876,Z5443,Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R Z6214 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,(R Z4504 u60 60),(R Z7384 u16 16),Z309⟩,⟨Z1124,(R Z5076 u78 78),Z1124,Z1124⟩,⟨Z2053,(R (R (R Z5578 u48 48) u60 60) u87 87),Z2053,Z2053⟩,⟨(R Z2997 u126 126),(R Z6410 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4765 u60 60) u78 78),(R (R Z7588 u30 30) u92 92),Z471⟩,⟨Z1304,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1304,Z1304⟩,⟨(R u107 Z2241 107),(R Z5710 u32 32),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3455,Z6714,Z3455,Z3455⟩⟩,⟨⟨Z676,Z4877,Z676,Z676⟩,⟨(R u95 Z1506 95),Z5314,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u49 Z2492 49),Z5903,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3658,Z6956,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R Z7006 u30 30),(R u65 Z26 65)⟩,⟨Z812,(R Z4914 u78 78),Z812,Z812⟩,⟨(R u95 Z1617 95),Z5343,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u113 Z2519 113),Z6048,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z4212,(R Z7294 u16 16),Z187⟩,⟨Z1000,Z5004,Z1000,Z1000⟩,⟨Z1955,(R Z5489 u48 48),Z1955,Z1955⟩,⟨Z2830,(R (R Z6274 u16 16) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z356,(R (R Z4588 u32 32) u63 63),Z7430,Z356⟩,⟨Z1145,(R (R Z5109 u78 78) u87 87),Z1145,Z1145⟩,⟨(R Z2101 u120 120),(R (R Z5614 u32 32) u60 60),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6494 u92 92),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4798 u63 63),(R (R Z7655 u30 30) u116 116),(R u43 Z519 43)⟩,⟨Z1343,(R (R Z5230 u48 48) u87 87),Z1343,Z1343⟩,⟨(R u45 Z2308 45),(R Z5755 u32 32),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3506,(R Z6809 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R Z7128 u30 30) u92 92),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4936 u63 63),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,(R Z5375 u32 32),Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z6110,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4368 u63 63),(R Z7321 u16 16),(R u65 Z232 65)⟩,⟨(R Z1038 u116 116),(R Z5026 u60 60),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1983,(R Z5526 u87 87),Z1983,Z1983⟩,⟨(R u56 Z2853 56),(R Z6314 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z382,(R (R Z4706 u48 48) u63 63),Z7476,Z382⟩,⟨Z1202,(R (R Z5138 u32 32) u78 78),Z1202,Z1202⟩,⟨Z2200,(R (R Z5651 u60 60) u63 63),Z2200,Z2200⟩,⟨Z3321,(R Z6562 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4825 u63 63) u87 87),(R Z7702 u30 30),(R Z586 u16 16)⟩,⟨(R Z1383 u31 31),(R Z5258 u32 32),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2327 109),(R (R (R Z5787 u32 32) u60 60) u63 63),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3555,Z6871,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3976,(R Z7186 u16 16),(R u1 Z99 1)⟩,⟨Z925,Z4955,Z925,Z925⟩,⟨(R u107 Z1827 107),(R Z5418 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z6160,Z2681,Z2681⟩⟩,⟨⟨Z283,(R Z4432 u32 32),(R (R (R Z7353 u16 16) u30 30) u92 92),Z283⟩,⟨Z1096,(R Z5060 u78 78),Z1096,Z1096⟩,⟨Z2021,(R Z5553 u87 87),Z2021,Z2021⟩,⟨(R u62 Z2965 62),(R Z6364 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z398,(R Z4748 u60 60),(R Z7537 u30 30),Z398⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5162 u60 60) u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2227 107),(R Z5686 u63 63),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3395,(R Z6654 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z616 u92 92),(R Z4856 u60 60),(R (R Z7787 u30 30) u116 116),(R Z616 u92 92)⟩,⟨Z1466,Z5286,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5827 u63 63),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3596,(R (R Z6923 u16 16) u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z165,Z4096,(R Z7229 u30 30),Z165⟩,⟨(R Z983 u87 87),Z4980,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1886 u116 116),Z5456,(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6236 u16 16),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z322,Z4528,(R Z7393 u16 16),Z322⟩,⟨Z1128,(R Z5081 u78 78),Z1128,Z1128⟩,⟨(R u56 Z2061 56),(R Z5593 u48 48),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3031 107),(R Z6430 u116 116),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z483,Z4772,(R (R Z7600 u30 30) u116 116),Z483⟩,⟨Z1309,Z5195,Z1309,Z1309⟩,⟨(R u43 Z2251 43),(R (R Z5716 u32 32) u63 63),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3462,(R Z6739 u30 30),Z3462,Z3462⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4888 u63 63),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1547,Z5318,Z1547,Z1547⟩,⟨(R u49 Z2500 49),Z5962,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3675,(R Z6962 u30 30),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R Z6973 u30 30),(R u1 Z8 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z4897 u48 48) u63 63),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5326 u63 63),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2508 113),(R Z5994 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,(R Z4124 u78 78),Z7246,Z174⟩,⟨Z989,(R Z4990 u63 63),Z989,Z989⟩,⟨(R u45 Z1892 45),(R (R Z5470 u32 32) u60 60),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2779,(R Z6246 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z335,(R Z4556 u32 32),(R Z7406 u116 116),Z335⟩,⟨Z1134,(R Z5091 u78 78),Z1134,Z1134⟩,⟨Z2077,Z5600,Z2077,Z2077⟩,⟨(R u107 Z3042 107),Z6442,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z499,Z4784,Z7628,Z499⟩,⟨Z1317,(R Z5203 u48 48),Z1317,Z1317⟩,⟨(R u107 Z2273 107),(R Z5731 u63 63),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3488,(R Z6766 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7032,(R u65 Z31 65)⟩,⟨Z823,Z4921,Z823,Z823⟩,⟨(R u95 (R Z1624 u87 87) 95),(R Z5351 u63 63),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u49 Z2524 49),(R Z6062 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z192,Z4228,(R (R Z7302 u16 16) u116 116),Z192⟩,⟨Z1005,(R Z5011 u63 63),Z1005,Z1005⟩,⟨Z1966,(R Z5498 u63 63),Z1966,Z1966⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6286 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z365,(R Z4640 u60 60),Z7442,Z365⟩,⟨Z1152,(R (R Z5117 u32 32) u78 78),Z1152,Z1152⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5626,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3151 109),Z6518,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4808 u48 48),(R Z7673 u116 116),(R u107 Z547 107)⟩,⟨(R Z1354 u92 92),Z5239,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5763 u32 32) u48 48),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3524,(R Z6830 u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7142 u30 30),(R u65 Z64 65)⟩,⟨Z894,Z4941,Z894,Z894⟩,⟨Z1774,(R Z5387 u60 60),Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,(R (R Z4382 u32 32) u87 87),(R Z7328 u16 16),Z249⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨Z1990,(R Z5536 u87 87),Z1990,Z1990⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6332 u116 116),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z387,Z4735,(R Z7507 u116 116),Z387⟩,⟨(R u56 Z1211 56),(R (R Z5145 u60 60) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2205,(R Z5663 u32 32),Z2205,Z2205⟩,⟨Z3326,(R Z6585 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R Z591 u16 16),(R Z4835 u60 60),(R (R Z7737 u30 30) u92 92),(R Z591 u16 16)⟩,⟨(R u95 Z1404 95),(R Z5267 u63 63),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u45 Z2336 45),(R Z5799 u60 60),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3569,Z6904,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u32 32),(R Z7193 u30 30),(R u65 Z118 65)⟩,⟨Z932,(R Z4961 u48 48),Z932,Z932⟩,⟨Z1849,(R Z5424 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z6182,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4468 u63 63),(R (R Z7364 u16 16) u30 30),(R Z295 u78 78)⟩,⟨Z1105,(R Z5067 u78 78),Z1105,Z1105⟩,⟨Z2043,(R (R Z5563 u60 60) u87 87),Z2043,Z2043⟩,⟨Z2987,(R Z6384 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),(R Z4756 u78 78),(R Z7568 u92 92),(R u1 Z414 1)⟩,⟨Z1275,(R Z5172 u78 78),Z1275,Z1275⟩,⟨(R u107 Z2233 107),(R Z5695 u60 60),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3432,(R Z6678 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u45 Z637 45),(R Z4862 u32 32),Z7827,(R u45 Z637 45)⟩,⟨(R u95 Z1493 95),(R Z5297 u63 63),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R Z2482 u128 128),(R Z5842 u63 63),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3637,Z6933,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z6988,(R u65 Z19 65)⟩,⟨(R u95 Z756 95),(R (R Z4907 u78 78) u87 87),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u95 Z1602 95),(R (R Z5330 u32 32) u87 87),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u113 Z2512 113),(R Z6010 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,(R Z4160 u78 78),(R Z7255 u92 92),Z178⟩,⟨Z993,Z4994,Z993,Z993⟩,⟨(R u109 Z1931 109),(R Z5478 u60 60),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6256 u16 16) u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z348,(R Z4564 u32 32),(R Z7414 u30 30),Z348⟩,⟨Z1138,(R (R Z5101 u63 63) u78 78),Z1138,Z1138⟩,⟨Z2086,(R Z5605 u60 60),Z2086,Z2086⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z6458 u30 30),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4788,Z7639,(R Z506 u78 78)⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨(R u107 Z2277 107),(R Z5740 u60 60),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3495,(R Z6775 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7059 u16 16) u30 30),(R u1 Z36 1)⟩,⟨(R Z827 u78 78),Z4926,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1665,Z5357,Z1665,Z1665⟩,⟨(R u49 Z2529 49),(R Z6084 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4252 u63 63),(R Z7308 u16 16),(R u1 Z200 1)⟩,⟨Z1009,(R Z5015 u32 32),Z1009,Z1009⟩,⟨Z1970,(R Z5510 u87 87),Z1970,Z1970⟩,⟨(R u56 Z2844 56),Z6298,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4664 u60 60),(R Z7449 u92 92),(R Z375 u16 16)⟩,⟨Z1160,(R (R Z5126 u63 63) u78 78),Z1160,Z1160⟩,⟨Z2174,(R Z5635 u60 60),Z2174,Z2174⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R Z6534 u30 30) u92 92),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4814 u87 87),Z7683,(R u107 Z558 107)⟩,⟨(R Z1359 u92 92),Z5247,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z5771 u32 32) u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3540,(R Z6849 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7175 u16 16),(R u65 Z68 65)⟩,⟨Z907,Z4945,Z907,Z907⟩,⟨Z1780,(R Z5396 u63 63),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z6130 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,(R (R Z4404 u48 48) u87 87),(R (R Z7334 u16 16) u30 30),Z263⟩,⟨Z1077,(R Z5044 u60 60),Z1077,Z1077⟩,⟨Z1994,(R (R Z5542 u32 32) u87 87),Z1994,Z1994⟩,⟨(R u49 Z2911 49),Z6340,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z391,Z4740,(R Z7525 u92 92),Z391⟩,⟨Z1238,(R (R Z5150 u32 32) u78 78),Z1238,Z1238⟩,⟨(R u43 Z2214 43),(R (R Z5667 u32 32) u48 48),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3375,(R Z6590 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z602,(R Z4846 u60 60),(R Z7776 u30 30),Z602⟩,⟨Z1421,(R Z5271 u32 32),Z1421,Z1421⟩,⟨(R u109 Z2356 109),(R Z5806 u63 63),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3583,Z6911,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z141,(R Z4048 u63 63),Z7200,Z141⟩,⟨Z941,(R Z4968 u87 87),Z941,Z941⟩,⟨Z1859,(R (R Z5430 u63 63) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6198 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4488,(R (R Z7368 u16 16) u30 30),(R Z299 u78 78)⟩,⟨Z1114,(R Z5073 u78 78),Z1114,Z1114⟩,⟨Z2049,(R (R Z5572 u48 48) u87 87),Z2049,Z2049⟩,⟨(R Z2994 u126 126),Z6402,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z455,(R Z4761 u78 78),(R Z7578 u92 92),Z455⟩,⟨Z1281,(R (R Z5180 u60 60) u78 78),Z1281,Z1281⟩,⟨(R u107 Z2238 107),(R (R Z5706 u60 60) u63 63),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3451,Z6692,Z3451,Z3451⟩⟩,⟨⟨(R u109 Z663 109),(R Z4871 u48 48),(R Z7846 u116 116),(R u109 Z663 109)⟩,⟨Z1497,(R (R Z5304 u48 48) u60 60),Z1497,Z1497⟩,⟨(R Z2486 u128 128),(R (R Z5856 u48 48) u63 63),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3653,Z6942,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7003 u30 30),(R u65 Z23 65)⟩,⟨Z809,(R (R Z4911 u32 32) u78 78),Z809,Z809⟩,⟨(R u95 Z1610 95),(R (R Z5337 u60 60) u87 87),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u113 Z2516 113),Z6034,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,(R (R Z4188 u63 63) u78 78),Z7279,Z184⟩,⟨Z997,(R Z5001 u63 63),Z997,Z997⟩,⟨Z1944,(R Z5485 u60 60),Z1944,Z1944⟩,⟨(R u56 Z2793 56),(R Z6266 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4578 u32 32) u60 60),(R Z7425 u30 30),(R Z352 u87 87)⟩,⟨Z1142,(R (R (R Z5105 u32 32) u78 78) u87 87),Z1142,Z1142⟩,⟨(R Z2098 u120 120),(R Z5610 u32 32),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),Z6478,(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4793,(R Z7648 u92 92),(R Z510 u78 78)⟩,⟨Z1340,(R Z5219 u60 60),Z1340,Z1340⟩,⟨(R u45 Z2301 45),(R (R Z5751 u60 60) u63 63),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3501,(R Z6796 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z7098 u30 30),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4931,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5368 u48 48),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z6094,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4340,(R Z7316 u16 16),(R u65 Z226 65)⟩,⟨Z1027,Z5021,Z1027,Z1027⟩,⟨Z1979,(R (R Z5520 u63 63) u87 87),Z1979,Z1979⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6310 u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4684 u60 60),(R Z7457 u30 30),(R Z379 u16 16)⟩,⟨(R Z1170 u31 31),(R (R Z5133 u48 48) u78 78),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2178,(R Z5642 u63 63),Z2178,Z2178⟩,⟨(R Z3258 u128 128),(R (R Z6552 u92 92) u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z573,(R Z4820 u87 87),(R Z7695 u92 92),Z573⟩,⟨Z1375,(R Z5253 u48 48),Z1375,Z1375⟩,⟨(R u109 Z2324 109),(R (R Z5778 u32 32) u63 63),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3547,(R Z6853 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R (R Z7179 u16 16) u30 30),Z88⟩,⟨Z922,(R Z4951 u63 63),Z922,Z922⟩,⟨(R u107 Z1815 107),(R (R Z5409 u48 48) u60 60),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2626 u116 116),Z6154,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z272,(R Z4429 u32 32),(R (R Z7343 u16 16) u92 92),Z272⟩,⟨Z1093,(R (R Z5055 u60 60) u63 63),Z1093,Z1093⟩,⟨Z2017,(R (R (R Z5546 u32 32) u48 48) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2934 113),Z6356,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z395,Z4744,(R (R Z7534 u30 30) u116 116),Z395⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5156 u32 32) u63 63) u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2224 43),(R Z5677 u60 60),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3392,(R Z6634 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z613,Z4851,(R (R Z7782 u30 30) u116 116),Z613⟩,⟨(R (R Z1436 u32 32) u60 60),Z5279,(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5822 u63 63),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3593,(R Z6917 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,(R Z4082 u32 32),Z7223,Z161⟩,⟨Z960,(R (R Z4974 u48 48) u87 87),Z960,Z960⟩,⟨Z1881,Z5448,Z1881,Z1881⟩,⟨Z2731,Z6218,Z2731,Z2731⟩⟩,⟨⟨Z310,(R Z4512 u63 63),(R (R Z7388 u16 16) u116 116),Z310⟩,⟨Z1125,(R Z5077 u78 78),Z1125,Z1125⟩,⟨(R u56 Z2055 56),(R (R (R Z5580 u48 48) u63 63) u87 87),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2998 u126 126),(R Z6414 u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4767 u63 63) u78 78),(R Z7593 u92 92),Z472⟩,⟨Z1305,(R (R (R Z5191 u60 60) u63 63) u78 78),Z1305,Z1305⟩,⟨Z2242,(R Z5711 u32 32),Z2242,Z2242⟩,⟨Z3456,(R Z6722 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4880 u60 60),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u95 Z1507 95),Z5315,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u49 Z2495 49),Z5943,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3671,Z6959,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7007 u30 30),(R u65 Z27 65)⟩,⟨Z813,(R Z4915 u78 78),Z813,Z813⟩,⟨(R u95 (R Z1619 u87 87) 95),Z5344,(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R u113 Z2520 113),Z6050,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z188,(R Z4214 u32 32),(R Z7295 u16 16),Z188⟩,⟨Z1001,Z5005,Z1001,Z1001⟩,⟨Z1956,(R Z5491 u60 60),Z1956,Z1956⟩,⟨(R Z2834 u120 120),(R (R Z6276 u16 16) u116 116),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z357,(R Z4612 u60 60),(R Z7434 u92 92),Z357⟩,⟨Z1146,(R (R (R Z5110 u48 48) u78 78) u87 87),Z1146,Z1146⟩,⟨Z2102,(R (R Z5616 u32 32) u63 63),Z2102,Z2102⟩,⟨(R u109 Z3143 109),(R Z6497 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4799 u87 87),(R Z7656 u30 30),(R u43 Z522 43)⟩,⟨Z1350,(R (R Z5232 u60 60) u87 87),Z1350,Z1350⟩,⟨(R u45 Z2309 45),(R (R Z5758 u32 32) u60 60),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3517,(R Z6819 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,(R Z7138 u30 30),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4937,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5376 u32 32),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6112,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4370 u87 87),(R (R Z7322 u16 16) u92 92),(R u65 Z237 65)⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z5028 u63 63),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1984,(R (R Z5527 u48 48) u87 87),Z1984,Z1984⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6316 u30 30),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z383,(R (R Z4708 u48 48) u63 63),(R Z7492 u30 30),Z383⟩,⟨Z1204,(R Z5139 u78 78),Z1204,Z1204⟩,⟨Z2201,(R Z5653 u32 32),Z2201,Z2201⟩,⟨Z3322,(R Z6574 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z587 u16 16),Z4827,(R Z7703 u30 30),(R Z587 u16 16)⟩,⟨(R Z1385 u31 31),Z5260,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2328 109),Z5790,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3557,(R Z6892 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u78 78),Z7189,(R u1 Z100 1)⟩,⟨Z926,Z4957,Z926,Z926⟩,⟨(R u107 Z1828 107),(R Z5419 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z6162,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z286,Z4440,(R (R (R Z7357 u16 16) u92 92) u116 116),Z286⟩,⟨Z1098,(R Z5061 u78 78),Z1098,Z1098⟩,⟨Z2025,(R (R Z5554 u48 48) u87 87),Z2025,Z2025⟩,⟨(R Z2970 u60 60),(R Z6366 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z399,(R Z4750 u63 63),Z7549,Z399⟩,⟨(R Z1253 u120 120),(R (R Z5164 u63 63) u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2228 107),Z5687,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3399,Z6664,Z3399,Z3399⟩⟩,⟨⟨(R Z617 u92 92),(R Z4858 u63 63),(R (R Z7788 u30 30) u116 116),(R Z617 u92 92)⟩,⟨Z1483,(R Z5289 u60 60),Z1483,Z1483⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5829 u48 48) u60 60),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3613,(R Z6925 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z166,Z4100,Z7234,Z166⟩,⟨(R Z984 u87 87),(R Z4981 u32 32),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1887 u116 116),Z5458,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6238 u16 16),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z326,(R Z4536 u48 48),Z7399,Z326⟩,⟨Z1130,(R (R Z5083 u48 48) u78 78),Z1130,Z1130⟩,⟨Z2062,(R Z5595 u60 60),Z2062,Z2062⟩,⟨(R u107 Z3033 107),Z6434,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z484,(R Z4774 u32 32),(R Z7601 u30 30),Z484⟩,⟨Z1310,Z5197,Z1310,Z1310⟩,⟨(R u107 Z2269 107),(R Z5722 u60 60),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3463,(R Z6755 u30 30),Z3463,Z3463⟩⟩,⟨⟨(R Z696 u30 30),(R Z4889 u48 48),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1550,Z5319,Z1550,Z1550⟩,⟨(R u49 Z2502 49),Z5970,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3677,Z6967,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z6976,(R u1 Z9 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z4902 u60 60) u63 63),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5327 u87 87),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2509 113),(R Z5996 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z175,(R Z4138 u78 78),(R (R Z7248 u30 30) u92 92),Z175⟩,⟨Z990,Z4991,Z990,Z990⟩,⟨(R u109 Z1918 109),(R (R Z5472 u32 32) u63 63),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6250 u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z341,(R Z4558 u32 32),Z7411,Z341⟩,⟨Z1135,(R Z5094 u78 78),Z1135,Z1135⟩,⟨Z2079,Z5601,Z2079,Z2079⟩,⟨(R u107 Z3044 107),(R Z6454 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z500,(R Z4785 u87 87),(R Z7633 u92 92),Z500⟩,⟨Z1321,(R Z5205 u60 60),Z1321,Z1321⟩,⟨(R u107 Z2274 107),(R Z5735 u60 60),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3489,(R Z6767 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7037 u16 16),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),Z4922,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1653 95),Z5352,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u49 Z2525 49),(R Z6066 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z193,Z4232,(R Z7303 u16 16),Z193⟩,⟨Z1006,(R Z5012 u32 32),Z1006,Z1006⟩,⟨Z1967,(R (R Z5500 u48 48) u60 60),Z1967,Z1967⟩,⟨(R Z2839 u87 87),(R Z6287 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z366,(R Z4648 u63 63),(R (R Z7444 u30 30) u92 92),Z366⟩,⟨Z1154,(R Z5118 u78 78),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5627 u48 48),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3153 u126 126),Z6522,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4810 u60 60),(R Z7678 u116 116),(R u107 Z548 107)⟩,⟨(R Z1355 u92 92),(R Z5242 u48 48),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5765 u32 32) u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3527,(R (R Z6839 u30 30) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7155,(R u65 Z65 65)⟩,⟨Z904,(R Z4942 u32 32),Z904,Z904⟩,⟨Z1775,(R Z5389 u63 63),Z1775,Z1775⟩,⟨(R u49 Z2590 49),Z6122,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z258,(R Z4398 u87 87),(R Z7329 u16 16),Z258⟩,⟨Z1063,(R Z5039 u60 60),Z1063,Z1063⟩,⟨Z1991,(R (R Z5537 u48 48) u87 87),Z1991,Z1991⟩,⟨(R u56 Z2859 56),Z6334,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z388,Z4736,(R Z7512 u92 92),Z388⟩,⟨(R u56 Z1217 56),(R (R Z5147 u63 63) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2206,(R Z5664 u32 32),Z2206,Z2206⟩,⟨Z3351,(R Z6586 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z592,(R Z4837 u63 63),(R (R Z7738 u30 30) u92 92),Z592⟩,⟨(R Z1410 u92 92),(R Z5268 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5801 u63 63),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3574,Z6905,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,Z7196,(R u65 Z126 65)⟩,⟨Z933,(R Z4963 u60 60),Z933,Z933⟩,⟨Z1853,(R Z5425 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z6186,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,(R Z4474 u32 32),(R (R (R Z7365 u16 16) u30 30) u116 116),Z296⟩,⟨Z1107,(R (R Z5068 u48 48) u78 78),Z1107,Z1107⟩,⟨Z2044,(R (R Z5565 u63 63) u87 87),Z2044,Z2044⟩,⟨Z2988,Z6386,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),(R Z4757 u78 78),(R Z7569 u30 30),(R u65 Z434 65)⟩,⟨Z1276,(R (R Z5175 u60 60) u78 78),Z1276,Z1276⟩,⟨(R u107 Z2234 107),(R Z5697 u63 63),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3433,(R Z6680 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4863 u32 32) u48 48),Z7837,(R u109 Z657 109)⟩,⟨(R u95 Z1494 95),(R Z5298 u48 48),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨Z2483,(R (R Z5844 u48 48) u60 60),Z2483,Z2483⟩,⟨Z3639,Z6934,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R (R Z6992 u30 30) u92 92),(R u65 Z20 65)⟩,⟨(R u95 Z758 95),(R Z4908 u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 Z1604 95),(R Z5331 u87 87),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u113 Z2513 113),Z6020,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z179,(R Z4164 u78 78),(R (R Z7260 u30 30) u116 116),Z179⟩,⟨Z994,Z4996,Z994,Z994⟩,⟨(R u109 Z1936 109),(R Z5480 u63 63),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2785 u126 126),(R (R Z6257 u16 16) u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4568 u32 32),Z7419,(R Z349 u87 87)⟩,⟨Z1139,(R (R Z5102 u78 78) u87 87),Z1139,Z1139⟩,⟨Z2088,(R Z5607 u63 63),Z2088,Z2088⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),(R Z6460 u30 30),(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4790,(R (R Z7643 u30 30) u92 92),(R Z507 u78 78)⟩,⟨(R Z1330 u30 30),Z5214,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2278 107),(R Z5742 u63 63),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3496,(R Z6783 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7073 u30 30),(R u1 Z37 1)⟩,⟨Z828,(R Z4927 u32 32),Z828,Z828⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5358 u48 48),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),Z6086,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4266,(R (R Z7310 u16 16) u92 92),(R u1 Z206 1)⟩,⟨Z1016,(R (R Z5016 u32 32) u48 48),Z1016,Z1016⟩,⟨Z1972,(R (R Z5511 u32 32) u87 87),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6300,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z376,(R Z4672 u63 63),(R Z7451 u92 92),Z376⟩,⟨Z1161,(R Z5127 u78 78),Z1161,Z1161⟩,⟨Z2175,(R Z5637 u63 63),Z2175,Z2175⟩,⟨(R u95 Z3250 95),(R (R Z6536 u30 30) u92 92),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z559,(R Z4815 u87 87),(R (R Z7688 u30 30) u92 92),Z559⟩,⟨Z1360,(R Z5248 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R (R Z5773 u32 32) u63 63),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3543,(R Z6850 u30 30),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7176 u16 16),(R u65 Z69 65)⟩,⟨Z908,Z4946,Z908,Z908⟩,⟨Z1781,(R Z5398 u48 48),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z6134 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,(R (R Z4418 u63 63) u87 87),(R (R Z7338 u16 16) u116 116),Z267⟩,⟨(R Z1089 u87 87),(R Z5046 u63 63),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1995,(R (R Z5543 u32 32) u87 87),Z1995,Z1995⟩,⟨(R u113 Z2921 113),Z6342,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,(R Z4741 u32 32),(R (R Z7526 u92 92) u116 116),Z392⟩,⟨Z1239,(R (R Z5151 u32 32) u78 78),Z1239,Z1239⟩,⟨(R u43 Z2216 43),(R (R Z5669 u32 32) u60 60),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3378,(R Z6593 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z606,(R Z4848 u63 63),(R (R Z7777 u30 30) u116 116),Z606⟩,⟨Z1427,(R (R Z5272 u32 32) u48 48),Z1427,Z1427⟩,⟨(R u109 Z2357 109),(R (R Z5815 u60 60) u63 63),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3585,(R Z6912 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,(R Z4052 u78 78),(R Z7206 u30 30),Z158⟩,⟨Z957,(R (R Z4969 u32 32) u87 87),Z957,Z957⟩,⟨Z1862,(R Z5438 u48 48),Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z6206,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R Z4494 u48 48),(R Z7379 u16 16),Z300⟩,⟨(R Z1119 u30 30),(R (R Z5074 u78 78) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2050,(R (R Z5574 u60 60) u87 87),Z2050,Z2050⟩,⟨(R Z2995 u126 126),Z6404,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z459,(R Z4762 u78 78),(R Z7579 u30 30),Z459⟩,⟨Z1301,(R (R Z5182 u63 63) u78 78),Z1301,Z1301⟩,⟨(R u107 Z2239 107),(R Z5708 u32 32),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3452,Z6694,Z3452,Z3452⟩⟩,⟨⟨(R u109 Z664 109),(R Z4873 u60 60),Z7849,(R u109 Z664 109)⟩,⟨(R u95 Z1503 95),(R (R Z5306 u48 48) u63 63),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u49 Z2490 49),(R (R Z5861 u60 60) u63 63),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3654,Z6947,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7004 u30 30) u116 116),(R u65 Z24 65)⟩,⟨Z810,(R Z4912 u78 78),Z810,Z810⟩,⟨(R u95 Z1611 95),(R (R Z5339 u63 63) u87 87),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u113 Z2517 113),Z6044,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z4190,Z7287,Z185⟩,⟨Z998,(R Z5002 u32 32),Z998,Z998⟩,⟨Z1949,(R Z5487 u63 63),Z1949,Z1949⟩,⟨(R u56 Z2797 56),(R Z6270 u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z353,(R (R Z4580 u32 32) u60 60),Z7428,Z353⟩,⟨Z1143,(R (R Z5107 u78 78) u87 87),Z1143,Z1143⟩,⟨(R Z2099 u120 120),(R Z5611 u32 32),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),Z6484,(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4794 u48 48),(R Z7653 u30 30),(R Z511 u78 78)⟩,⟨Z1341,(R Z5221 u63 63),Z1341,Z1341⟩,⟨(R u45 Z2303 45),(R Z5753 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3503,(R Z6797 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R Z7109 u30 30),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4932 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5370 u60 60),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z6102,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4350 u48 48),(R Z7317 u16 16),(R u65 Z227 65)⟩,⟨(R Z1036 u92 92),Z5022,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1981,(R Z5521 u87 87),Z1981,Z1981⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6312 u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z380,(R Z4692 u63 63),(R Z7458 u30 30),Z380⟩,⟨(R Z1173 u31 31),(R (R Z5135 u60 60) u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2180,(R (R Z5644 u48 48) u60 60),Z2180,Z2180⟩,⟨Z3317,(R Z6554 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R Z4821 u48 48) u87 87),(R (R Z7700 u30 30) u116 116),Z579⟩,⟨(R Z1381 u31 31),(R Z5255 u60 60),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2325 109),(R (R (R Z5780 u32 32) u48 48) u60 60),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3548,(R Z6854 u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R (R Z7183 u16 16) u116 116),(R u1 Z89 1)⟩,⟨Z923,(R Z4952 u87 87),Z923,Z923⟩,⟨(R u107 Z1818 107),(R (R Z5411 u48 48) u63 63),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2647 56),Z6156,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z276,(R Z4430 u32 32),(R (R Z7344 u16 16) u30 30),Z276⟩,⟨(R Z1094 u87 87),(R Z5057 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2018,(R (R (R Z5548 u32 32) u60 60) u87 87),Z2018,Z2018⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨Z396,Z4745,(R Z7535 u30 30),Z396⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5159 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2225 43),(R Z5679 u63 63),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3393,Z6638,Z3393,Z3393⟩⟩,⟨⟨(R Z614 u92 92),Z4853,(R Z7783 u30 30),(R Z614 u92 92)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5282 u60 60),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5823 u48 48),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3594,(R Z6919 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z162,(R Z4084 u32 32),Z7227,Z162⟩,⟨Z970,(R (R Z4976 u60 60) u87 87),Z970,Z970⟩,⟨(R Z1884 u116 116),(R Z5449 u48 48),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2734,Z6222,Z2734,Z2734⟩⟩,⟨⟨Z320,(R Z4514 u32 32),(R (R Z7389 u16 16) u116 116),Z320⟩,⟨Z1126,(R Z5079 u78 78),Z1126,Z1126⟩,⟨Z2056,(R (R (R Z5585 u60 60) u63 63) u87 87),Z2056,Z2056⟩,⟨Z2999,Z6422,Z2999,Z2999⟩⟩,⟨⟨Z475,Z4768,(R Z7598 u30 30),Z475⟩,⟨Z1306,Z5193,Z1306,Z1306⟩,⟨(R u43 Z2244 43),(R (R Z5712 u32 32) u48 48),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3458,Z6728,Z3458,Z3458⟩⟩,⟨⟨(R Z693 u16 16),(R Z4882 u63 63),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1517,Z5316,Z1517,Z1517⟩,⟨(R u49 Z2496 49),Z5956,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3672,Z6960,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7018,(R u65 Z28 65)⟩,⟨Z820,(R (R Z4916 u48 48) u78 78),Z820,Z820⟩,⟨(R u95 (R Z1620 u87 87) 95),Z5346,(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R u113 Z2521 113),Z6052,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,(R Z4216 u32 32),(R Z7296 u16 16),Z189⟩,⟨Z1002,Z5006,Z1002,Z1002⟩,⟨Z1959,(R Z5493 u63 63),Z1959,Z1959⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6278 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z359,(R Z4620 u63 63),(R Z7435 u30 30),Z359⟩,⟨Z1147,(R (R (R Z5112 u60 60) u78 78) u87 87),Z1147,Z1147⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5620 u48 48),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3145 109),(R Z6498 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u43 Z531 43),Z4802,(R Z7657 u30 30),(R u43 Z531 43)⟩,⟨Z1351,(R (R Z5234 u63 63) u87 87),Z1351,Z1351⟩,⟨(R u45 Z2310 45),(R (R Z5760 u32 32) u63 63),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3519,(R Z6820 u30 30),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7139 u30 30),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4938 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z5377 u32 32) u48 48),Z1755,Z1755⟩,⟨(R Z2574 u116 116),Z6114,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4375 u87 87),(R (R Z7323 u16 16) u30 30),(R u65 Z239 65)⟩,⟨(R (R Z1040 u92 92) u116 116),Z5030,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1985,(R (R Z5529 u60 60) u87 87),Z1985,Z1985⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6326,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z384,(R (R Z4728 u60 60) u63 63),(R Z7502 u92 92),Z384⟩,⟨(R u56 Z1205 56),(R Z5140 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2202,(R Z5658 u48 48),Z2202,Z2202⟩,⟨Z3323,(R Z6578 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R Z588 u16 16),(R Z4828 u32 32),(R (R Z7734 u30 30) u92 92),(R Z588 u16 16)⟩,⟨(R u95 Z1397 95),Z5262,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2329,(R Z5791 u48 48),Z2329,Z2329⟩,⟨Z3559,Z6898,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,Z7190,(R u65 Z115 65)⟩,⟨Z927,Z4958,Z927,Z927⟩,⟨Z1833,(R Z5420 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z6170 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z289,(R Z4450 u48 48),(R (R Z7358 u16 16) u92 92),Z289⟩,⟨Z1099,(R Z5062 u78 78),Z1099,Z1099⟩,⟨Z2028,(R (R Z5556 u60 60) u87 87),Z2028,Z2028⟩,⟨Z2975,Z6374,Z2975,Z2975⟩⟩,⟨⟨Z400,(R Z4752 u78 78),(R Z7552 u116 116),Z400⟩,⟨Z1254,(R Z5166 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R Z5690 u60 60),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3415,Z6666,Z3415,Z3415⟩⟩,⟨⟨(R u45 Z622 45),(R Z4859 u32 32),(R Z7791 u30 30),(R u45 Z622 45)⟩,⟨Z1484,(R Z5291 u63 63),Z1484,Z1484⟩,⟨Z2472,(R (R Z5836 u60 60) u63 63),Z2472,Z2472⟩,⟨Z3620,(R Z6928 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z167,(R Z4104 u48 48),(R Z7238 u92 92),Z167⟩,⟨(R Z985 u87 87),Z4982,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1888 u116 116),(R Z5459 u48 48),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u56 Z2750 56),(R Z6240 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z328,(R Z4544 u60 60),(R Z7401 u92 92),Z328⟩,⟨Z1131,(R (R Z5085 u60 60) u78 78),Z1131,Z1131⟩,⟨(R u56 Z2065 56),(R Z5597 u63 63),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u107 Z3035 107),Z6436,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z485,Z4778,(R Z7602 u30 30),Z485⟩,⟨Z1311,Z5199,Z1311,Z1311⟩,⟨(R u107 Z2270 107),(R Z5724 u63 63),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3464,Z6757,Z3464,Z3464⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4891 u60 60),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1556,Z5321,Z1556,Z1556⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3679,Z6969,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z6978,(R u1 Z12 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4904 u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1599 95),(R Z5328 u87 87),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u113 Z2510 113),Z6002,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,(R (R Z4150 u32 32) u78 78),(R Z7251 u92 92),Z176⟩,⟨Z991,(R Z4992 u32 32),Z991,Z991⟩,⟨(R u109 Z1924 109),Z5475,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6252 u16 16),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z344,(R Z4560 u32 32),Z7412,Z344⟩,⟨Z1136,(R (R Z5097 u48 48) u78 78),Z1136,Z1136⟩,⟨Z2080,Z5602,Z2080,Z2080⟩,⟨(R u107 Z3045 107),(R Z6456 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z501,Z4786,(R Z7634 u30 30),Z501⟩,⟨Z1322,(R Z5207 u63 63),Z1322,Z1322⟩,⟨(R u107 Z2275 107),(R Z5737 u63 63),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3491,(R (R Z6769 u16 16) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7044 u30 30),(R u65 Z34 65)⟩,⟨(R Z825 u78 78),(R Z4923 u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1654 95),(R Z5353 u32 32),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u49 Z2526 49),Z6074,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,(R Z4236 u48 48),(R Z7305 u16 16),Z194⟩,⟨Z1007,(R Z5013 u32 32),Z1007,Z1007⟩,⟨Z1968,(R (R Z5502 u48 48) u63 63),Z1968,Z1968⟩,⟨(R u56 Z2841 56),Z6294,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z369,Z4652,(R Z7447 u92 92),Z369⟩,⟨Z1155,(R (R Z5122 u48 48) u78 78),Z1155,Z1155⟩,⟨Z2155,(R Z5629 u60 60),Z2155,Z2155⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6526,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4812 u63 63),(R Z7679 u116 116),(R u107 Z551 107)⟩,⟨(R Z1356 u92 92),(R Z5244 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5767 u32 32) u63 63),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3531,(R (R Z6843 u92 92) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7160,(R u65 Z66 65)⟩,⟨Z905,Z4943,Z905,Z905⟩,⟨Z1778,Z5391,Z1778,Z1778⟩,⟨(R u49 Z2591 49),Z6124,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,(R Z4400 u87 87),(R Z7330 u16 16),Z261⟩,⟨Z1065,(R Z5041 u63 63),Z1065,Z1065⟩,⟨Z1992,(R (R Z5539 u60 60) u87 87),Z1992,Z1992⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6336,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z389,(R Z4737 u87 87),(R Z7513 u30 30),Z389⟩,⟨(R u56 Z1220 56),(R (R Z5148 u32 32) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2212 43),(R Z5665 u32 32),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3357,(R Z6588 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z593,Z4843,(R (R Z7739 u30 30) u92 92),Z593⟩,⟨Z1415,(R Z5269 u32 32),Z1415,Z1415⟩,⟨(R u45 Z2338 45),(R Z5802 u48 48),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3575,(R Z6908 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u48 48),Z7198,(R u65 Z128 65)⟩,⟨Z934,(R Z4965 u63 63),Z934,Z934⟩,⟨Z1856,(R (R Z5426 u48 48) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6190,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4476 u32 32),(R (R Z7366 u16 16) u30 30),(R Z297 u78 78)⟩,⟨Z1108,(R (R Z5070 u60 60) u78 78),Z1108,Z1108⟩,⟨Z2046,(R (R Z5569 u60 60) u87 87),Z2046,Z2046⟩,⟨Z2992,Z6390,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4758 u32 32) u78 78),Z7574,(R u65 Z437 65)⟩,⟨Z1278,(R (R Z5177 u63 63) u78 78),Z1278,Z1278⟩,⟨(R u107 Z2235 107),(R (R Z5699 u48 48) u60 60),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3434,(R Z6682 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4865 u32 32) u60 60),(R Z7843 u116 116),(R u109 Z659 109)⟩,⟨(R u95 Z1495 95),(R Z5300 u60 60),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R Z2484 u128 128),(R (R Z5851 u60 60) u63 63),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3641,(R Z6936 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R Z6997 u92 92),(R u65 Z21 65)⟩,⟨Z772,(R Z4909 u78 78),Z772,Z772⟩,⟨(R u95 Z1605 95),(R Z5333 u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u113 Z2514 113),Z6022,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,(R (R Z4172 u48 48) u78 78),(R Z7261 u30 30),Z181⟩,⟨Z995,(R Z4997 u48 48),Z995,Z995⟩,⟨Z1939,Z5482,Z1939,Z1939⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6258 u16 16) u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4570 u32 32) u48 48),Z7423,(R Z350 u87 87)⟩,⟨Z1140,(R (R Z5103 u78 78) u87 87),Z1140,Z1140⟩,⟨Z2090,(R Z5608 u32 32),Z2090,Z2090⟩,⟨(R (R Z3101 u92 92) u128 128),Z6466,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4791,(R Z7646 u92 92),(R Z508 u78 78)⟩,⟨Z1338,Z5216,Z1338,Z1338⟩,⟨(R u45 Z2299 45),(R (R Z5744 u48 48) u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3498,(R Z6784 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7083,(R u1 Z38 1)⟩,⟨(R Z829 u78 78),Z4928,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5365,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z6088,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4270,(R (R Z7311 u16 16) u30 30),(R u65 Z221 65)⟩,⟨Z1018,(R (R Z5018 u32 32) u60 60),Z1018,Z1018⟩,⟨Z1973,(R (R Z5516 u48 48) u87 87),Z1973,Z1973⟩,⟨(R u56 Z2847 56),Z6304,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4674 u48 48),(R Z7455 u30 30),(R Z377 u16 16)⟩,⟨Z1164,(R (R Z5128 u32 32) u78 78),Z1164,Z1164⟩,⟨Z2176,(R Z5638 u48 48),Z2176,Z2176⟩,⟨(R u95 Z3252 95),(R Z6542 u92 92),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z565,(R (R Z4816 u32 32) u87 87),(R Z7691 u92 92),Z565⟩,⟨Z1362,Z5250,Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R (R Z5774 u32 32) u48 48),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3545,(R (R Z6851 u30 30) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7177 u16 16),(R u65 Z70 65)⟩,⟨Z920,(R Z4947 u48 48),Z920,Z920⟩,⟨Z1782,(R Z5403 u48 48),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6150 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z268,(R (R Z4420 u63 63) u87 87),(R Z7339 u16 16),Z268⟩,⟨(R Z1090 u87 87),(R (R Z5048 u48 48) u60 60),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1996,(R (R Z5544 u32 32) u87 87),Z1996,Z1996⟩,⟨(R u113 Z2924 113),Z6350,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z393,Z4742,(R Z7527 u92 92),Z393⟩,⟨Z1241,(R (R (R Z5152 u32 32) u48 48) u78 78),Z1241,Z1241⟩,⟨(R u43 Z2219 43),(R (R Z5671 u32 32) u63 63),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3382,(R Z6594 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z4849 u32 32),(R Z7778 u30 30),Z609⟩,⟨(R Z1434 u32 32),(R (R Z5274 u32 32) u60 60),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2360 109),Z5817,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3589,Z6913,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z4056,Z7215,Z159⟩,⟨Z958,(R Z4970 u87 87),Z958,Z958⟩,⟨Z1863,(R Z5442 u63 63),Z1863,Z1863⟩,⟨(R u113 Z2725 113),Z6210,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z308,(R Z4496 u48 48),(R Z7381 u16 16),Z308⟩,⟨Z1122,(R Z5075 u78 78),Z1122,Z1122⟩,⟨(R u56 Z2052 56),(R (R Z5576 u63 63) u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2996,Z6406,Z2996,Z2996⟩⟩,⟨⟨Z469,(R (R Z4763 u48 48) u78 78),Z7584,Z469⟩,⟨Z1302,(R (R (R Z5184 u48 48) u60 60) u78 78),Z1302,Z1302⟩,⟨(R u107 Z2240 107),(R Z5709 u32 32),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3454,Z6702,Z3454,Z3454⟩⟩,⟨⟨(R Z665 u78 78),(R Z4875 u63 63),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u95 Z1504 95),(R (R Z5311 u60 60) u63 63),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u49 Z2491 49),(R (R (R Z5867 u48 48) u60 60) u63 63),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3656,(R Z6950 u30 30),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7005 u30 30),(R u65 Z25 65)⟩,⟨Z811,(R Z4913 u78 78),Z811,Z811⟩,⟨(R u95 Z1614 95),Z5341,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u113 Z2518 113),Z6046,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z4202,(R Z7293 u16 16),Z186⟩,⟨Z999,Z5003,Z999,Z999⟩,⟨Z1950,Z5488,Z1950,Z1950⟩,⟨Z2827,(R Z6272 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z354,(R (R Z4586 u32 32) u63 63),(R Z7429 u116 116),Z354⟩,⟨Z1144,(R (R Z5108 u78 78) u87 87),Z1144,Z1144⟩,⟨(R Z2100 u120 120),(R (R Z5612 u32 32) u48 48),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,Z6486,Z3105,Z3105⟩⟩,⟨⟨Z512,(R Z4796 u60 60),(R Z7654 u30 30),Z512⟩,⟨Z1342,(R (R Z5225 u32 32) u87 87),Z1342,Z1342⟩,⟨(R u45 Z2306 45),(R Z5754 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3505,(R Z6801 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7119 u30 30),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4934 u60 60),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,(R Z5374 u32 32),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z6106 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4352 u48 48),(R Z7320 u16 16),(R u65 Z231 65)⟩,⟨(R (R Z1037 u92 92) u116 116),Z5023,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1982,(R (R Z5522 u32 32) u87 87),Z1982,Z1982⟩,⟨(R u56 Z2852 56),(R Z6313 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z381,(R (R Z4700 u48 48) u60 60),(R Z7459 u30 30),Z381⟩,⟨Z1201,(R (R Z5137 u63 63) u78 78),Z1201,Z1201⟩,⟨Z2197,(R (R Z5646 u48 48) u63 63),Z2197,Z2197⟩,⟨Z3319,(R Z6558 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z581,(R (R Z4823 u60 60) u87 87),(R Z7701 u30 30),Z581⟩,⟨(R Z1382 u31 31),(R Z5257 u63 63),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2326 109),(R (R (R Z5782 u32 32) u48 48) u63 63),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3553,Z6866,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R Z7184 u16 16),(R u1 Z91 1)⟩,⟨Z924,Z4954,Z924,Z924⟩,⟨(R u107 Z1819 107),(R (R Z5416 u60 60) u63 63),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2652 u60 60),Z6158,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z277,(R Z4431 u32 32),(R Z7349 u16 16),Z277⟩,⟨Z1095,(R (R Z5059 u78 78) u87 87),Z1095,Z1095⟩,⟨Z2020,(R (R (R Z5550 u32 32) u63 63) u87 87),Z2020,Z2020⟩,⟨(R u62 Z2963 62),(R Z6362 u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z397,(R Z4746 u48 48),(R Z7536 u30 30),Z397⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5160 u48 48) u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2226 107),(R Z5684 u60 60),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3394,Z6642,Z3394,Z3394⟩⟩,⟨⟨(R Z615 u92 92),(R Z4854 u48 48),(R Z7784 u30 30),(R Z615 u92 92)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5284 u63 63),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5825 u60 60),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3595,(R Z6920 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,Z4092,(R Z7228 u92 92),Z164⟩,⟨Z982,(R (R Z4978 u63 63) u87 87),Z982,Z982⟩,⟨Z1885,(R Z5451 u60 60),Z1885,Z1885⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6226,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z321,(R Z4516 u32 32),(R Z7392 u16 16),Z321⟩,⟨Z1127,(R Z5080 u78 78),Z1127,Z1127⟩,⟨(R u56 Z2059 56),(R Z5588 u32 32),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3028 107),Z6426,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z478,(R Z4770 u87 87),(R Z7599 u30 30),Z478⟩,⟨Z1307,(R Z5194 u87 87),Z1307,Z1307⟩,⟨(R u43 Z2246 43),(R (R Z5714 u32 32) u60 60),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3460,Z6736,Z3460,Z3460⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4886 u60 60),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1546,(R Z5317 u32 32),Z1546,Z1546⟩,⟨(R u49 Z2499 49),Z5958,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3674,(R Z6961 u92 92),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7023,(R u65 Z29 65)⟩,⟨Z821,(R (R Z4918 u60 60) u78 78),Z821,Z821⟩,⟨(R u95 (R Z1622 u87 87) 95),(R Z5347 u48 48),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨Z2522,Z6054,Z2522,Z2522⟩⟩,⟨⟨Z190,Z4220,(R (R Z7297 u16 16) u92 92),Z190⟩,⟨Z1003,(R Z5007 u48 48),Z1003,Z1003⟩,⟨Z1962,(R Z5494 u48 48),Z1962,Z1962⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6282 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z360,Z4626,Z7438,Z360⟩,⟨Z1149,(R (R (R Z5114 u63 63) u78 78) u87 87),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5622 u60 60),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3147 109),Z6506,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4804,(R Z7658 u30 30),(R u107 Z542 107)⟩,⟨Z1352,Z5236,Z1352,Z1352⟩,⟨(R u45 Z2311 45),(R Z5761 u32 32),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3521,Z6823,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R (R Z7140 u30 30) u116 116),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4939,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R Z5379 u32 32) u60 60),Z1756,Z1756⟩,⟨Z2575,Z6116,Z2575,Z2575⟩⟩,⟨⟨Z244,(R Z4378 u87 87),(R Z7325 u16 16),Z244⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z5033 u60 60),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1988,(R (R Z5531 u63 63) u87 87),Z1988,Z1988⟩,⟨(R u56 Z2856 56),Z6328,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z385,(R Z4733 u78 78),(R Z7503 u30 30),Z385⟩,⟨Z1207,(R Z5142 u78 78),Z1207,Z1207⟩,⟨Z2203,(R Z5660 u60 60),Z2203,Z2203⟩,⟨Z3324,(R (R Z6582 u30 30) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z589,Z4832,(R (R Z7735 u30 30) u92 92),Z589⟩,⟨(R u95 Z1399 95),(R Z5263 u48 48),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u45 Z2334 45),(R Z5793 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3560,(R Z6901 u16 16),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,Z7191,(R u65 Z116 65)⟩,⟨Z930,Z4959,Z930,Z930⟩,⟨Z1837,(R Z5422 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2700 49),Z6174,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z292,(R Z4452 u48 48),(R (R Z7360 u16 16) u92 92),Z292⟩,⟨Z1101,(R (R Z5063 u32 32) u78 78),Z1101,Z1101⟩,⟨Z2029,(R (R Z5558 u63 63) u87 87),Z2029,Z2029⟩,⟨Z2976,Z6380,Z2976,Z2976⟩⟩,⟨⟨Z402,(R (R Z4754 u78 78) u87 87),Z7554,Z402⟩,⟨Z1255,(R (R Z5169 u60 60) u78 78),Z1255,Z1255⟩,⟨(R u107 Z2230 107),(R Z5692 u63 63),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3417,(R Z6674 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u45 Z628 45),(R Z4860 u32 32),(R Z7792 u30 30),(R u45 Z628 45)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5292,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨Z2476,(R Z5838 u48 48),Z2476,Z2476⟩,⟨Z3632,(R Z6929 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z172,(R Z4112 u60 60),(R Z7239 u30 30),Z172⟩,⟨Z986,(R Z4986 u48 48),Z986,Z986⟩,⟨(R Z1889 u116 116),(R Z5461 u60 60),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u62 Z2754 62),(R Z6242 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z330,(R Z4552 u63 63),(R Z7402 u30 30),Z330⟩,⟨Z1132,(R (R Z5087 u63 63) u78 78),Z1132,Z1132⟩,⟨(R u56 Z2068 56),(R Z5598 u32 32),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3037 107),Z6438,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z488,(R Z4781 u60 60),(R Z7603 u30 30),Z488⟩,⟨Z1315,Z5200,Z1315,Z1315⟩,⟨(R u107 Z2271 107),Z5726,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3465,Z6758,Z3465,Z3465⟩⟩,⟨⟨Z724,(R Z4893 u63 63),Z724,Z724⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z5322 u48 48),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u113 Z2506 113),Z5986,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,Z6971,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30779 ok30779)
