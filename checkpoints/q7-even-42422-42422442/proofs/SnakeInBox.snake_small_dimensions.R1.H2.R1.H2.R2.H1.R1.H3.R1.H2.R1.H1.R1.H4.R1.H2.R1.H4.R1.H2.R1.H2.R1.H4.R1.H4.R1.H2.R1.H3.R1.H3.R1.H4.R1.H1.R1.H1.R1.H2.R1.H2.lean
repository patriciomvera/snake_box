import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s38193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634747998) (lf 9445804925813288452156) (lf 57349)) (node (lf 6509813789) (lf 1135039055815114787) (lf 6509813789) (lf 6509813789)) (node (lf 68723570860077) (lf 950367282642059272) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 8560036924712169029644) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550758539) (lf 139648178307096) (lf 12550758539) (lf 12550758539)) (node (lf 13893181639) (lf 950363985986175012) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 6936723450620822208532) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 3244363) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731336846) (lf 8855446048566051340318) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028197556239) (lf 1044957721713770556) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 9002812838871671652388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058213) (lf 123157516910646) (lf 12685058213) (lf 12685058213)) (node (lf 1777863) (lf 7010510420318724866056) (lf 1777863) (lf 1777863)) (node (lf 16443416757) (lf 8560136020396645777450) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597575) (lf 70927023841377) (lf 1153055653616320592) (lf 1597575)) (node (lf 1466531) (lf 927820693310341136) (lf 1466531) (lf 1466531)) (node (lf 138551150198956) (lf 950362884863918092) (lf 138551150198956) (lf 138551150198956)) (node (lf 106390194929471084095537232) (lf 8781442889593360089100) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1138699) (lf 3457321) (lf 1138699) (lf 1138699)) (node (lf 3288703013) (lf 810742494416699420) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485861384) (lf 1004406082137194534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 9002812830075578630164) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175854093) (lf 3408215) (lf 26939175854093) (lf 26939175854093)) (node (lf 131953275011216) (lf 16912449576) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843434569) (lf 1098994320709419076) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 1071946878650286116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 13087408144) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503578646) (lf 116561655005256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 6936777487219280986120) (lf 6510288969) (lf 6510288969)) (node (lf 2023669) (lf 8560136023695180660784) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 131951059927056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833759) (lf 1004406080526581774) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 9445777877827245113356) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3277107) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 13825064988) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996939) (lf 950367284923760682) (lf 5167996939) (lf 5167996939)) (node (lf 16846282987) (lf 6272640672762163413028) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 3162467) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 112161729380396) (lf 102816619585683) (lf 102816619585683)) (node (lf 101553901350691461164236816) (lf 6124949611188743929864) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140753663541480) (lf 7010564480006927826982) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14563877013) (lf 10603749406) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 1044909887320621064) (lf 680011) (lf 680011)) (node (lf 8523833459) (lf 9003056039848619868208) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 86871619387416) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 950367283447365652) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 8781496933888400261134) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 3277117) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583345) (lf 837756396002148382) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 1153044111965552688) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788190295175299116) (lf 8560054952304818077732) (lf 13429788190295175299116) (lf 13429788190295175299116))) (node (node (lf 10403094675) (lf 3244399) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 112162266251316) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 1153012772662542374) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 4093878285) (lf 13691543628) (lf 4093878285) (lf 4093878285)) (node (lf 105015911276715) (lf 9372026966613175435342) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 6125057699778824273932) (lf 1728667) (lf 1728667)) (node (lf 8658067517) (lf 1153019369732309042) (lf 8658067517) (lf 8658067517))))) (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 1071961172301447230) (lf 90119)) (node (lf 1946361873) (lf 7822104113566684741648) (lf 1946361873) (lf 1946361873)) (node (lf 68723570810909) (lf 1044957718224109576) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232471756) (lf 7010528436916257636364) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 84122371432583) (lf 3490079) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 86864103194652) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 122606553006116) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 6936741465019331723284) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671497359) (lf 3359055) (lf 10671497359) (lf 10671497359)) (node (lf 62125695672361) (lf 900818886352863272) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929432590) (lf 1153037515701092412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 846766895268331556) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136283269) (lf 3359103) (lf 117110136283269) (lf 117110136283269)) (node (lf 16443154597) (lf 109963645616186) (lf 16443154597) (lf 16443154597)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 9445588743135569625130) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 94567664025616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148511) (lf 116007872626700) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564942040) (lf 7010609501709550452748) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5033517067) (lf 3260715) (lf 5033517067) (lf 5033517067)) (node (lf 33538124849165) (lf 954857684640038940) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906181) (lf 116009617457190) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 846758099175309332) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439150206995) (lf 954873077803057192) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434513) (lf 130856044576848) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161873) (lf 9003056033251550101540) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282159251) (lf 10201096216) (lf 12282159251) (lf 12282159251)) (node (lf 12282388631) (lf 139651399532616) (lf 12282388631) (lf 12282388631)) (node (lf 14564368585) (lf 9445534681248343408648) (lf 14564368585) (lf 14564368585)) (node (lf 17248985321) (lf 8560145030894435418160) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192706764834) (lf 7822320286348798918672) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 614467) (lf 1044951121556996110) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 738668409583337486) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3424565) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 16912449564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214411) (lf 1098994318964588586) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 7010510435711887654948) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 3211625) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273753084066) (lf 131952938975276) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990867) (lf 7231754255613330292744) (lf 1990867) (lf 1990867)) (node (lf 1153054011731804336) (lf 7231970444888118886438) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2080612379) (lf 113260637044776) (lf 2080612379) (lf 2080612379)) (node (lf 34638576115755) (lf 138553498501216) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 8781695088973470040072) (lf 1007643) (lf 1007643)) (node (lf 16980599027) (lf 846774591849726002) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 10134610055) (lf 10134610055)) (node (lf 10920940892388331913224) (lf 1134990677302902808) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8412670172896167502018) (lf 1098994317488193556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827461) (lf 6125057704176870785044) (lf 827461) (lf 827461))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040419495) (lf 7527046288075924013086) (lf 16040419495) (lf 16040419495)) (node (lf 112713566560397) (lf 1004407182454145074) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 6567833613938326896676) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764785684) (lf 131953475846196) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9002984002601856041108) (lf 6936714436824497684488) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 6567833617236861780010) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080595983) (lf 14228676692) (lf 2080595983) (lf 2080595983)) (node (lf 138001260109995) (lf 950337595827666952) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956932425629850) (lf 6936714439023520940044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719037) (lf 8560145037491505184828) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204578824383) (lf 9445831948510564352062) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 918813493921284112) (lf 1335331) (lf 1335331)) (node (lf 95509714816837451367415836) (lf 1153044109281198088) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 778271) (lf 8781415867995595816972) (lf 778271) (lf 778271))) (node (node (lf 110510650499205) (lf 3260709) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124898341) (lf 100059182333980) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874309) (lf 1098994318561935396) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 7010555462912068419604) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706443) (lf 3244369) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660481064) (lf 12482723880) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1071978770998050958) (lf 1044957721847988286) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9372026984762366017742) (lf 9445579732637779984420) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 123157785346106) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826967) (lf 7231889363602151653384) (lf 1826967) (lf 1826967)) (node (lf 2089207) (lf 9445777894319919530026) (lf 2089207) (lf 2089207)))) (node (node (node (lf 872488965) (lf 17249050865) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 8855247882485865283600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1432213954964701214) (lf 950349690858405902) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 876645) (lf 8781496932788888633356) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3211569) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 918833285130780700) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296258756) (lf 1098994318696153126) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992019110461640) (lf 8560145015501272629268) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140957193) (lf 3539291) (lf 1140957193) (lf 1140957193)) (node (lf 92487031319406406334308386) (lf 1008918473160097832) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62128917192781) (lf 1099005866588143720) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 6494019617145101828134) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253401) (lf 286748) (lf 1253401) (lf 1253401)) (node (lf 16577388711) (lf 131955086458956) (lf 16577388711) (lf 16577388711)) (node (lf 1843417) (lf 8560136001704948105224) (lf 1843417) (lf 1843417)) (node (lf 17248887001) (lf 882802289357127728) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 8265060158517142978576) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 950349691261059092) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 6494019603950962294798) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136398098442) (lf 3424567) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879669927) (lf 954875276826345500) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 950362887279837232) (lf 13893197963) (lf 13893197963)) (node (lf 7584129101) (lf 9002758795676143108132) (lf 7584129101) (lf 7584129101))) (node (node (lf 79724123619464) (lf 3178861) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 6936615357632695353352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 9002857875967457067046) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 13087703092) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 139654889193596) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 6493893502061884063756) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 9445579740334361378866) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3293461) (lf 13356032135) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 102264782405656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670172895966150788) (lf 950352990869733412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 6936714443421567451156) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 12819161231) (lf 109961766567966) (lf 12819161231) (lf 12819161231)) (node (lf 112713499443340) (lf 1098994319501459506) (lf 112713499443340) (lf 112713499443340)) (node (lf 13503584177088541573222) (lf 792723699739787300) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46731190542357) (lf 3277173) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170901) (lf 9298113875234985246772) (lf 12148170901) (lf 12148170901)) (node (lf 974937) (lf 8560027915313891016712) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 792726998274670634) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150619963546) (lf 950350789967396872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321693) (lf 8560027917512914272268) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 8560172059089269456956) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1335429) (lf 9445881518900173848766) (lf 1071984262045827152) (lf 1335429)) (node (lf 417827) (lf 1134986279256293392) (lf 417827) (lf 417827)) (node (lf 139100906021037) (lf 950350790235832332) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826975) (lf 6936768482219049484300) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 3211559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4094009387) (lf 123151745089564) (lf 4094009387) (lf 4094009387)) (node (lf 57729796874249) (lf 1153044111160246308) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 9445525680646158417940) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3473749) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 13825065000) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 1153044112905076798) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211025) (lf 9445588739837034741796) (lf 7584211025) (lf 7584211025))) (node (node (lf 3691192343) (lf 107212047613968) (lf 3691192343) (lf 3691192343)) (node (lf 34638307680295) (lf 9298113878533520130106) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 7231916385199915925512) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 9445534703238575964208) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 1157564759124345056) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 112159850332176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325179) (lf 792711605313208334) (lf 17114325179) (lf 17114325179)) (node (lf 942183) (lf 9445615748240659480588) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3326257) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 918836583665713180) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 950357389318963242) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8255299691) (lf 1044916484390387732) (lf 8255299691) (lf 8255299691))) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (node (lf 102816619602099) (lf 100067101294636) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750363153) (lf 1153055659186454644) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 792724799251415078) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268893333) (lf 123158389325852) (lf 10268893333) (lf 10268893333)) (node (lf 1499317) (lf 131955220676686) (lf 1499317) (lf 1499317)) (node (lf 1777817) (lf 855758701360300040) (lf 1777817) (lf 1777817)) (node (lf 1153056760913527000) (lf 1071953475720052784) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 9372026932528314974224) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 950357387842568212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 6936768483318561112078) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3506491) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819243175) (lf 1008922871206674460) (lf 12819243175) (lf 12819243175)) (node (lf 5167996997) (lf 950367285326413872) (lf 5167996997) (lf 5167996997)) (node (lf 8389435469) (lf 6936741473815424745508) (lf 8389435469) (lf 8389435469))) (node (node (lf 96766755176584) (lf 3309933) (lf 96766755176584) (lf 96766755176584)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 6936642379230459625480) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 9002866883166711824422) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 13087752250) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 8265069198701746569292) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056415) (lf 6272559594774731063308) (lf 2056415) (lf 2056415)) (node (lf 9372081034555501134010) (lf 9002866889763781591090) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 40133852274697) (lf 3473689) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 116558433779736) (lf 11611234443) (lf 11611234443)) (node (lf 4899528711) (lf 950357388916310052) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 8560027921910960783380) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067841052682) (lf 3375433) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 855780697633505422) (lf 123155906297886) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1695823) (lf 1004407183125233724) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 6936777502612443775012) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840614172431630340) (lf 3187075) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460787) (lf 109963377180726) (lf 134702859460787) (lf 134702859460787)) (node (lf 974919) (lf 6272640657369000624136) (lf 974919) (lf 974919)) (node (lf 16980549845) (lf 9445534699940041080874) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552427150) (lf 16912449603) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064504365) (lf 950357387037261832) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241755165) (lf 6272640659568023879692) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609204125884) (lf 1153024867290447932) (lf 1153060609204125884) (lf 1153060609204125884)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634616894) (lf 9445831947411052724284) (lf 90117)) (node (lf 2080579601) (lf 1135039055815114819) (lf 2080579601) (lf 2080579601)) (node (lf 68723570860061) (lf 116007604191240) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832804045) (lf 6494019602851450667020) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772115115) (lf 7822320290746845429784) (lf 15772115115) (lf 15772115115)) (node (lf 15503794375) (lf 1004407181514620964) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 7010510426915794632724) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3375437) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176328683662) (lf 9372026940224896368670) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465414) (lf 1071972722408276028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 9445534696641506197540) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 131953610063926) (lf 12685058197) (lf 12685058197)) (node (lf 2023641) (lf 7231871349203642138632) (lf 2023641) (lf 2023641)) (node (lf 139104664461525) (lf 8781496949281563050026) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1204363) (lf 70927023743073) (lf 9445831971600308535400) (lf 1204363)) (node (lf 1351717) (lf 954842291477217296) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 950363984375562252) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345474265) (lf 9002803818478277361676) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1006739467) (lf 3162411) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 819749693805658140) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 950363986120392742) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960348811304) (lf 9445534687845413175316) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 17046683688) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 1153037516237963332) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084202545) (lf 1098968476817162276) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893319) (lf 1008913528579162128) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503480342) (lf 123158724870216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288921) (lf 801715505831755784) (lf 6510288921) (lf 6510288921)) (node (lf 17249001705) (lf 8781496952580097933360) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 950363984509779982) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 9445831921022773657612) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3309875) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 14227767324) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181295691) (lf 116009885892650) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 6494001601647080685604) (lf 16040943819) (lf 16040943819))) (node (node (lf 5436219409) (lf 3228003) (lf 5436219409) (lf 5436219409)) (node (lf 133603213631667) (lf 113261241024556) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 6272523563778688778248) (lf 696403) (lf 696403)) (node (lf 1153054011731804336) (lf 8560090982201348735014) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14563877001) (lf 13087522846) (lf 14563877001) (lf 14563877001)) (node (lf 34638710399027) (lf 138552693194836) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007699) (lf 1071931485487497224) (lf 1007699) (lf 1007699)) (node (lf 8523833451) (lf 9445804919216218685488) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 10200875032) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 116008409497620) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 9445579720543152078862) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3309885) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468623) (lf 10603528222) (lf 16040468623) (lf 16040468623)) (node (lf 5436448781) (lf 846774592051052594) (lf 5436448781) (lf 5436448781)) (node (lf 13429788193593710182444) (lf 8781415881189735350308) (lf 13429788193593710182444) (lf 13429788193593710182444))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 113261777895476) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 6272631650169745866760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 8781695105466144456742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537050976269) (lf 13691805772) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911211163) (lf 9298240000213807661152) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 6272631652368769122316) (lf 2056395) (lf 2056395)) (node (lf 8389566525) (lf 9445831941913494585394) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 155655) (lf 141304358985919) (lf 1153025966802075710) (lf 155655)) (node (lf 6509797401) (lf 79167521783824) (lf 6509797401) (lf 6509797401)) (node (lf 68723570745373) (lf 1071972718918615048) (lf 68723570745373) (lf 68723570745373)) (node (lf 794719) (lf 7231889365801174908940) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3178789) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350187) (lf 774706000279355420) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503777927) (lf 1044951123033391140) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 9445498659048394145812) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 3408207) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672337) (lf 1008905279020367912) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405532684431) (lf 1153044112770859068) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 8560136017098110894116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810731505810817156) (lf 3383707) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16443154581) (lf 112162668904506) (lf 16443154581) (lf 16443154581)) (node (lf 1728663) (lf 9445480638052814864392) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 1044928579018293290) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 17249067249) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 7527046280379342618640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216705591) (lf 1044951121422778380) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668572) (lf 7231970430594467725324) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9597722763) (lf 3309867) (lf 9597722763) (lf 9597722763)) (node (lf 4094009381) (lf 1080958476085461020) (lf 4094009381) (lf 4094009381)) (node (lf 119310502109321) (lf 1044951123167608870) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145189) (lf 8560136008302017871892) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288473615) (lf 3391835) (lf 3288473615) (lf 3288473615)) (node (lf 32439284424723) (lf 1008916274136809512) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750395977) (lf 140751649374288) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161841) (lf 9445777891021384646692) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671546503) (lf 13087473688) (lf 10671546503) (lf 10671546503)) (node (lf 16577388723) (lf 113263388508236) (lf 16577388723) (lf 16577388723)) (node (lf 1777877) (lf 7010609499510527197192) (lf 1777877) (lf 1777877)) (node (lf 2105589) (lf 8781505959779352690736) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 8265042144118633463824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1614019) (lf 1071972719321268238) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 8560027918612425900046) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3506485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 17046683676) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15772262603) (lf 1153037514493132842) (lf 15772262603) (lf 15772262603)) (node (lf 1126030764498567338) (lf 747687703466000420) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 97316511015049) (lf 3228009) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 630578719991365640) (lf 1728659) (lf 1728659)) (node (lf 140753663492272) (lf 846767994779959334) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 3959660571) (lf 11544059948) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 139653010145376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608356753915930) (lf 9445804897225986129928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599019) (lf 8560136024794692288562) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 94568200896536) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 1153044110086504468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827429) (lf 6272631656766815633428) (lf 827429) (lf 827429))) (node (node (lf 918828891648401546) (lf 3547567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819193999) (lf 98966650126366) (lf 12819193999) (lf 12819193999)) (node (lf 121509793800333) (lf 950367285460631602) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 6936768495413189017636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 11363716799950764670996) (lf 138550545711156) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9003002017000365523092) (lf 7010501413119470108680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676543674628493180980) (lf 6936768498711723900970) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 4228112399) (lf 15033172003) (lf 4228112399) (lf 4228112399)) (node (lf 7010609527555859234970) (lf 950340894362599432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321749) (lf 7010501415318493364236) (lf 6510321749) (lf 6510321749)) (node (lf 141304224522429) (lf 9002866895261339729980) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 1153029265336959044) (lf 1106053)) (node (lf 303139) (lf 927820693310242832) (lf 303139) (lf 303139)) (node (lf 11658900734476825231388) (lf 950340894631034892) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1843423) (lf 9002776796880513089548) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3309861) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 102258474024988) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1153011673150939172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7231916391796985692180) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 3375445) (lf 10671480967) (lf 10671480967)) (node (lf 11216124826914660876304) (lf 1008908577555300392) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071978770998018190) (lf 1098994320306765886) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 7231979450987862016036) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 3506559) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 131953878499386) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 765686708812726280) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 9445831937515448074282) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 17249050849) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325111) (lf 1004392886386851854) (lf 12819325111) (lf 12819325111)) (node (lf 942181) (lf 9002857861673805905932) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3244337) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 837769590141796380) (lf 103915728511147) (lf 103915728511147)) (node (lf 972888033719779464) (lf 1153044111294464038) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 9002866873271107174420) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 3318163) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 98967589650476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 1153049062921994344) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084153393) (lf 6936741474914936373286) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1677893641) (lf 1335324) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418983) (lf 138552156323916) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272217) (lf 8781496930589865377800) (lf 15101272217) (lf 15101272217)) (node (lf 2105577) (lf 8560172052492199690288) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 8855355968876922372112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 950350790772703252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 6936741461720796839950) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3359035) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243179) (lf 1080976068271767580) (lf 12819243179) (lf 12819243179)) (node (lf 8634004080183119200394) (lf 1004406082808283184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389533773) (lf 9445480653445977653284) (lf 8389533773) (lf 8389533773))) (node (node (lf 792713258540826760) (lf 3195245) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661834789) (lf 8855355984270085161004) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 639585919246123016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 9445579733737291612198) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550660251) (lf 12215148598) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559979) (lf 8265060189303468556360) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 6936615359831718608908) (lf 2056413) (lf 2056413)) (node (lf 17114816699) (lf 7231979458684443410482) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7305658333200028598407) (lf 3375385) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 109961363914776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 1004396186398179364) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 7010501419716539875348) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583335) (lf 112160789856286) (lf 16040583335) (lf 16040583335)) (node (lf 120960038027404) (lf 1153037515030003762) (lf 120960038027404) (lf 120960038027404)) (node (lf 13503521126143666995278) (lf 8560081973902582349860) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46732801155093) (lf 3309941) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154611) (lf 9298167918430513791028) (lf 16443154611) (lf 16443154611)) (node (lf 680007) (lf 8781388844198808289288) (lf 680007) (lf 680007)) (node (lf 16443662517) (lf 8560081977201117233194) (lf 16443662517) (lf 16443662517))) (node (node (lf 999886538786652302) (lf 16107462768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224218816401005428890) (lf 1004393985495842824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 8781388846397831544844) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 9445615774628938547260) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 1099005860212703312) (lf 1138823)) (node (lf 1351843) (lf 711647908646338576) (lf 1351843) (lf 1351843)) (node (lf 139100905971885) (lf 950352989259120652) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3227943) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020251149) (lf 131948911853596) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877828) (lf 950352991003951142) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243881) (lf 6936777493816350752788) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 14227767336) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 116011630723140) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210993) (lf 882795692287361060) (lf 7584210993) (lf 7584210993))) (node (node (lf 3691241495) (lf 878288798419763216) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680279) (lf 9298167921729048674362) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288981) (lf 792708306576998408) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 7010609521500759752752) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049378) (lf 113259361976336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140200551866527) (lf 950357387439915022) (lf 140200551866527) (lf 140200551866527)) (node (lf 843843) (lf 1044912086343876620) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3162419) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 954865381221548060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044953874296242312) (lf 950362886877184042) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960523) (lf 1098959680724140052) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398541) (lf 3473761) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 102266124582956) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843385361) (lf 1153055659991761012) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 8560081975002093977638) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 138546787147804) (lf 10268893321) (lf 10268893321)) (node (lf 1499289) (lf 138552290541646) (lf 1499289) (lf 1499289)) (node (lf 761939) (lf 8560145008904202862600) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 1098975073886928944) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 83565568294936) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 950362885400789012) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 9445525677347623534606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3522875) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879637135) (lf 1135023662652096540) (lf 11879637135) (lf 11879637135)) (node (lf 42336231399437) (lf 96762593935408) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389238829) (lf 7010528450110397169700) (lf 8389238829) (lf 8389238829))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 102266661453876) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 7231790284410349322248) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 9445588740936546369574) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15944730714125) (lf 13423108168) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393267) (lf 8855446073854818779212) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826971) (lf 6493920523659648335884) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9445588747533616136242) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926016521) (lf 3375389) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 6912860231) (lf 846766895469658148) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593097067841052678) (lf 3408201) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176731369638) (lf 131951999451166) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523139599) (lf 950367286131720252) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203907735783) (lf 7010564478907416199204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 6494001586253917896712) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549813) (lf 7010609518202224869418) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504349) (lf 950362884595482632) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369885) (lf 6494001588452941152268) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 8781695117560772362300) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186097745982) (lf 9445615775728450175038) (lf 155653)) (node (lf 6509813785) (lf 1135039060579942512) (lf 6509813785) (lf 6509813785)) (node (lf 33538661785629) (lf 122604673957896) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353237) (lf 6567806579146423091212) (lf 16980353237) (lf 16980353237))) (node (node (lf 79791760605869320014209030) (lf 3359007) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633913990596238000266) (lf 7822338305145354944536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 950367284521107492) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7231871355800711905300) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 1450033) (lf 11543085096) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 1098994320172548156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 7010609514903689986084) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108257235077) (lf 3506557) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443220149) (lf 138550679928886) (lf 16443220149) (lf 16443220149)) (node (lf 1777815) (lf 747672310303211528) (lf 1777815) (lf 1777815)) (node (lf 139104664461493) (lf 9002857878166480322602) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335435) (lf 70926889525345) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 1008885487810969616) (lf 29140078370853) (lf 29140078370853)) (node (lf 138551150149804) (lf 1004407179904008204) (lf 138551150149804) (lf 138551150149804)) (node (lf 1153045214564942040) (lf 9445525676248111906828) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 2885787659) (lf 3195179) (lf 2885787659) (lf 2885787659)) (node (lf 4094042157) (lf 11543085084) (lf 4094042157) (lf 4094042157)) (node (lf 110514274869385) (lf 1004407181648838694) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960214593576) (lf 7010609506107596963860) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1140973577) (lf 3473751) (lf 1140973577) (lf 1140973577)) (node (lf 32439284441139) (lf 918844280247222312) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192783) (lf 127557509644368) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 1153011673150914596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282175639) (lf 10200834072) (lf 12282175639) (lf 12282175639)) (node (lf 12819292339) (lf 131954818023496) (lf 12819292339) (lf 12819292339)) (node (lf 5973286937) (lf 8560090965708674318344) (lf 5973286937) (lf 5973286937)) (node (lf 2105591) (lf 9002857881465015205936) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 139647641436176) (lf 56628540153895) (lf 56628540153895)) (node (lf 1144019321196298398) (lf 950367283044712462) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990885) (lf 6272631653468280750094) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3375413) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 15033171996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214667) (lf 1044951123436044330) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 6567788577942053109796) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429028706310520840) (lf 3309923) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133603213598867) (lf 116559775957036) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 6493884492663606050824) (lf 1745107) (lf 1745107)) (node (lf 132507124957360) (lf 9445534697741017825318) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 972861642219094152) (lf 1008913529518686238) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 139652204838996) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 1098953083654373384) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 9445831940813982957616) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208302727) (lf 3293455) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 954846689523728408) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 1044951121959649300) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1044913185855504398) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 3326269) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819194023) (lf 1008893184392364062) (lf 12819194023) (lf 12819194023)) (node (lf 5167947789) (lf 950362887414054962) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 9002776810074652622884) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 6493992579054663139336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64328208916533) (lf 9003056034351061729318) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 85837127663780156267462668) (lf 13826023502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001528610987) (lf 950336496316022792) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 6493992581253686394892) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658288700) (lf 7231979464182001549372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155659) (lf 141304358953199) (lf 8781695118660283990078) (lf 155659)) (node (lf 6509797393) (lf 9663905808) (lf 6509797393) (lf 6509797393)) (node (lf 11658617006051033448476) (lf 1098994316682887176) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 778319) (lf 765688907835981836) (lf 778319) (lf 778319))) (node (node (lf 110511187370119) (lf 3195173) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 10603446300) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 1044957720103157796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 6567833605142233874452) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892722831) (lf 3457359) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 12214255656) (lf 62125695639569) (lf 62125695639569)) (node (lf 1071978770998051014) (lf 104459175329854) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718439) (lf 8781496945983028166692) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 3408255) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 113262180548666) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827015) (lf 6494019600652427411464) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 1071950177185169450) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 17249067233) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 98965710602256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 1098994316951322636) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589668568) (lf 846753701128798220) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 10403029131) (lf 3326251) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 1144008871808172060) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 1044957720237375526) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 9002857866071852417044) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3440987) (lf 5435957263) (lf 5435957263)) (node (lf 63225878470707) (lf 1135017065582231592) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843418185) (lf 140752454680656) (lf 62127843418185) (lf 62127843418185)) (node (lf 8657969233) (lf 9445804912619148918820) (lf 8657969233) (lf 8657969233))) (node (node (lf 12282224791) (lf 107212987154460) (lf 12282224791) (lf 12282224791)) (node (lf 12819292327) (lf 116561923440716) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 7231970428395444469768) (lf 14564368537) (lf 14564368537)) (node (lf 2007273) (lf 9002866888664269963312) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 8855337954478412857360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 1098994317085540366) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 9445471634152094990350) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 918844280247222300) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 1153044111562899498) (lf 13758980235) (lf 13758980235)) (node (lf 8389484621) (lf 8560036937906308562980) (lf 8389484621) (lf 8389484621))) (node (node (lf 97316510998665) (lf 3309929) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 139649520484396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 8559919828922833928200) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 8560136018197622521894) (lf 1990771) (lf 1990771))) (node (node (lf 3959676955) (lf 13087637548) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827037) (lf 9445831918823750402056) (lf 1827037) (lf 1827037)) (node (lf 16980598971) (lf 8781496953679609561138) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 13355835527) (lf 13355835527)) (node (lf 10994520700901422022666) (lf 98966247473176) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412634141899923931268) (lf 950350791846445092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 6493992585651732906004) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583339) (lf 100066161770526) (lf 16040583339) (lf 16040583339)) (node (lf 120960038027460) (lf 116010422763570) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826438324303) (lf 7010555471708161441828) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801122323) (lf 3178869) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058227) (lf 139650057355316) (lf 12685058227) (lf 12685058227)) (node (lf 729171) (lf 7231862342004387381256) (lf 729171) (lf 729171)) (node (lf 13724936101521842143284) (lf 7010555475006696325162) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 86441664369572064459407374) (lf 15033720928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 950349690455752712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 7231862344203410636812) (lf 6510321741) (lf 6510321741)) (node (lf 139104664395965) (lf 9445588753031174275132) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138821) (lf 9445881521099733975230) (lf 9445777908613570691140) (lf 1138821)) (node (lf 319523) (lf 1008885487810871312) (lf 319523) (lf 319523)) (node (lf 103916399665325) (lf 950349690724188172) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827023) (lf 9445498654650347634700) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3326245) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251173) (lf 327708) (lf 3020251173) (lf 3020251173)) (node (lf 57729259970569) (lf 1153037514090479652) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 792714903646765076) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3391829) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660481040) (lf 13422362664) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8781650092016033906830) (lf 1099000917376532542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 8560145024297365651492) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087250813060) (lf 1335363) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 138550948364346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1630359) (lf 8560054936911655288840) (lf 1630359) (lf 1630359)) (node (lf 2023607) (lf 6936777509209513541680) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630585349) (lf 141304224686305) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 102264245534736) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309471) (lf 950350790370050062) (lf 105015911309471) (lf 105015911309471)) (node (lf 827459) (lf 9445579719443640451084) (lf 827459) (lf 827459))) (node (node (lf 11476885643) (lf 3260721) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 12214255644) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044945627757707400) (lf 950356289807319082) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 909419) (lf 9445588731040941719572) (lf 909419) (lf 909419))) (node (node (lf 44531361882121) (lf 3375457) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 7527082324569524437036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 1099009165123027054) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 8560054953404329705510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573011789929414664) (lf 548892) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777865) (lf 9002857859474782650376) (lf 1777865) (lf 1777865)) (node (lf 2105561) (lf 9445615768031868780592) (lf 2105561) (lf 2105561)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 8855446040869469945872) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 950352989795991572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 765690007347609614) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136398098436) (lf 3391803) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879669903) (lf 1135019264605519900) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 950363986791481392) (lf 1679437) (lf 1679437)) (node (lf 8389533741) (lf 6494019616045590200356) (lf 8389533741) (lf 8389533741))) (node (node (lf 96766755192972) (lf 3244397) (lf 96766755192972) (lf 96766755192972)) (node (lf 33538661834773) (lf 9371864818334892130348) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 6051198663690790535176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 7231979452087373643814) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 13087719478) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 8855355999663247949896) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810587) (lf 6051198665889813790732) (lf 1810587) (lf 1810587)) (node (lf 16846315707) (lf 855781791104483378) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (node (lf 10994736881380117200906) (lf 112160387203096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 950356289404665892) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 7231862348601457147924) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961376916589078724614) (lf 3293509) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 113260301500446) (lf 16040386703) (lf 16040386703)) (node (lf 990904631520952460) (lf 1153044112099770418) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735787) (lf 9002803831672416895012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995749) (lf 9298239976024551850036) (lf 103915996995749) (lf 103915996995749)) (node (lf 974931) (lf 9002749773083725561864) (lf 974931) (lf 974931)) (node (lf 139104664576181) (lf 9002803834970951778346) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552459926) (lf 16107724912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227823600260169882) (lf 950352988990685192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 9002749775282748817420) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606779068) (lf 1044938474622943292) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 1153049056546455632) (lf 1204359)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 103916332548268) (lf 1004396184787566604) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288977) (lf 792710505600253964) (lf 6510288977) (lf 6510288977))) (node (node (lf 900803498022609030) (lf 3260711) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538393350181) (lf 138546786926620) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135164195684672269221896) (lf 950357389050527782) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 7010564470111323176980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 3539285) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 15033172008) (lf 16174686353) (lf 16174686353)) (node (lf 44535523155985) (lf 1044951125180874820) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084202601) (lf 8560172045895129923620) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3691175943) (lf 878304191582781456) (lf 3691175943) (lf 3691175943)) (node (lf 65425170161715) (lf 112163608428616) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973385289) (lf 8560081958509419560968) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 7231970450385677025328) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 116557896908816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 846754800841752590) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1071933684510752780) (lf 942187) (lf 942187))) (node (node (lf 24740957888523) (lf 3195187) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915728511141) (lf 13422362652) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 950363986388828202) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1153002877057892372) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473609) (lf 3490145) (lf 3288473609) (lf 3288473609)) (node (lf 102816485367955) (lf 7527109346167288709164) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192721) (lf 5239505895649074839560) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363505) (lf 9445525690541763067942) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876937) (lf 10603487262) (lf 10268876937) (lf 10268876937)) (node (lf 1482905) (lf 139651802185806) (lf 1482905) (lf 1482905)) (node (lf 761931) (lf 9445588724443871952904) (lf 761931) (lf 761931)) (node (lf 8523849851) (lf 1153018270220681264) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 10200776728) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 950363984912433172) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 846754800640425998) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3178813) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468647) (lf 1135030259721961500) (lf 16040468647) (lf 16040468647)) (node (lf 5167996941) (lf 1044957720908464176) (lf 5167996941) (lf 5167996941)) (node (lf 13429788193594113032236) (lf 7231889378995314442276) (lf 13429788193594113032236) (lf 13429788193594113032236))) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 8264979113515059462196) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 666607517010395144) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 1044926379995037734) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1946329101) (lf 13423370312) (lf 1946329101) (lf 1946329101)) (node (lf 103916399583387) (lf 9298167931624653324364) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728715) (lf 6936642381429482881036) (lf 1728715) (lf 1728715)) (node (lf 8658067573) (lf 9445615769131380408370) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 40134926082057) (lf 3391773) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431499) (lf 131951596797976) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302181895) (lf 950362886474530852) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 9445471637450629873684) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3424585) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071953479747289230) (lf 138549069316126) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 61028331806735) (lf 116011093852220) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 801730898994544676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573477) (lf 113261912113206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 6567788562548890320904) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 7231970447087142141994) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612377) (lf 17046986878) (lf 2080612377) (lf 2080612377)) (node (lf 68723570860085) (lf 950363984107126792) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305045) (lf 6936723446222775697420) (lf 15101305045) (lf 15101305045)) (node (lf 70927023792239) (lf 9003056046445689634876) (lf 70927023792239) (lf 70927023792239)))))) (node (node (node (node (node (lf 548869) (lf 115457138711701987074490430) (lf 1044939574134571070) (lf 548869)) (node (lf 6509813777) (lf 83572547584016) (lf 6509813777) (lf 6509813777)) (node (lf 68723570810925) (lf 1044951121154342920) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 6936741460621285212172) (lf 16980353229) (lf 16980353229))) (node (node (lf 79791760605869320014209028) (lf 3408159) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 8855355973274968883224) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 116009483239460) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 6494019607249497178132) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431687) (lf 3457357) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055115281) (lf 918828887084204072) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929465358) (lf 1099000917242314812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 7231970443788607258660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148056213) (lf 139650191573046) (lf 12148056213) (lf 12148056213)) (node (lf 1728711) (lf 8560036922513145774088) (lf 1728711) (lf 1728711)) (node (lf 139104664330421) (lf 9445579735936314867754) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 17249067261) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 1134986279256391696) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 950367282910494732) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 9445534683447366664204) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 2885804043) (lf 3244331) (lf 2885804043) (lf 2885804043)) (node (lf 3288702989) (lf 918828887084204060) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147913) (lf 950367284655325222) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 7231970434992514236436) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854089) (lf 3490135) (lf 26939175854089) (lf 26939175854089)) (node (lf 30240126951443) (lf 927851479636181032) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750412305) (lf 127558314950736) (lf 53331750412305) (lf 53331750412305)) (node (lf 8657969257) (lf 8781695104366632828964) (lf 8657969257) (lf 8657969257))) (node (node (lf 10671546515) (lf 10939990040) (lf 10671546515) (lf 10671546515)) (node (lf 12282388647) (lf 138551887888456) (lf 12282388647) (lf 12282388647)) (node (lf 15101272277) (lf 9002812823478508863496) (lf 15101272277) (lf 15101272277)) (node (lf 2023657) (lf 9445579739234849751088) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 10846928731713944436742) (lf 7527172381168909221904) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 78070896263182) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 6936714440123032567822) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888517) (lf 3391797) (lf 24740957888517) (lf 24740957888517)) (node (lf 846773498580123812) (lf 16107044892) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291179273090748661770) (lf 1071972721200316458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 6936723459416915230756) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3342691) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 123156845821996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 6936606350433440595976) (lf 1728707) (lf 1728707)) (node (lf 140753663541424) (lf 7010609516003201613862) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1269787) (lf 1597480) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 131956428636256) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 1152996279988125704) (lf 614427) (lf 614427)) (node (lf 17114833147) (lf 7010609522600271380530) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355786375) (lf 3326223) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 1008889885857480728) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 1071972719723921428) (lf 117111747289221) (lf 117111747289221)) (node (lf 958565) (lf 1071934784022380558) (lf 958565) (lf 958565))) (node (node (lf 918813498284261508) (lf 3162431) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11476983951) (lf 94568603549726) (lf 11476983951) (lf 11476983951)) (node (lf 100344237589254090412032012) (lf 846774592856358962) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574823) (lf 9445498667844487168036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 3375473) (lf 12013756563) (lf 12013756563)) (node (lf 11363464594523139899412) (lf 123157382692916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002018649834406036) (lf 6567779555349635563528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781798452) (lf 9445831935316424818726) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 1004379691844468744) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 6567779557548658819084) (lf 2056347) (lf 2056347)) (node (lf 141304224768189) (lf 855787288662622268) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 548883) (lf 141304358887615) (lf 9445777905315035807806) (lf 548883)) (node (lf 6509764625) (lf 900799095143366672) (lf 6509764625) (lf 6509764625)) (node (lf 11658900734477227950124) (lf 1153037512211431432) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1040479) (lf 8560054939110678544396) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3227941) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703019) (lf 918821190502694940) (lf 3288703019) (lf 3288703019)) (node (lf 1646665) (lf 1071972720797663268) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 6936768486617095995412) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 3211601) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 1008906378532012072) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 999912930287337614) (lf 1044951124778221630) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114718415) (lf 9002857874867945439268) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087250813074) (lf 3441023) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 116560715481146) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023647) (lf 6936741458422261956616) (lf 2023647) (lf 2023647)) (node (lf 2023667) (lf 1153014971685797930) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1089541) (lf 141304358904033) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 7600869285471334072336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 950340894765252622) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 8560136003903971360780) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3178801) (lf 11476770955) (lf 11476770955)) (node (lf 4094009357) (lf 12080021532) (lf 4094009357) (lf 4094009357)) (node (lf 128107668906121) (lf 1071972720931880998) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145161) (lf 9445579723841686962196) (lf 16175145161) (lf 16175145161))) (node (node (lf 44533509398543) (lf 3490139) (lf 44533509398543) (lf 44533509398543)) (node (lf 92484965266054652776169490) (lf 954875276826345512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388905489) (lf 1071984268823871592) (lf 44535388905489) (lf 44535388905489)) (node (lf 8657969201) (lf 9445831934216913190948) (lf 8657969201) (lf 8657969201))) (node (node (lf 12282159239) (lf 107214866432028) (lf 12282159239) (lf 12282159239)) (node (lf 12282290327) (lf 123158993305676) (lf 12282290327) (lf 12282290327)) (node (lf 15101272265) (lf 846751502105542664) (lf 15101272265) (lf 15101272265)) (node (lf 2007257) (lf 9445588746434104508464) (lf 2007257) (lf 2007257)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 9298059812248247402512) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 1153044109683851278) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 747675608838094862) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 927853678659469340) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15772278987) (lf 950357389721616432) (lf 15772278987) (lf 15772278987)) (node (lf 8389533797) (lf 8781397866791225835556) (lf 8389533797) (lf 8389533797))) (node (node (lf 792713258540826760) (lf 3342697) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929061901273685835922) (lf 7527172396562072010796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 6493893499862860808200) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 8781496947082539794470) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 12080930868) (lf 10671579283) (lf 10671579283)) (node (lf 94905178115550791936065562) (lf 139654083887216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810643) (lf 6051171644292049518604) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 9002857882564526833714) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380184383522) (lf 100065759117336) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412670170696942895236) (lf 1004393987374891044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 6567779561946705330196) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891648401540) (lf 3195205) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040419471) (lf 102265185058846) (lf 16040419471) (lf 16040419471)) (node (lf 990904631520952460) (lf 1044951123972915250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291535) (lf 7231916400593078714404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004497941) (lf 3228021) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170917) (lf 7822338320538517733428) (lf 12148170917) (lf 12148170917)) (node (lf 729159) (lf 738665111048454152) (lf 729159) (lf 729159)) (node (lf 16980549875) (lf 7231916403891613597738) (lf 16980549875) (lf 16980549875))) (node (node (lf 105014032031895) (lf 15033172035) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029082) (lf 1004392885984198664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402717) (lf 738667310071709708) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 882808886426894396) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1204357) (lf 9445881521099197104318) (lf 9445831951809099235396) (lf 1204357)) (node (lf 352291) (lf 1080943082922541072) (lf 352291) (lf 352291)) (node (lf 139100906021045) (lf 1004392886252634124) (lf 139100906021045) (lf 139100906021045)) (node (lf 2089183) (lf 6567833600744187363340) (lf 2089183) (lf 2089183))) (node (node (lf 684626317392527492) (lf 3162407) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538124898317) (lf 112155286634524) (lf 33538124898317) (lf 33538124898317)) (node (lf 57730333810761) (lf 1153011673151037476) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 9002803822876323872788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892837519) (lf 3424597) (lf 13892837519) (lf 13892837519)) (node (lf 11216124826914660876304) (lf 13690830888) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523156041) (lf 1153037515835310142) (lf 44535523156041) (lf 44535523156041)) (node (lf 8657969263) (lf 9002866882067200196644) (lf 8657969263) (lf 8657969263))) (node (node (lf 1237015) (lf 878285499884830736) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 6936768480020026228744) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 9002812845468741419056) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 17248952545) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 109960827043856) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 950352989393338382) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 9445588726642895208460) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3309873) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059301) (lf 12482723868) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 1004399485335765034) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 876587) (lf 9445615752638705991700) (lf 876587) (lf 876587))) (node (node (lf 3288473613) (lf 3408225) (lf 3288473613) (lf 3288473613)) (node (lf 92487031319406406267060242) (lf 9297969755648862617644) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62128917192777) (lf 1153052361456877678) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991730552880) (lf 6936768496512700645414) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84122774184073) (lf 1597468) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282405017) (lf 123159127523406) (lf 12282405017) (lf 12282405017)) (node (lf 14564270233) (lf 9445579717244617195528) (lf 14564270233) (lf 14564270233)) (node (lf 1908953) (lf 1044931877553176624) (lf 1908953) (lf 1908953)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 9298167898639304491024) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 950356288330924052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 8560054940210190172174) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 3440955) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040468651) (lf 1080977167783411740) (lf 16040468651) (lf 16040468651)) (node (lf 5436448843) (lf 1004407182319927344) (lf 5436448843) (lf 5436448843)) (node (lf 7583932461) (lf 6567806592340562624548) (lf 7583932461) (lf 7583932461))) (node (node (lf 96766755192968) (lf 3260781) (lf 96766755192968) (lf 96766755192968)) (node (lf 64325524299827) (lf 9298239971626505338924) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726246480931749908) (lf 6567707497755597504520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 8560145025396877279270) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 8855446071655795523656) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827027) (lf 6124985642184786214924) (lf 1827027) (lf 1827027)) (node (lf 16846250171) (lf 8560145031993947045938) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 22541666230281) (lf 3424537) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550774955) (lf 113259898847256) (lf 12550774955) (lf 12550774955)) (node (lf 6912811079) (lf 1004399484933111844) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 738671708118220820) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593089371192508422) (lf 3342661) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 116558836432926) (lf 16040583311) (lf 16040583311)) (node (lf 120960037978252) (lf 950363987596787772) (lf 120960037978252) (lf 120960037978252)) (node (lf 132507192090831) (lf 9445525689442251440164) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 102266795671606) (lf 103915996995733) (lf 103915996995733)) (node (lf 778311) (lf 9445471630853560107016) (lf 778311) (lf 778311)) (node (lf 16980549861) (lf 9445525692740786323498) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552459918) (lf 16912769148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 1004399483054063624) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 9445471633052583362572) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 1071960072789819452) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335431) (lf 70927023841393) (lf 1153052355081388112) (lf 1335431)) (node (lf 1400995) (lf 9664004112) (lf 1400995) (lf 1400995)) (node (lf 138551150198964) (lf 950357387305697292) (lf 138551150198964) (lf 138551150198964)) (node (lf 8657838161) (lf 8560081960708442816524) (lf 8657838161) (lf 8657838161))) (node (node (lf 900803498022609028) (lf 3326247) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055082509) (lf 139646432772124) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 950362886608748582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040680) (lf 801722102901522452) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1140973581) (lf 3359063) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 16107044904) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412361) (lf 1071972722945146948) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 1044925280483409956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 10939924496) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 113263120072776) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 9445525674049088651272) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 846773492338098224) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 123154966773776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325175) (lf 950362884998135822) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1152998479011381260) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3227955) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 13690830876) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 1004407181917274154) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 9445831925420820168724) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (node (lf 133603213615283) (lf 109962706092076) (lf 133603213615283) (lf 133603213615283)) (node (lf 101553901283135817486237712) (lf 6051162634893771505672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419314353) (lf 6936777503711955402790) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119307280490633) (lf 10940039198) (lf 119307280490633) (lf 119307280490633)) (node (lf 12215287960) (lf 123159530176596) (lf 12215287960) (lf 12215287960)) (node (lf 761883) (lf 882780299124572168) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 8781695110963702595632) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617368583) (lf 3326221) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 711652306692849688) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 1004407180440879124) (lf 112713432342661) (lf 112713432342661)) (node (lf 860261) (lf 8560136005003482988558) (lf 860261) (lf 860261))) (node (node (lf 112709673787525) (lf 3244349) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819243151) (lf 819741997224230942) (lf 12819243151) (lf 12819243151)) (node (lf 5436448837) (lf 1098994319367241776) (lf 5436448837) (lf 5436448837)) (node (lf 13429734147099646853164) (lf 765702101975515172) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 9002677715489687502856) (lf 134705007206549) (lf 134705007206549)) (node (lf 64329148440629) (lf 1071947978161913894) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 4093878293) (lf 13690830883) (lf 4093878293) (lf 4093878293)) (node (lf 138001394393259) (lf 9371954907919625748556) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056403) (lf 9445399575458545303564) (lf 2056403) (lf 2056403)) (node (lf 70926889558077) (lf 1098976173398556722) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 79790579942186610048679940) (lf 3440925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (node (lf 6912794631) (lf 1004406082002976804) (lf 6912794631) (lf 6912794631)) (node (lf 1099005867796758692) (lf 6567788569145960087572) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9731956875) (lf 3457353) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176731369614) (lf 139648580960286) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028197556295) (lf 1044951124644003900) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 8560090981101837107236) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 116560447045686) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827033) (lf 6936723444023752441864) (lf 1827033) (lf 1827033)) (node (lf 16443547829) (lf 846770193803214890) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080612369) (lf 17047249022) (lf 2080612369) (lf 2080612369)) (node (lf 33539064438813) (lf 1004407179635572744) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305037) (lf 747674509326467084) (lf 15101305037) (lf 15101305037)) (node (lf 70927023726655) (lf 9445777904215524180028) (lf 70927023726655) (lf 70927023726655)))))))
set_option maxRecDepth 524288 in
private def p38193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ea42bc31510ae2ac64bd88b09457217454382b90cf6086c5158d4b1092015411980511b7e13c46ae84e503c62ac2543c67b04362a1a42ec67b04362174543c3890475217633d837b04362174165804d14570e2411f485d9b261adc1bd885d042e0e3c1618b531a9636fc05284e50cd242b2424ca2b050e2a1c4248dc4950f0d4410d8a87047e01446ae804d1a9600bc515828716a636fc22390930cda0d8c6d782b71b26428405284e504e221ac8344a8794560a1c849909704362a1c6c990b11a960b0c6d783c72156368a858ca2b050e2a1c6c9837b1b3619dc6e0872b214219741a88b531b7e424c857c0a509ca42b636f8951214b20f4451827094570d441bd8d9b043608e402690a5145542ae1e08351078a36e41d28349068e1d440b18dc506c63572854c48f08dd212e425895aa14f25e444b5093842e364c1a88a8704360a1c8498238950f21245158a871b89425e1a8837b1b36086c84b828704720134852c2a71a95428e3d68dc0a12f0d445a98dbf088e086c4248dc50cce42845158a871b26425c11f802f009a01446a58d5d014a1394834886b04e5425e4248dc514562a1c6c990a10cce0d445a98dbf06f6366c33b8dc10e56428c6a582c31b5e1f8c81b8951107a228c84b50a3814a1394832827296a7086c02a867d047d2c1e33384470076139422c87630dc128ae1a8837b1b36086c83c823b047236fc33b804d1b82352c278872b09ca2d4c5158b0705ea1d12850c8491b8a0d441bd8d9b04361ad435b8dc31b262a1c83c82391b7e01346a584f105de13945154a8786a2086c15b8daf06ae0d8c6d18d5d00a2058c11f864504ee0d32424c35106f6086c33d823b047e005c017804d00aa01446a58dbf09e2357442e88490d6e364c15b8daf06aa368c13b907a90bb366c395872f1b821ea46e348498cd21394223835106f6086c36f895512b2210c42488f110ba11640ba817301a602946c982b71b5e0d546d1875106961eb43d583bb0e962a1a84fc9510dbd4276125805f1aa5426e421889aa133108c35b88ad128f18fc42589468a171134036850b0d221232836d06d1b25425e1438422a12b225c4bc88aea12701346a5837b054e366a211c6b704dd0dee1bd8422a12325ec452508f82ba0cba846c86b10a9422e22580550cfa11b2844c44b00aa19f423750878b5615a2438c84910e141f64b6886b92f2228a27bc89912f622f2278c4f70ba213c21bdc21b057a0afc1588daf1a96364c83e837b1b7e19f4435823ea10b1334279486b86f636fc33e82bd1b5e0afc6a582b11b2641f435b828706a20e1c6ae886b06de368a841c0d321032564835c93310b921ae01b81e30896029410b83c702ba09cc451883d10aa21ac069817b09aa1534238437b857e352c1588d93014a1adc10b82bd1b5e0a1c33484e5007641ac1bd8da3078e09cc451883d10aa254406986e103c61f8c6ae83931b890dee01d844706f60df46ae8dc503c6153c069845910b241fe4ba88f0a0d70afc6a5803b09ca19a422382bd1b5e0ac46c9907d014a1adc10b8287043608fc322867b1b8a1f8c370895112aa20f442188a311e209cc22c83c1078e153c6d1906b1ab941f605286b7042e0a1c10d8017005e015411980511b7e3574223866909ca078c069885510b220f442188a311e209cc22c83c1078e153c6d18dc520f71d441a64423843641e46df907d005e01340288d4b1aba108c11d835106de0e241c08da31b8a36bc10c815d0e9e153c0f1817b20f621aa211c0511aba01346a5802f002e111c10d86450cba19dc33d82371b823714272854f08b223b4478883d1086225c451894110b2255483f8d93042e1adc052829b04e6034c37083c103c61f6c2118daea0ff0b5c16a82d11b86354c6c286b50d06017c10a863f049a1d3c1cb834b1b4541f683c8dbf043608e411e8351070e0dbc1c483810cba35746d18dc51b5e05742a782190e9e1f8c3b5896d20f720f445d8335078e0f0c6c982d31b7141e610d80550cfa08f283bc04d01c941d64ba888ea0e719ac01e8230a0e31b2405b8284a0df058c3a883d7069941b61eb8daea0d7058c1a64b079b0a0974583506990aa23b4069817508b1419e42189430c7d419636f88a312f22542515cd4b060a354c0a981211455418e2fe85a70c4d418610b805f049522164c58884a0bf35bc6d7835f1ab9417602e8685049523fe4b588fea0b7184c2d786269aeb097412a8d709abf184c2d888370c5135566aa8d5f06b235d26aac35d06b6355282cc6152085415e26f8ef0a0ab02bc15a80e4984b12a425185989847308c61285988d831b04388505387e641463eb87d50cb5413e81981fb0977074401644b58976160425a46c38896158433c84708d831b0c36085e8a09b24dc352c98112291a8e352862f0d45412e48b897710fd412625f84e6a08f185424084c90a1d41163e6827708320fc2821c4810a25410624086130a1d40fe3e988168c4b184c2ff8624a07b1f343fb503b899213b281cc889127e264a487c1cb07f60f2a2a0c3dd016a0a121f6c49308aa1504477897b121d0fae1f685e707d540de35b86dca06b1a0c35e86f2a067069c0e781faa063074c0fa502f9b861c6c6cd502d815a02c42f4502b842e0f14137502982c60d2a813c213045937b66f68039006635226f6cded006235b2812c04b01cd) (ReplayFast.packedGroup 6 0xd2c3a88dc520da0dec6b7866f0782228c109910b1b260f5c6d783610456223c4ba910f91be4412885c8a3112e09bc13686370012092a882c3c106f635bc10984232203364c1eb8daf0fc6103a85bc8a31b3608841bd8d6f0426008c00b802b02ca058c6ae803d220244141a486450ca61d343a987511b8a19bc1b2822f111e22444ba896312aa25c488390b71b5e442c3b5910d8fb6107a885c37b1ade19bc6018c050a9a153c6df846f08e2309426a8dc10e561b7a85bc37b1ade0d9433787e3216e1b82884c7b31b8d441e1bd8d6f050e0a241428d92a20b0dec6b7910520db0a74144906ca20b0f041bd8d6f1aba00f4109826f1b260f5c6d7905f0452223c4ba88df03be1032880c37b1ade225c6c282130c6e092c02f91011aa5440e109828904d9440635b86b51b260bbc6e150ef86f635bc1098397074e361412a8248a1c3222c1bd8d6f0072084c87090eea1ff199487ed0a31b8943868708d8512a223b4445837b1ade00e46018c0506a21adc335902704b2370487e8dc506b60d945838da31aba36fc225867500a61e9c3d98dc70fba1b8426a846d184a0ea40dc83bea1fb36141bd8d6f111600e433590f1204d43ee33290a2a1e3096485150eb8b521662870c88b06f635bc01c8c03180a08748708dc10d1e43ac6d190f106a21eb46e283651aba0e9c129902900de01c487cc75321ef1edc2cc50f580a615840c950f3984a1ac2878c37b1ade084c877c66b046143ae8708dc111160dec6b78039042643ac876c2310cde4392875d0e11b8243a61bd8d6f21cf0d6c872c7ad1b8943864a8888b06f635bc01c82130cca409c11882631b36438438a82dd1b85438e86c8dbea1c31adc1a8821d06f635bc6018c050dbe1b7484984d51b7e43646d183a7077e16e486e8dc506ca1f746ae8dc7205206e43d2864d0b32437e0388252a1bb0e9c10e87510f420d2c00e816504a6436e34a8598a1b30dec6b7835906b635746e290d780a61b0a86ac351043a0dec6b78daf20be0d4c1b08da31b8a0e9c3a89028a1a725d44a550d183ae075401650cf842e225c451824b001209c2862c7e30dc12dd6453909b20c12d5e09b830e94631af46e1483b90760042515c121061d28160a981211461280e3a88dc494030854124824b0732017c6dc82eb1aa521b6390869e90bb25d44aa4843809a086c42148498256354a422c4470cda153c22c4843870209023b6c5a90acd0dee3b6837b1b360a9c1528d4b1b5e1fe61c090968edb21746e28a2b1b5e1db4017804d00aa01446a58dbf1aba1f8c3fc483d92f222ea3fcc1e310920dec6cd84130a9e237c4708843108a21b442d817b001a42e23b6ca2b1b5e21746e2884906f6366c10d87f91aba199c3f1876d1b8e1fc43978a0106de368c10c874f02ba280c41e88bb066a0f1c6c98b57047a0ae46a581e3006e104c86088e5109628125abc677046a1d2c5ab4a01843608fc5ba86770e951db642e8dc5145636bc3f186670ff23574424837b1b36086c500863d0e9e368c1b78b53047e36fc33b854f1b821cac36e8955108625bc3b64a0190ba37145158daf0fc6199c3fc8d5d10920dec6cd821b1402368c1b78b53047208fc6df86770a9e00fc8568dc10ed61394395896f1a96210c15c8955206e364a500ca0110ba37145158daf0fc6199c3fc8d5d10920dec6cd821906460574501883d11760cd41e383c31b2636e486286770cfa37046df872b088e43341768dc2a18b28ac6d788490ff235740ae82190646280c41e88bb066a0f1c6c9885d1b8a1f8c333821b047a0ae46a581e3006e43042a6854f1b7e112c23886070fee430e2f184f2a1831dac0bd90b190e225ca502c7f91aba21746e2854d0a9e36fc225847109aa42c2501c85d1b8a28ac6d787e30cce1fe46ae884912a225b43b5854d0a9e36fc225867d08e2135485886e10d6e364a500c7f91aba28ac6d7885d1b8a21241bd8d9b0cce1f8c86287b31b821cac8608a0316ae2804502836f046a368c3a7815d219a370c86188bb107a25444b686e3216f1dac26a90b6a187212419a83c72185433635a868321971b74864c63f12a225e44a050c58ff24314863c7b31b81431642e8dc5145636bc3f18d5d10920dec34c874521820dbc6d1815d2189237646e88baa18b1d3c10c87130fc6199c3b3896d12de20f442188bb12aa0cd481b90c38786364c1768db8a183357442e8dc51092300c5a98dbf0a9e2dc43da85688ff328ac6d7885d1b8a21241bd821b070e08fc33b8dc10fc61fe43a5883116d542fe1798db88ff30dec6cd872b217d1fc63f885d30ff142fe1c3884916d142f60f0840ca1771a3c129806f00e21ec43d18598a17304dc06550b78a9a153c2388dbea16b112c23850b380e21662858c44b10ba37145158daf0fc6199c1bd8d9b0436300c60286e10dc61acc389872b205e3704344865b0d621e3c25187570bc61f3c38882ef0a1d42be34486b0a15b111c22c876b215723cc850c96312e123764bc88dc966b2ac44a94a2b870221746e2884906f6366c5a98dbf0cda28ac33b8dc10e56425c6a584f109ca2cd415b90931b25425e10d804d058608e2849c6b7042e42ba515c85d1b8a2d4c6df866d088e086c11d823f056e0b0c01780511b26352c6ae8217014a1adc272854f04e21164451897911d9217610d867b10ba28ac6d7838f056e)) (q (ReplayFast.packedGroup 6 0x222c4bc88a3084500ae502822106f635bc109802b221e42941a483470c8a195c3a68751002e058c6e28d5d0cde00f41b28231111e22444ba896312aa25c485b8daf083a107c15987db1b261dac35b854d0a9e1b848898dbea16f0dec6b7802b044242941a487511b8a0d1c0b18d5d06ca443c85b50a5a21e00ac502837b1ade084c88c841d05820acc6a58d930d6e029485290e0a2330e9c6c28397221e00ac110837b1ade44846e2907b02c6357482f803d21460dec6b782130cca1a1412c8231223225e444551219b5e0e946dc910f005628141bd8d6f06c22abc6d7837b1ade0d845ad8b33078a364c15a81e11a95447e0b1911d8096062a88cc37b1ade084c44b8248a21f00ac87cc287205610746d7502b86f60aac6b7402b86f635bc1b68daf05560dec6b783731b8a19bc1b88d5d007a0db46d78351140a08841098231111625e444b88a3221e40ac015834f072e0e941d38db91b0a05ec6c980af220a1b14862c2d51b86354c343805f049905ee1e2826f04da18dc004824c80570dec6b782130cde0d4401e82311122258c437822102b6059c01581df02f500ae01580170046300c602854d0a9e36fc87c8d9303be431287cc2b5220a41c432186c708e213ac2f450c58a9e36fc1bd8d6f042619bc01e8231111e25d446f8955218a19d46e087e3082243e41e28dc305c236e2862c54f1b7e1534015801706f635bc337847109aa1f8c84ec6b70dc140ae887837b1ade084c1b98dc50cde0d441b88d5d007a08c4448896310de223c4ba8955111625e4451836d1b5e08846018c051a96078c8158d85213a09646e083b9069e005c015815b02ca05ec2a6854f1b7e431433a846f184a1a2c32d50c58c864314889c4d508e140ae50282dd05b20b446e18db92056364a84ec3711aba0dec6b7821306e637143378351007a08c44458979112e2814889909d0d0e0b5c6e1509d86f635bc10982d52139444e6a588a306f635bc1098d93014a1adc13850c58d660dec6b7866f2189443e1b98dc506a20dc46ae836d216e36ba882c2b5050943e638a9112a19b1c5486650bb890a00b285bc74d06f635bc109866f007a08c4448896312e21f8c3b34ab1814a034a502c22106f635bc6018c051b36281412a82631b0a37041d3868f04a60074038806f156243e41a7506d888e153c22b4ab19b360dec6b78a0504aa36141d3822104c63704347825300de01c400e82131806301487c834b06a20dc41b683731aba36bc6e2803d0cde0a74118888b111e25e44ba88a3221d28166cd822120da0e9c50283c11562364c85b825306f635bc32686930d1e370c6e08665220942de1e08c03180a004c00e807100de01ac85b8d530ea61d4419f859922323712558cd9b20da28141d3822106f635bc6018c0505d20f5c6e18daf053a2ac439087231b8242ec6e3510584420dec6b7821305121af413788a712ea223c115822d06a200f48148d5ca16f0e9c110801d06960d441b683731b5e371485b888b111e25e44ba88a311be441288dc0a7220544161bd8d6f053a441288cc37b1ade19bc1098289014e09b44538975111e08ac1b28d5d0382062a502cd9b20da0e9c1108c03180a446488d801d00e201bc0358347069e354c1b687531b5e166485b888b12f2228c88e8d930f6e281288ccd9b20da44641d382210c961934349868f220e0d246e18dc106da1c845588daea23b029c85f511ba0da0e9c1108252a0571af48154a059b82366c8369119074e0dec6b782e905ce370c3908a051b5e0a745584a059b82366c6e187211aa608841bd8d6f06da0d241a386530ea2058c1428dc51aba0aec1b28745140a352a558d0b7111a2ac41885119874e08841bd8d6f004602841a3837106da35746d7803d053a42dc445888f12f225d44518859217e364c17380af1aa6352c877c1e3222142fe1bd8d6f053a084c13891030d7a0f1485f8dc2a0db36146cd822106f635bc1098c03180a41b44bc888b216e36bc1b690ef222e08b401780010006010401e80391b7e35746a5844b02c6062c0c981c10372157488c86450eaa1d4c8168599005a1214036846d09d217a41ec81d9068e0e940fc511982c608841bd8d6f042640a41a6839707820f5c1238d9311324244136511786f619ac6b750ef86f60a846b750b784420dec6b7821307ee0a7485b8dc506e61d44335822b045a417c01780412052058c6df85610776064285bc2130cde0d84115506d9b0a366c110837b1ade084c44b88a3216e41b41a8837106da0dcc6ae8daf1b8a00f414e8229111e25d44aa90ef222e364c88583c51b720dec6b7866f1b360a7410987e30d6e445413880a705ee354a88bc37b1ade084c6cd8daf053a00f4114888f12ea255433791170d8a1f8c88a511786f635bc1098d9b1b5e0a7401e8229111e25d442c91171a96078c8888d5301660b3c142511786f635bc1098d9b053a00f4114889112c625c4447897512aa22344bd88b10cde02bc3f1911505de354c02f830f0496046c31b86390dc21dac26a854f01ce013c6df51159b8640bc889c6b50db944460518121019543be1bd8d6f0426366c14e8d5d007a08a4447897511be37144519104a16f228c44b837b1ade084c1cb90ef048e18dc343800900be370c6a9911104e242da888c37b1ade0a2485bc2ef1b2541b66c28d9b04420dec6b790b7068e) (q (ReplayFast.packedGroup 6 0x2274454895b1aa60b8c6e186bd0d0e03ba4adc0a700be40ac13a489b8056368c2118dc50e9e0dec6b7835b000e36e410982d505a20b5c6a98d851b860e6402f8687066213dc12642278c6618bc109889b117e092411383308847256c31b86b50846370a4b8c2d105ba28c46c9495b92b628146e182dd12e23612502c6832145256e211895b1b85108e0038db90056368c1bd8d6f04260b5c16e82e31b2636146a984230732017c453909b0499256e0038db90056368c1bd8d6f042628144bd88a50846364c16a82d11aa6361402f8399049a226c4ba896112b5108e10983c9052a108a502c0071b72257c4adc7ab1b8e1ffc38b86f08e3b1ffc38e86f08767052407240ef849a002413a400786f635bc0778d93052a001a077c3b306f635bc16982e51b3609546c2400787660dec6b78213000e25d445380ef1b3609546c282f305e22812003c3b30056368c1bd8d6f111e250c88b895b05b20b846c28dc304b21af43438dc121ca084c1ad874f000e08c24add11707660dec6b782131b3609541318d851b820bcc1788dc31aa6280c45688e912b6445487287dd22110ece0158da306f635bc10983b31b0a0b6417282f305e2366c6c98dc31aa60a2435e8a03114e22b44ba88e9111e256c852835b1b8a43ec361c02b1b460dec6b790a506b637141ac8d5d042608b401780411b7e40bc3618a0189aa1b7a1d9c02b1b460dec6b782131402364c33586b7052a0ecc1ad8dc5218a0c948678975114e09c40018009045a443c12350cf8426223c44d822d0002091a862c37b1ade0a5433582130846442c453897912ea222c44d822d0002092c4b8c68521450ece5008d9306f635bc85289711116354c4bc82f70766370a003c0070c7d28060158da306f635bc16982ed1b36370c3438a01112e25e44a8888b0542370c0158da306f635bc10990a5205e19ac35a86df045a135402090e2a14b0dec6b782130cd608aa077c2e114620dec6b7821305be09c40538d5281d703ac00a80eea0bf16d42cc4b3782c6062a208c22108210ece35e83b2940b370c6a98a038d7a0f6a4b8c05f042625c4125862f0c6e08ac89183da92e3084c44b889912f225ec44588a5045618c41ed406980d21662470c96311c115761068a5c88e307fc52e441182c60dfc83d43db814e09c21d9c687219d0d062fe856682f70ecc2cc402b87b636bc20883a71b0a0e946dc8397140a0dec6b7802b055605ec6c9837b1ade084c1a0888b12f2225c16b90c486830dec6b78d5d007a417c109834082f70dec6b78d5d007a417c6d78213052205ec4bc888b068308c486a866f21f905ee44b88a302f500ae1ed8daf08220e9c6c283a51b7200ac1a08339072e0dec6b78213055625c44458979112e228c238817b1a96364c1f490a50aba36fc27884e5168115765018daf06f635bc15585610aba37143fb83610fc62cda852c37b1ade084c208839707b636bc1558971111625e445183a71b0a0e946dc889702f6364c13b802aa05718dc1264a0380a6064a4b8c3db1b5e0dec6b782ab0cd6104401583410672084c2388d4b007208c486a836121f91d3622384e508b111c602583bb03150f6e20883a71b0a00ac1a08339078228141bd8d6f0426300c602911707ae0f6c6c984710d6e108c45388ad12ea23a4447895b0e9a352c16089711406012c21280ed032618148164a0386f635bc1098d5d007a41cc1b2822d21e237124b8c2c109aa1b843ed84248e9b0dec6b782130e9911c601583d71b260dec14a8d6e882300ac1bd8d6f20560dec6b7802b0782084c2088d4b08e236bc1eb8d930e9b1adc0528273114625e4870447186f635bc2088d4b007242948908dc50cde00ac1e0821314061f8c118888f12ea237c88c441186f635bc85291211b8a19bc01583c1140a084c23882c1056a36bc6c98a030fc61adc3a682311116223c4bc89751146255446f82730dc2104405080a709aa354c0a480e70096077c6ae474d940a11c415a8d930d6e42948908dc5058236bc3f18a0306f635bc337802b078208841098003007a09cc6ae88a706e240a44ba874d222511c685291211b8a00ac110837b1ade300c6028971005e010401e8dbf1aba112c1b890290c8a1d548928daf14061f8c59b87f70c0e1814238512586e20f6421281930c0a44062f4902d224925c685291211b8a08841bd8d6f180630144b8910106a2280c1b2834b1b5e35743aa804b0326062c21281c10c0a17a48168563224b13a4076510186f635bc85291211b8a19bc01583c1042608c4447897511be4404445897911460dec6b7802b0782084c211497186f635bc85291211b8a19bc01583c104260f641f38daf1b26280c4b8512390d6222a890c22106e61d441a548f5926623d288cc1e10821280e110837b1ade0d441b08a030695444e4b78766a21f429c44550d586f635bc3328213046208b486a90b6a14b00ac1bd8d6f214a40ae8158daf07ae0a546c950dd83620efa852c16306f6429482f8daf1aba00ac1e08d6f042641cc447897511be43746e287e303be104286ec16306f6429482f8d6f04263574839888f12ea237c6d7802b07821eac6e387e1081d42961bd8d6f02c6357401e802b067a0f041098c03180a445c1eb8d93214a0d946e28423114e25d4447822d0f5a1ebc6e090dd216f09646c250a586f635bc10989718462) (ReplayFast.packedGroup 6 0x1dfc32d48c190561e4430b876f0eee1f1c460433986720faa460c813117b1bd437d865a917706b40fa48a583a203f40f948a3926a22764c5898891371f3444bc6070fe9223e307878d085e200a127c24f07692226309831090fb120425c484d930225fa424c9830d86155241fc9170fca25dc4c147df89421cce48a86f1930223ea361c977122d1a5621a81ad206119564c0898c8c7324544c08874862316c418844318d12204a211c7910c2e1a9c32d87d10dea204a19bc76f0eee196a198c93f11110ca64c0887c862318044198628861f1ef43f24301834240c215dc61320c508b6020822c8493180c22d8564844f020c44b8979109903be3ce8814801f087434a90de801b1e4c86d400b8ca619540b3834c800b0dec6b7800f1b360a840024007809603b2002c0ef001e366c0158da306f635bc1098227000e002c6c280051b82098c852888b12f2228c45d8249066a003488182ba8493001c0078d9b06f635bc0028dc104c64294446897b1162222c4bc88a30016361407782130c7a09bc6c982e91b861c841884005800e0c04077830f1aba09240158da306f635bc1098329066a001487643298056368c3a790e48493003c6cd8227000e0c04852830d049236bc0058d8506f635bc10988c112c6255c45483290c6208c400190bf1b260ba435a8dc28653001c0058d85044e046c077800f1b360dec6b7821304de364c1738d530242352c02580af01ce135433586de861f001c180837b1ade084c01e90ec860309246d780ef000e223c4ba88df081e1ecc6e387df21c90aee6c982e71091092600380ef0056368c1bd8d6f04261eb46e2866f0e9e09241c18d5d007a057418042498f5a371400380ef0f66371c5ad8b3308321f745b54007844e003c6cd80071b0a0874124839705761a3c129806b10910aee0158da306f635bc1a98daf044e046c077800f1b36084c6e082630cca0ca46e3830f116622bc4ba8979111e228c116802f000600e48818d4b1b260aec197c0af01c90ca61bd8d6f00560cc46d1430f8e660c42124c02b1b460dec6b7835b1b8a1eb41bd8d6f0cd600ac6d1835b1b8a0d646ae80ef001e366c1098dc104c61cac1248975111e22fc4a5822d005e001402083371b7e18e422586790ac242a43504249801e366c6e0872b06f635bc13188b30621001e0158da306f635bc077800f1b36001c6dc8213073209541878dc10cca1a14867824912ea225c44c895512f225ec44588bd045a001402083371b7e18f486c872b14010c3e01590e91b45091e025902d01c9002e0078d9b06f635bc12a802b1b46001c6dc839901de084c852888b12f2225c45d824700160cba180c231066a08ae41e888a844f03bc0078d9b000e36e40158da306f635bc109822b1aa6089c6c282f505ce370c6c986bd04de22944bd88b1061e0c54131872322123702113c39904aa0c3c4598975044e433a115c00f1b36001c6dc802b1b460dec6b78213045636141cc825500be0c3c84a8246845700ac6d1837b1ade08ac6e3830112ea0ca4198c35b0f563712180c22b1b8e003c6cd837b1ade22cc180830e8653003c6cd837b1ade223c852830184c6431a115c0ef001e366c0038db90056368c1bd8d6f06020d6c6e2822b115e25e445188e72236364c1748dc30ffe07ac218430181de003c6cd80071b7200ac6d1837b1ade084c1808dc305d2364c0539103114e22944ba897b111e22fc458822b1b8a19bc3a78231000a0cd2180c2130e461ffc18a88b3115e25d44bc888f117e25741808231000a0cd431e86390de10c0631786310de108ae0078d9b06f635bc1878263214503be0038db90056368c1e48d9301de0ba46e182e7001e08ac6cd837b1ade352c14f8d5302421ad4335902f00720f0c6d783c104260c5445988b112ea25ec447895304621b741a8910c8457001c6dc802b1b460f246c980ef05ce0ba41e18daf0782003c6cd837b1ade0cc481786b30cd60a84115888f12ea255436f84d50576055c075422b801e366c1bd8d6f000e36e40158da30792364c150866b078636bc15d80af01de0b9c109822b060208c4017815701c90c066cd837b1ade098c6e0802b21ce368a115c00f1b360dec6b780071b7200ac6d183c91b260f04150866b078636bc15d821304560d4420e40ef800e36e40158da30792364c1e18daf0782003c6cd837b1ade084c6c2839904aa03bc6a982ef1b861a1c124889712f2254444583011a960cc4359866b05421b0a180c37b1ade09540158da304260a7c01c90a5045a0d6c87f40ef801e366c1bd8d6f1b0a09540158da3000e36e41cc83c31b5e0f246c983c1042603c402f8301048e1b1444b889912f225ec445883f01de429419483311a9600e4051822d0c6a0042198c21f015e0aec14240ef843e0dec6b7829f220e02bc6a5400f800e36e40158da306f635bc10984231b8a0d6c337874f001e0f041e483c31b2636bc16a82d105ae354c6c28dc300be0e64343824d112e22644bc897b111622f4199800502ba08c46ae838321f1003e0158da3084637143a7837b1ade19bc1ad82131806301444d8d9301de361410e82dd05b625c46e18d53014e09d44538975117e250c1988335072e003c31f86810d06094c6e0807100de1e9c87b40ef9136364c0158da3084637143a7837b1ade0d6c0038db904260e6419888c112c6)))) (q (q (ReplayFast.packedGroup 6 0x1d5a2a0c21f0a8105a62a581688477086c11d423d843608f211cc21b0471094e10e82528c4f184c313456b8a8a15aa2b2c5450ac915a62a2856889a7113c269446b889611aa236c44b08d9143e30a850e891b11342464285843e0a12288c6150a21143630a850c8a27185428945158c2a145240dc6171035204e30b8812902f185c40b4d6f86f635ba6d1c02b1b450d36110834c869f08841a7434b84420d2a1a3c221068d0d261108348a053088481441f98c3207e20f9c61903e507d630c81f4902b185c40a48198c2e2062817c5af123510d621a90fc9b271f1c88d4b4d8f2e364a5a5c21f20e12d262d78624968f18648194b45833e07125a1c049012d2cfe0d6843d03f718640fd4b3b8906166259cc54f03692cce34a83be95cf13242794a6b8b6a20c4514c6af0f71273608489cb83a610dc0fbc61903ed250e02180968ac715143c1856288631e6c21848f18c2a12042cc431184be3b1a180c8f106020aec5a3430191e216ac2a283111696272c4e6820b041a08045358a2915ce18640d088a5077a0eec180842516662ce459f8409224e06040c2802d0206027c0f987a50f221e3c0e98b4d06922cec4108942860316841058a6b04022b9c0d08619041a28a43058311169617ec1de83bb16662ce42048b431692209485f8301126a2cec4c581cb0f7e0c94469913f07952d0e105914914d5229630c88a49683153c66f48498ec62122478c8f1168616d41888b4b122a2d0248dc613205d18b630985b50c59245630985b5106e18b2478cb43168a0c445a58915168d217642e88f0922b166c30585b50a8617ec105820d040229ac5148ae70c32068489383bb02d62ce41de8b3308121d8c2aa89151236260449f898d11960da41928b3b223240c45a684270f7a20848814b43968616e42d8915896872d141888b4b168645845a0cb490c261b4c31385ff168121262a185fb081221228b1d1311309458641b915f8c2618b2378c47520921274378890496872d1c1058b42a05719dc3584b4394d62d1c59f8311169645842ce85430bf608341008a2915ce0c0459d84030f7e0ef48af8b3310931f940ba88488603068430c860b22320c040e98695169a109c0f98b390f7a042c3c6902b168545865a58821169a0ef4599817522be10242a1859d0bf6155448d893f11960da41008ae722320eec59d83251671457e3b183bd16654576399849aa2b703f4081802ca2b329ac1058b46a2af184c180515587060efa8a9c51f2279421e10d9086a29f180482d514d8f961f2432d51458baa179c3fb48fd92ee23f2441c8eb1105449e0d080950389410e3829042a20f1f1c2219126a18f0e0c20e49899316183c4c4880291ab184c86348bf92ea22fa188d14d220e235430b914506222d1a8a2c8d50f8e446c2219144a217003c2cc48d5969a45348858b3b229e23545a451518f8a183c21591038f1a200a46ac82304022b9c0d083bb077a2ce4599878d2296440c32ac65511a9453e8a4914d91122d1a8a4c20d145245248a2514b8f8a10ac4875149939627348a3c1a10c320c74084815703e6022404781cf097518ae309862a92ff25fc281514584022b9a6a5c6190902352a862c5ad218903be30c844101dd450e48488f8a2071f1430786191006200421386eb220607e2821c6192085450606f802ca087045c82145538a86154a6c4c6190c02362289fc427021207e2314c6130c5144f623a849ea2172224885513b82d6418e2d59062a273114c24d4847802224cc42350c58f0e43122b3c5450c0a159a89bc31d02ad442e5a382011112442a89ac8ff10f144ce0869040a26324fc48d512f8c2636262d986289ae737246b982591b1124264c58908a25b010c07248c18f22209c460912b8f72364c21151278c2e449a831c54520c528162a28a0484931514124512988ba13c2893c8290e06205a4b4c96b12d144963c986a70f71448e2cc87b90d5e1232890c6070fdd158e2308562a237185c413879110291db62a286050f0e1db288cc43b0c2e0c02831c77920c5445e4188746a22b186418051138c3240c2886c4e31bf943162a286052189442e5a38ae70c32082c5358437060144264188896a20f082c5355103822e2d0a87fc5452189060e0c48183005943f630c81ad03a607ea87dc6050fed43e626485e8a1ef220449f8984a1e30ff43f246958c321a52876c5ad180922ee2ea85cd117543a604780890059439e1d083cb119f233c872c98111a9438e3de888e919b262c46650e18e12436a86fc475123f262c48f857aa1b71e5c3cd865a8acf16b42b350d9932224364b5890ca1ab1e1c30287f2921f0c9448750cf8c3210ec81850c78c0218a2862c1870acd42fe2d085370c4142a60859046a14b40b4016502b9006147c81550a38d56196c3e587eea10f19dc11d50638c0a159a1a0c545068140be2ff8626a057228c3104dc586c23c0a6e1c3a111a325dc468487792ee21da6dfc7930f1e196a4b7c97512dd36e63e887cf0cb5364e2a487cf0ead36162a290869aa7185c3e9843b1035352e085850e980b15143018566946315142b34a0588b6158a500c4c909dd25fe25e84f492e302ec0a7495b8a8a158a49ec93f1279255e0b183469297185c22187031031027e0d584850b31027604e8013013d108e355842292870c947e849178e121c3432d48e78ee6) (q (ReplayFast.packedGroup 6 0x39a92cc05100aa159292bc5c50a0549564ad8a3100a6062a929c5d30baa0fc2928c277058d493e268802ca49b144c28885950bca07ea124c5a90491492e025804f0ac9456e919915b249348cc0fc81f7035612ea923d0db1031491607f810500591f963df87e4a1c320548708816a48719141a45241925e225291fc1dd209148f63e28988a477178c276523983a607da91bc489020e143a91ac2a11db548ce0e781a703e947468e88454a20b073c882523184ee0b2a917c6a1010621444a6522da29619548a8522b839e17a2914c04301cd489e28c9225897e141a911c0c91bb948860ba8eaca43f09dc1f5521d8f9a0fba8b3c1ab22cd41a629684bf08ea41a287ec52d097e43f290dc5ff0c5548662d784b8a1bf183486f48ff8c1a11d447f4fc7864a10a41fe8fc6852f41d442c42918b0a18a2144c29705120a447b582a91c050a26144829f053a381a148c2910526386214bd2191dd6379414b8ed4a43348646f182a31db14866146828b1bd1485e02892158cf60902909c053216948460868156a41f23444c791509147201c4518620a41b1a343458598a40f481c287520b8bd61552904c52d0fbd481e17b850ca3ff453433987f09b8b47fc9038dc51fa1481e1ab835b1e2147fe79791ff200548163c6898993121882901c7e31a7548062298552a2c7458c18751ff86a63f8a8fec27707e147ee13f865a9b8745442158199064a1e346e1898ea3f30664467c32508561e348a588cf074147de84888b0a3eb1e143f851f390961b7a8f8c703103126264c48934832b181c276418f832a005c0c751ef8b6a47b635784b0816702cc01644c7a0ce131a8f5c1170a2947a63de8848a3cf18fc47651e58e0a14428f1c0651285478602490b4a3bf1c0c81851dd8e0214328edc76321e147662298feea3af1a246dc51d5809a0902878c7bf21e1474e49588f508a9474647b8894a39f12342cc51cd8ec605d42048eaca3971e34490898ea393114427a49878796236c4c351c7815603928e2c7d31035470e240850ca38345343f751bf897e24928dec78f0ead160e2c18597038946ee027846aa373179427951b7809e46d633c846ea36711d484c51698bd6166c295845322d146c60fd91af821e044c016509f8c7e427a8d6c8270f8e46ae3c8881286870d0c3ab51a98f1a45928d3c67d21694696486893aa3471abc25c84b50b26435c53551a18e1a1c2419b519f888207d28cec90d1322201a3efc4530be61f7c2a9519b809e11b28ccc60f03321e3448089931001465e28190d9100146562f184f4a3271e74220881aa32310ec8c6518f803a062a8c6c7d31029462e8a685e8a3131ef440051878092010c2785185809603928c1c4cb0cb546062e28800a2ff0a041f848ff8af623fc24f49798b4e25e28bec6b50cbe1a8436f8931129145ee0e981faa293008c0c547338e1e1442250c4a10aa31ccc2a841a9835245228bcc4810a1d45de892914d0fe545d626684eea2e711d42825171809211aa8b0c0ab01d925de2d89160835f06bc4bb516f8b62246a8b6d04d0aa145ae2218d92a2d3154c35289370c4145762f9845322ba154a8b3c1a7005945963de8802a2b302e40165149867605a289fc67908d9449e23a8508a23712fc2825105834e05a2881c847125543f638a8502a15b17ec3df84030fc9428e02a867d0481426625f8502a127256c847c05308d941ce82780cea0df132428750698dd6140a82ec67508d1413e0088858954b1204258430186022a926bac09b1317011402485649303019c2cc497f88ca256a4bdc7a50b3125e62fe862892ef06a401649758c1a25fa4b5c6a721452596223906892c7085c84c43ed888e0fb24aec66d2159254e30c904e884720ac211471d8d061c724a7c29b212511c61018470845b19c4116409f8c32027a4a2c21f22090f6e10a83da8e9b19a43a6494184b635d21bbc37720dd24fe10c908e9267097c82e48eb842641ca199c21906650cd610c833484970854125424d842a0932138c21704e109b610b826c84e7085c139426f842e09ba13ac21704e91156223845488af111c22b4459888e1162118c2130461141630685048aab150c2aa45518a8615422abc5430aad188630586209007183c40141ed8c2207b2402c60f1009200630788009013183c40445098c1a1422281c60d0a05141e3068506845f084c1174229842608a246dc8eb11b5249e49f8926920324fc4804881927e2202008c9750021213e4ba884e91df25ec477488d92f62232498c97b12a5241e4b5890690d325ac43448a192d62282490c977124123264bb88c892472604491490593022412463c981118d24964c5892491a7262c46948e991d22592497c8e9129d23de47488f690cb24cc432485192662142437c96310dd18fe4bc863e907725e441d492d92f22572430c97910c118fe4a0863e9257251431f45cb9262172a494c92d0b95249e49785ca924b24a42e549239256172a2bdc9250af52486491857a9203249c2bd4841924215ea263c901098d00464208010a17f182c85f507b86e61d440b283a9069528162d48603140941c60d081f4900f183c40345638c0a158a218c617086140fe2db912692af08844ab4845807e2112501c217140540ce110907aa063185c81f42418436090211fc21b047d11a6225846888df112c23747578a92) (ReplayFast.packedGroup 6 0x3b341308d86934726e410081ff134526e64dc820713314c8e1008998a643151c22687af0f42166298fc223055649fa1f1c3e30bd10656225844f03294c76225844d012a16dc25951d98a2e47628eec44f089a477298dcd611b3a3bcc12b8f3aa3df112c22691eea63316ac2b253178b72151c2268795034a166298ac9ab041626da989c9e308a627a24a2c0af1289040608084d10a1d4c4641591aaa1fb11d42fc85a508a605c42a9915d1226242487e530f8b361882986c6e50d321d0a2b0c56108dd4c2e21c918c99a711bc2764c7799a60aac1528c76a5ff2c8c571842f16194be61038a06a5c71bfc37c865aa12b0ef497f4cb78442087c1f94cad8d96196a637cc77052a32da604c05f212924ce10a8932845708ac19a4bf397e631bc646825f17dd2fce6568bf304b23022656c25704ca32b28f1c14d23c543be03280968aff16442bf81c497ef43bc5fb52dfa4821a7a669ccd3054231fa965c6771a0f013411e4c1d855a0a5460e4ccd982e0a6c639426f8d7a09ba659c74f066931ae1318c4f853e2c12611c677169f011c11e4b2789c62a9a327c54f15b5103e2728b4e849b193c18d8c23259609321b9c2011419093632792e305c20b6416982df0636308c14383510c2e18641b98b271a1633346278d371966280c343805f114e22a484d88e1049a0e5c22292df0782103420781df18d60dfc6834373984617342ec87f318464b8c1b992df076e4bfa978c5db0bb247f2971cc230bb2173497187f525f20dcc68392f0a5f3308c2ec930b0bb60fbc97c530ba5c6193c18d8c230bb2173468c87f5164d4c0e54692ed840e2b12971c64f0636308c96552dd84f609e412892dd04a543be8778c0904c23232877c26325c51c4617c86930e21317e349825297ff00dc8774a5b938608044db464f8c9e4c0c52d86170c32317c9768387077211145ff8c82a5db193c9818c2325d94bfe30992fea5db185c309861907720ef422292ec98bf193c98186170c32317c66b52ffa5fe4c269848ac5040a2972984c1fd19bb080453d464f8bb2308c2ed827707e60dbc16342518c9e09440164bf798ee2fdc1328cdca60f1a3c129530580ca018417e53039846176c2ec842723fa4be2611c41525f2308a980c20117954bfe309861925fb2be4546820b14c14bee5c88201156d4be61dc8d158c2e186468a92d925a74b4c57f4d158c2e18645768b871a2310b45bb4ca586da0ed2593cb2725e1308e6528c2299d307748884ca5882a186430b8c5f877211124a7c669129d308e61183811905308e52d828706a20e0c1b6838518be33a468a803d0e9e05743378231111621ac41e8333072e308c66b8bff84c609541308d11194a2ffc97bc68f197f01941294c23850e16342c785910afe0acc1608cbf18464bd605292f38d6e09c2978c6130c322f2457e92ef84022b22976ccf918be077c52e8a8d040a2b12975cac925d3082c53f52e384ce2fba471d06b11c506a60bf81a8964f1f6c9748b270c2e184c97152e98fb6207c59352e78d6a1b7a972cc7f19a6095465052e3904a2f2a901d1f70629341e9018d070fba342a901c7e124054b8609b8316974316845d052df8bb6176430b8619088a09dc1f952dd8042196a96dc20115c54b66217842b15dd4b5e0ee80caa5ab017459252d388522e5a968c0a704e14b3e1068af8a59b126435052cb8bb2185c30985cd10721dec3fb52c98d7a09c2963c721258b1a0c35052c38236039a960c3e108894afe02f8b24965701940164b278c2e184c5e78bcd10422f1a592c68704952c665958b270a322c92572ca07143a07f45064ae195c62a661008b1c95132c7458c8519162d299e3508a5f925e227a52dc3bd0c26297c5338a5b1531297e30c8a5f1511299e0fe8a6694bf184c30c8ae50416297a533c20114cd296e1028a5a95272b841008a92a57b00e411452bb8b6a16e404d52b98066409a95bc039204d4ad602f8685212b0c4c84a824a8c5f18bc31b86dea567020c958c8f710a54abe2d9891aa55b1d441a5525d8086051c92e52ab80c606dc94852a98b5618143bc895a890f1bf4243850ca54f180c264846509d9462e303918aa54b12b433a804908dd4a8e2d0851f0c414a862d085ef0c41433632f90cca53f0c7c3a2529d94e6281453a529b8a4a1bac94c88010ae215e431091a50a054a664c88993121a24f4281856f0c4141a637590690f1a467294bc5ad011e06140e252958b4214dc4c452939c320ab47754f43809219d4256846c9d870ae402680ec9b4b181430390b49af719e43f84d619af6098c12e82671ac135ee6d2826504b235ea6d2cec31ac935f66d2826504b235f26d2cf4304ae3692948c04501354a3e0de818ea4ff49fc70382951bd149fe14d927ea51b0524287528b802600740c6528984b209747755287a50e0a841528f04a50f3bb41558f9aa50b096412e8eeca50719ec11d52819e1238b414f8f9ea4ff0ab476c527d809a08e293dc01901c949e6772828f1de949de1ad8ebea4eb3bdc1538df69d87097c7614ed79dae0a5414d8de69daf3b5c1568e04a4e349c414782951dd149ce0118192a4e33da41508ed6a4df256c0c9526d8096064a935c5f901920792934c6050f061fba933c81710321e6c6dc52658bda1882931c5ed0a621882930c5ed0a56188292fc04f24bb02ac073525b815e))) (q (ReplayFast.packedGroup 6 0xadc14294718ca60d324b2c66909ca2592a37c0310cbe1394a36c49508a951ae2d8882d0c5151a65e288231781519e5c188251709274e1dd89d2a8cb2e5c3758b92a8c72f0c4108bc4a8c32e9c4108ba892ff1df42d5897ea417166c90543438f320d0a900c59d24014cd60a39334a66316dc9985329839e4ca2891d12522454b7610e92dca8bf18143f7496b906225aa4b2c03b12c94a564119294a34716d48d144a18b3a1282378c5170de10fb601a83ec9ec7208c7b150fd8a3643f2a2ec4cb0d95516e3bc8a04a8b329144118a40a013402438a9006a8af1aa424184b0a8ab10e48e254538e064c42594c2a71bd1288e5118079165151460288240a89f09dc18c82caa89b113c22584f4a8971f3488454498a9615241a554478b0e143a92bc8070af2495aa22ca7f104a29f2a21d44317a220945e75443904620845e65441904229faa0fd04705c65092a03d41f280e2e92a0fc537283d50fe2d58c04a87b1abc25a543b8cea1d1205cc4cd017150e62938b9ea86350c451b853d174950de773829b1bed50d67c2828f1f4950ce1fc8b94a86314e429b8a40a85f17bc187542d821a50aa479c86f11e550ae2648510a1f3185487c446788ce1592a14c4c923c94d8e3f18ff8822304449b1542791de2522a12c4c92385508e24093eea843181c27954078a6e501a6e0cdc11e3e095c7ae541f8a4a2e7aa0ec201136542962c581a32149506e37282fca4a30c649285419880a49aaa0bc3f7083249ac180519d8dd6467484c5039a07207b2a0ac31906014d76298935ca8272d3445e517fa1a245fc016541187fe0c02a07c6eb1581093e219824ea81b05c42aa540b81760562816d02d01d915ae518856b0b52422a3cbc797102911f623e9102a81314dc2988b9ca80f147c5dc540580a2064a90fc419243d15860298560a80723a444f54018aca44fc518536988664da29ffc05104714d2e0bf934aa7fb0c6413b82f8a7f716dc0c28056a7f30c640a753f78442087c1f553f59af642d287dc78721f54fce3e39120a7e30b7c40d53ef821a1c1428953ed977e080456153eb863e0b3a9f4c20117454f9e30a84c9254e121c82885e927cb48dc86853e388ea145c24e53e1817607929efc201157d40c621c9030a7bb01ac12953dba2f22eda9ecc281060544d60da913522794f5e025818ca7ab0c7c18053d3841629c29e8c20115794f3e0cd81eca79b24f4951483f88ce13ba036c5f5107d01a60368068a79705540ac80ff27930184016534b83aa4d2a9e3c82f0c594f16044934f02a94f0e84086dea783199411844d3866a18cc1184463a05a134a02bc4631316492c92c8056a367145c8d95397922e4e5a9dfc0e109e14ef622d84b4a77703840ac53b98b66189a9dbd0d10bd14ed626582830d954ece0558158a76309dc16453af8a1616629d6c16307e9446e28c911a9a2310bc68853ab897e2d8a9c0c1a3270129964898919113a241c5328802a7531e7c59d53a789024ce29d2cfdb1d6a0d6478c53a3897a248a84dd09b10b144e62969138a743422c163539f87e24e7636484d2a7373fbc2728e2ca3bf10e48ef43418b4e0d0285dc44d21754e6699c804f09654e5e3ce843f103520fe0b9883ea72b1ef43df8b96a72712fc2a8539192660174113538f90a2020a9c6c7830fed43c6026936a930f261c878538b801a094a9c4c2f30a2929962e284e69413299403d8a08a34f01548d34929924224a2234cd7b08d14e1e1c3938580a208fa9c1c16306994e0624290eaa6ff2d2c2f4537d8436087c162437182c60dc41a5537b80fa06d29bcc061012d4dde33d82bf1a0d237646e840c81d30ad407453758f3a20629b9c51924c94dc6083815681d302bc074536f8d8624a213ec27d07e14db65a984b4a6d719ec11f536984ee0bfa9b3c70526cb04342885363822a00b29b0c5e50a1d4d7e11982cea6bb14645dc535b8f7a2622080c48102014d660328098a2db14ac229916d0c4129362958a4ca6af19ec3fb5355931607129a9c2850c8609029a8c44d0a8e16629a7c0d701ba00b25a2c5ad03022d129a6c2dd05b2206a9a5c33d26854d262be858b038949e693c82a1052a3dd29a3ce230a9e376a9a2c2a705363dba9a1c19f02d14d067ce82ab1ddd4cfe1288252a67b068c0394feb863a48427f2cdbd201e099478c4ea59d4a3f942a78feaa67712140395339897212cc99bc67521694cd6030804301314cce4c690e5079515462a185f31245021e2a8849a810b02140008086a44b1bac40390d924494cc60d1808d0389444e21b9112852307dc0fc85d505214cbe2ea8626a65b06b421e81f8a657189c2c085850a1e17940f952018be6480295ac25d256948262ce92088fbf16743ef515d8b3a4572128c21d04a14ca60d381f2a537185c94d530f8bd64c3a2b0c6790ac13b0e0578ec2a64f011c11c519f835a467a116c21304591d3601d874c86ef08841bb52178726485a2b1c5a90ac5495e37592571009493e28985110912493a3cbc79b0f2e36e445e8816a1d7151487553258a3e11d4281531b83a607ca94dc547089a16e43c885989ec71f1494d4ecf8ef61fc241fc763107e1552766c5a70bfa256a6e4c44f089a35ce086850e937326e46b9825f04ca3b3a0dbc1b70b31361e7db871b203135862f387f4937337247b182571e4d25066b0931b1282) (q (ReplayFast.packedGroup 6 0xdb41a45101809e4402a67c675233509d605384fd299e09d2433c7190d0e13f407b86f311d2219aa8cc05b006a19a424994e102525462858c217014e016c41d48f38a9e19a40ae90b10db623caab1c5ad12b5299e12f8a66aac3010c0a691c694cf1a1424a80350cd2528449986d714cd41b601f906caabf018c0dd80969967057465943b381560ecaaaec5930f71556e3dc87952ab31e3c1a54a8589ca153c54250c18a9e00fc0ae874f06ba4302aabd1af12a5555683580ceaaa71b944035547aa8e4802aa8d19f0bce464aaa7c1092659502e8b38598a093502c824450988ea148c28448c18b722302895c7912255455e21b9156a3034604992554d8c0e53a2aa5c1710aa5552630287790fdd551e4898909236546363c8918c931704248ad924b1316053aaa2c1d30bd150362fb940c83131e448c840578312015aaa1c781287d550600d80e6aa7f060c51850f7a1ee0792a9ec78121fd54ee2e78598a34346848d655398ee21df448b553788a63ec2a9ac82d261554ce2f285d508be037c27755318b6a12e29c2c67b270951b6331946ca993074c3e9843b07e1418634386bd299118de853886b20c218dc1ed552faa5e3b2c12f8dc0aa5f088c1328dc09bdb00d46f6552d8c06116c276552b8b62457aa94d4ef0e81549e22181171036178c2f385150b2a07eaa92ca3f10422912a91c289058a0c02a90d1af05d648ca94dd29b13fd547e2a4834caa3b06840f9551b8602546c58f830b143d546e183830914813eae7d487151f55546647b88530101545e092811f1a8954560d1898088c7118c2f4551384a606ec0064dd185363b526a7cd4f02623742852c19f21491a2e345920d184a54462d5846ea0bf1ac43ca905eaa1f543c38c87151fe9543e7fb87291ff554360a481f29db33b6415082951ed53b66775828f1db1542e39d94eeaa1307440f95507811a024c13ec02d21a209f2250c45309414db6357936d1281541604480950376473a3b9c65b20a21dcc19f91bcaa0306f4a805503857a4c9aa80c04502964de2a7fc66b055a4adaa7ec66b0cd23c6aa7dc1a1263553e6484889d213253de2bc8800a9eb01140c95333864a4ccc8a843cb8f7e100c0e583caa9e3074ca7854f39062521aa78c437208953be21187cf262153b613582c8930f1efc19283fd130d53ae78882951f0d53a63e684190fe9539e42388aaa803262ca0054e58f7a207c400544381b6038c01651d3835a07d2656c44723a52dd65ba83da8c631e4440c422b8c6218f411582309493151c2a485dd0bbe32b2511d443178e2f2c40f8bc894132824511807d00ee2922504ca091505538e33a846ea5a31adc96854e189be124c22a54df8b66457a855c54f20da42ac3b4453f8e3213f429f54dd8b0a0ebc7e744d3914e41d445f84d2a5db0af41c0823aa59f02941364fcf801e094c03785989e030d944754ead81ca02b40f94ea19746148c5db4e9b9d363a849768a0c9d4307fc1008a3e9d372a349678a1c9cf7006c00a80989baf375c73d81dd03be37f412a8e189baf375c6ea81e11ce1375e6eb81e11d1e09547404dd79bb609546eb4e6f9cde3f3c74d836106a63a8273dc1dd03be37a2737ce6f1cf63c3c1ae8ef89cf70d541b18f009cdf39bc73883571cf53a6e7e78e9b06b63ab27e7c36506be0d647e754db8036005404b527fa4fe0abc14c8de2a9b31c6497343b187624bdaa6bc14d00864152a6ac1c3095e02720bcc15d02f1534e3a78332845f19bc1b2803d045d53460538a03299f03dc43288aaa99b005413c823ca997227c45694c98496002413854c7a4be497425954c58bce07ea92bc42f20d1481641092048a0f227448486eb0a0e07ac92b54c38e0a1d1a9fdc117265945d604a85b70c06116c12493fb0966060485d80d922e9489628d9224a98329eca5fc20d140d52f6516820d16cd42c60ae854f0e9e05e4858876a91e705e4479845882ef05740bb4f3d84ae098479e54bb95d628b41038b66a5f3298497c8a7aa97352e4a5d8e7d06aa3c0aa5dc35f06a63a8aa5ccf111d5e0d647e854b79b6e12547f954b5890612da1bfc37f205152ce009801d03264cc28cec51b233952c61a3895702ca0712a57c16103b14ac63758506a4431d8c9104adf84022b7a5eec5f90bf62f727d7cb53047e19dc25b4f5b8cc6125404292b108a911f623d847c9b7b3ebc7ad825d04b609548078dbd1e3252b602394ab8cee08faa54c54b0a8a064a9aac5ad030a4d52a53c751069152960e6819b085207b29c2c3932709528e32f868509321ca435054a18cc624cc949c45511de2262594d2931651527e03d852f06f543fe2d690fe80af16a402b549d8d8e0a12a4dc0f31ccd33cea248cf2886b042421a45079212227428354998e021f1c988535386ea0adc1eb9473069a008c9a9549787124daaa4ac263256d524e02f824aa923019404d4aa783c62a9a949c2ab055a0a8470c4b2996523794157929296530a94594548f8a9e0d945b7548d8f1a0e8aa45c31b25c61d0aa44c419289d521e20d8ecea90b18342f691bea90718143e387eea90305840c5547f8a8a15243c444ff8ae613fc49145078a12141c2bc9180a657042c99585d10baa143ca3ec59503e551ee382942ca8f306840fc48138fa6204aa3bcaaf16ce08045755475802e004c1a5864d04a551ce00b801507ae) (ReplayFast.packedGroup 6 0x1cb4ae1c61f17c557063ac857d0b12332c3dc91250d561f7439d89f7149156feadd87590bbe173c3f755bd8b9e15f431452fd892a4bf2addccc906020aac65d95b9055a306cadd83852b5e17842c595bd29823a6c02191c703e553065fa8c550b1615f40e281b329822972adec5e10b1615f4a86814d038a2772addc3850afa10943f488d4ab7332d41508300ab6f0d441b295af18a956d61e08420ab671ecc66555b18a9e3322042c545009e538c2478cc302820212ad7c04b295156b62ee85450b9e13cc23555a783e63a6a9e4c0430a8e152c05593c8ab4b04a4ad3412382465692ad3c4df2b4d500e34392bf28061bcaad5d5ab1c060a6470c55ab855e0a6c7b54de3854e0a3c1508de297ab14e429e8bd4a0473d9c811825f1b992f4e5e985350a62292a5e9ca470a7a2f4aad4c5d10a1938e6ad48e3909c6404aad4c4df09ca38fa1f2cba708a62f0a1f1c3e507c5569602f95a4ab4f5384249907f122214faad2c0a310cd568e71882ad1e19559641c87a90fed552e0b1818ca94329ec9a3ca3f04122b122bbd3471c35115e24a845689ff15dc27f4ce9806e33a297ec03529413d6e01a8f5aa3a301048e850c1856e4bf2824c831209119b633690c0810f17cc043465588561952a9ac59f2a95538633494e0a6e3022c9b85495853e52524ccc5ed133111663388458aa4f0a3c9684cb386ba32caa39c3a52ac937b603a8deca81b167ca06506d8cda41b2a17c04729210dd61ba947297bb17c45ee4dc99b9217aa9f5c047292d4e7615f92ca816f02dc9ce497f8c0625fa8eed1dd0bd5448e2f59122a26b169489a51db81c24faa86cc821285d1e7e2fa91da849f1e7c127445980821162284c80121b21422a6ec1a1252e456aa44c043238d0d0e3ea83428dc31adc05288ed11ea23dc435895910be09cc370840301a5474633891d104595216028838704714c5e3359026a0672b7414b94fe95bb00e42718123019d0de61bc83d902ce40ca52bca57041e082456e4a5794ae082c50c530986b20d7479744678c06119a97ec381217147be8f792fd1de2097478f52fd84b209547db51ef9eba3ce41318ecaa15719b485550b9847608e432180150509334e33592b890c316dc04981c481eb03d4430885493cb077485c49dda6124bf24cbc2bb0bfe40bc66949058e1e549a2b2c59b10910e4e4ad83930ac9076e8d9890b120a17e425f860d08a6551c2a881db09cd17ae2f589c3290a265ca4489fe932f265c98b85ff13ca278ca6e851b0a2e27d48f789dca9bb265c98b85fd13d226dc0e489e50c1a18044fd87bd0bfe278c25f8551131a242ca6e897713e9537637590990af2539298bc99713ca537440e883713ea184cad1931720b64abc4ea89dd24ae278aa6ec62b132d52264cb87912a69265e4cb89f08bd752244db89a10bd62764abe8209135552264e69484a647165ca6e530b8a3217b42b885790c42469484c5231926a4c3a8a9c0750d3244f252dc5ed097e4a64a7c8801126a15c4310499d883248c24cbd153132d266e3c888272615265e52d89972646266a4cbc99d14b655f44cb51818f1a46024d7c6eb0f1a20024ceca5b0bd626bc106899ca3031bac8c04a5b94b652162f589d8a63f1a7489e53198c064c6252dc9cd14b54c563c8930aa6271e444159190a5370384a44527fa4c646948d9523f81e24cb28b6cf87051e3e9a4e2c9a1135608244db49ad835a07e24ccc59b22d917ae2f595a5262a27c24cbc997041626624d1c9a3138a266c10689aca40b4c7c93f45ebab4a17ac4d089f122a708344db49038ada248a2f5d5a513ca569c4f8844b240a27ec95489e90a8626dc0e585eb12122274481881d032a278ca4291b30f761f1437291ab13fd240ead485b922a606844ea9151253517ae4f8851f13d217ac4818913032a27a44f19313247e480298ec5e70fdd48164f8931d13ba168428f9205136d56a610089c2ab4f4c744ee52058bde1efc2dc82011386454c0d089d5253610ac90255a58b62569448d89e2ab4b25dc44489f50da627eaad1c9ab03fa26da8e5c19923964542402c7c50dd62012ad0c7911056252a9a8c5ad0ac9454e3ca8619035a4d425f0c5df0bb21662581c5a122a52966048815881e7296458180f317c135862ea8d60ab3f0c7474d5301a6022bfa8ffd1ff0fe9567615e956e91d318144ad471d8e3a23a445648678d6a219a1c6c051071a08e2263c2b1169d11de23a8477098d18e62ce86392401566ea4b87b8ab33365cacbc12b1aa1450e23a8453097e4f8c8a18504ab2b0e3c9b551778ec6482a824d17708964aa2420c60d0a2e11d42a185f308a6210448f890511f241228bbc5ab22ed564e10a8687128d490e921823eab2335a412d8ec6ab1f06cc6db558d8dd653e2ac5c1f30bca352aac4c70f2359561e25c84b508be42eaa14c117285156162f284ecab07110ca3cc10928f1061e0c39542ab030684abfc10903e555f60d09112aaf7045c4e55579a21e4ae2824d3e300ea4122abbd2592429021e2ce84530a2e11d4043522b8a9648aaabac0df29c555ce3ca85988cab1e343e2914b0caa2022ab8c60720750dfe3a8837eaadf0e3c941546d806a51b2ab6c59d0aa9475e3c8863123ae2052ab5c5d328d51bc622986f0a2ef4aa43bc86051af645daab4d2830fe118e631c81b4aacf2074897556587a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0e05d85490a960d3465c8cbb0e6a0214638889115060b2ca424a838e6a32d465d82a3017631540f182cb154128966628075010a31c42c3857d16a6330425b84951611286e24790888e6b02146388735057a17842ef85490a96286c1b7834d069628861d283f0943702146388735057a32ec15f8c1b0bba15142e78cb914360e1c1c48c551992078c3f1866d0589286e0428c710e6a0af465d8cb911220afc60d85dd0b9e2d4c66084f509ca2d82448c08518e20d541ab8c55270a332239ac08518e22a1c6648735010a52146384735810a31c42f085df0a8a315483c8cc10a9e1cd466286772596421c9768c1b06de32ec65c83f303c619b455d840115511cd662a808518e241e4660854f0e6a162c2be81c50b0e15f439a8699096e2fd466084950a8a06cc5414735810a31c402385e10bbe15142e79497199205f462a8735264e41e41c0836f19821fdc65d8cb907e6153c3f1866d28222e6239ac08518e205f462a8047292e33242ef85dd0a8a173c15f82bd183632ec3fb87e303c62b6c2a782c5998208be27991a682fb011c2a2854b070e06f40c8408582fa31549c7808482fb0b146628665010a08bc11185e10a8e152c2c5803d02fa30dc0f98735196a0b24131812b008656dc4458895214e24bc3518c9b043a0194016934f1cf6286c24781eb258e32f41798cc68e6b1cd418d822e8e6b17842c5817d03e630dc2ef85dd0b0e162439a8c9b05ba331c28a82d9269a32f40f58af515f61bac57f473582fa30dc01e82c5198a0964342805f2b6e222c853824a8d471a14a49417d82fa33041628cc5010a17742c385cf0afa330c25884910d46010c60d84ef03ba138456646a3844608bc0428a2100c202620bec223045e02140be8cc9144200f41628cc50cca0a1c2a485450a96012433c90b519861354351823106a20d641af947f197232ec20c834c8d4702140248893112a41ac49786a3043a289464d46a3810a1a8c448417d810a08bc111817d0e6a28860a5814705911cd60be822f050e00f41628cc50cca0d94118889311ea30dc5108735198241b42488cc28e6b021411785e10bba151c2a580490e6a326c10e8065269e4562510c17d023608bc143803d058a331433283650462224c8358085029a306c05192d682fb08bc143803d058a3314332836504622254497888b214e05f46608ad114424b7c64d4891810a08bc14385470a9601849e4802d183602840674735858a33143428259010a012444a892f1116429c11782230a8a32d4a498c37291e11bc24788910e6a330aa47c64927920b2296fc2c5198a1a1412c8a25292630da512c08500920b1466280610132123c448872919852886042821d198628940968a20944b151c2a5808500920874032802d014208bc14382c5198a1994118889320d615140678c1b01b642d43208a2495a3021402482c5198a151426a9171216a123c320864919861ca42718c1b279230dc096889119362896042806504a6025c1db8a2c9123199412c86850d4105f61178287007a0b14662866506ca08c444988f5112221bc042854f108a41b424784d50a8a05f451e42c5810a08bc1438545254a33040208671058a289462a87ad1992153c51e83650462224c47a8871108a41b426a848f02fb027473d81b102fa030c9148c1a944b0b140428545254a33043388041045e0a1c2a581bd008a064404e8351091e08c4661889311ea137c22a42c5810a15149528cc10ce2010411782870446046c96f8c1b271e31545128cbb058a0d7c0a58231186e330c44980a309c25552512ccc3010a4b7c9c78c55183615149528cc103ba17742e784e109de289456883852b614e3e2a2854b037a01140c652df810a08bc0a680e125be330a56cc54f108a41b42958ad8a5bf02142a292a5198219c4020822f050e088c16384df199631545128351070a08c4664889311ea2112512c0850a8a4a9466087ad291e3322510cc370d474f2409c8c1a81e7123c04e40858bba161c2e7857d17ea1a8c66194bb186e04a4a6080850cea13b466084b309be124c52340858d462fd4510825719361a3c10e94c1010a32d4079873b14912886a608cc317ea52ec61b812900b6161c2ee850f25be00ccadb8a21144a224c28f938ea98308bc0428319196952ee5fa8085196a0b6c64d8257006656dc44590a7297503ce5fa8085196a1a8c07995b28d47331466194c117ea00cc13295b7112a24bc0428cb5025230dca5186a2a9832fd401982652b6e224c4288085196a330c24c808300b6017461b86a385b6326a042cbf5198600cc13095b7112a24bc04286a3198902165fa8cc300660984adb889310a223d418292df045e088c2a2854b0b0e15f416494e1198219d4027808508de4ce40d880e1031a5302351c2610e6a126435155b7845e0a1c813866f0cca33243d68cc4a9770b8c16d8cc725aa326a079c5e10bbe17742c385890b16095c64d82db269a0b7416c8c37198e145465e81fb0ffe1c5c079422f845e4b7e2e7857d0c4d2d462a784e516a1332e2a2854b070653d2117c301199656e43d98cc519861ca4ade95bb0bc2162c15582ad1976306cadb822f04b2099464d8bf505b605348f181f3077a52ea117c66f25be08baadec6850d06326c16e8cc6845f08bca7f8c55183656be1c195ae999756ecadc8ccb2b7a56fcae087dd1986) (q (ReplayFast.packedGroup 6 0x16242c585cf008e019401682e705ca0a0413c881b03f6317483c863509ea0a9c59e8ae9085a2d521dac54509a6314414f826304c231945f582e7254a30bc63080a3024219c4118889320d618d4067422b80b2021411583b518a218f412a86608c7b08ac26983b518a20a7c31e8c2f06a208a444688b1145519861748c52876b0ed431ec05905de021227bc2550c790ed61da822b05460c1405d84f68c77097435144f787ee0f261678300876b08ac2698059010a15141da82870792085427b8c3118fa0db463c80a30242017c0ae863b04b609745f68c8b254a321422384e520e518ee051863b10aa33a231dc05f042a429c41d863b292513de143835104aa08a4445888d107a22c45158c3f06da0e1461d8c4d02ba534c1cc82ed18850f261da828704560164042830501760b3c1c282e918da32c461a80a31e02224c8358add19510ed61158059010a0ed41748c6d053e0c021dac22b09a6016404280bb0bba15142e783b504aa096c12e8c7d19162fb41c292a519220a9c1e443b58d8a087c1da84f7189e31f227bc0bb0bba15242a385450b9e0e146278c9119161a2432d82a70cea0f2627a8b5119090ed61a88685076a0db41c283c918d630c21e4c3c90d0a524c44c888d292a31e4648815d09ee0bb464043b598fa30fc14f8229221e524a115c059010a0bb41c0838906de0164042821f0d8a210c1a885890b160bbc17483b5108e0a8c3308ca318a6327461a803703c60f0c11591108cc30a8c2ef85e107de19b442d86608cdb310c687866d04ba426c351485b83c6216c61d83c307322aca42dc1e3006e0a8c888885b20d6238445b840d14560f0c12e8cee908f33946828c5b19fe33dc61f8c9f02ba13de1cc825d0d4613dca6948438a92151c34486770cb51986617866118c919b667b8c5d17fe310a330c1210e564ad231ac4e518c118ce14f82a318f90cce9e082310cde34c202cc05906da0cca269c039006e31421e4c6650cc23242199c33300b30164146826b060a31641e48ce503c633b405d85dd0b9e0b2c2798b26879300dc14680a50cda0d441c0838518f233c43378230866709ac18280bb06de548a115c8e3081901661a8828d00b20f1c052826d1152238485e4059851a02941a8822b0792134c01c805918b631741c28c690cde08c4445888d10d622c49648c6705e6314c12a8b5680b3134c01c828d014a085c1a8815d10864b2445388ab20ea22fc114823104c6095431986350cde0ccc423839700b2230c1c288909187327c9838cfe912334c49838cb09087134c4488039051a02941a888c300720a34052826304aa32ac3d6884319612246269803904560f2414680a506a2224467b83851086344a448c4d305e62242461c66d2579224601c828d014a0d4468183851a6a210e33782310cdb19b444944d389a6314401b828d014a224439ac28d25e918f612e8c8a89a70e04135830501760b2c1468300866b22fc659422b866a0a3405283510c7a00dc0ae822b04da31f44538385117e32cc648422b8456134c139463d851a02941a88c5b18a20e1401c8c690cde08c4421888a866b0cd41c08c5a866b0a3405280370e6a057401b828d014a0d4419a863d04e6224633688aa90df0e045fd484390d609b239ac8c30cdb41ac4f2440f993e32c41c78c6c82fb02ec2e784510bba13d42a28b5117d505de84680ce810b02146388177081e05f41c094ac82fb0214638840f02ee1cd465a85dd0a9215142a585cf198a19b4660817d18364fac6648ccb070231542a784f509ca2cbc5b7825d06ba326c65c83a7069519b60428c7102ee19f433682c310851b8e2ee85cf09e5103e0bb8735196a02146388bf50702103c0d886e3198a099c0be8c1b026621bc5a98cc090df13947ad46e3810a31c40bb838117ea1cd465a85dd0a8a173c33b87ad2956332484b8b53270e004c60d8cc109ea3154272854f165e2dbc12d835d193632e41d39306881f0214638817707022fd439a8cb50bba15142e7840f0cee1eb4a558cc9212e421c5a99387005e306c1438cc109ea315409984e50a9e2a144228b6f11ee05bc42f80d4881f2fd439a8cb5198a099c0be8c1b081e0a1c32f872b0cda330424a946f09ca23d44ac894d0c5e1a82336c08518e2104e2ee85450b9e08ba207ccc502fa0214638817707022fd42c3857d2146330425b84951982306c39a8cb50bba173c27a82a7081d05f60428c710ff205de0428c7102fa0e1c0428c7102fa32ec2e785df07121fdc664836f197205dc62a42c591ba24fa0bbc1df0e6a32d465d8177010a31c415287e30602199c0be83510a8a19b42098cc111ca469c42584d501c21b8c50c830d153905de39a8cb51976306c151817d010a31c40bb823384660c020bbc5450a9605dc0c68cbb183631540f185cf02fa021463885dd0a8a0e2466482c50a9e2b0a0bbc735196a32ec60d82a302fa0d440428c710b1615f40d8889118aa00dc0f1836f197205dc437885b222230dc0e280370e6a32d40428c710436151c2a58061005a02844f2489182fa02141c38c7082fb17842ef85490a9605f41f883f3074a0d2a0bec5490a960d3465c8cbb112215242a5834d19722a0c60d817d17ea0214638804d0e6a32d4a558cc504ce28920beccbb112232ec0428c710bbe15142e793eb02fa2d4c66487f718aa33043f1854f16e1) (ReplayFast.packedGroup 6 0x179c5778a710d47110c8384681955e0e043e98ab707fa1a0452e89b713661f1c20f87cf0fa2177c2e986170f2216e454a86a30e421d34563842322560eec55a832510773f2c3818819107619043c4883d1df24964a4b483d84b2098c79f82d91f2920ee32d8fcf0cf63cfc12c8ef88e9b1a8c3408a5d155e0e043e98ab707fa1f1c20f85d307762ad41928fd1104a44bc56246a38d02297455783810fa62adc3e3841f0bce202c39083bb0d451c863e987cf07760d22351cab51f8e41c454646818ba651ac0d885e713ba467c1df417382e62b0a319d19f13b90e061c087c715910e0634084430d020e0431946818c661f1c2e98681179244bc3e38681105a2f22340c7c70cdb080457e46618cea19cc4ad464f83fa2bf2319c6330f8e29fa319c20b0f8e55ac5e44547802e026227bc3bb13b90a26144830089a72c3c1928b12845708ac7a6440fa1d207121e1c69109190ed62fd81cb21ee42b21c0c5e720e10cce02894aa858b365c14fc25f1f4108ae1328ec684533d1c7cd825504ba096c7828fe9295a36aa10cc54b2a3d033e21b91b080b30d4402c80cf09a60a9c10c8229111a22c4970822b0e361cc4694422f8e8e2c7a10cc0cf0456086464582a700b2323c39086830cbe1ad4436894912621b7c2718c868433033c62881dd060a033c153822b0432134c02c8c8f0d6a1c6c1178c950602106c1c28c910fba2a72117c7a91922321c333813b09c64f0c06a421981760f22067c3810176173c2ee841309ea01640678c5b19f613940ee8a96819f02ec20980cf02fb138c2728d1a819f02ec2e785dd082613d402c81e1152d016615380cf04b609541158305017617742a285cf00b2314427b8c8f17da4a9427a8c850cd213940be895520fe21146488385059e2a9c63e405984320fdc15380cf04ba096c10a822b00b202141b78389045e31946978cef1a62078c343874f0cd908be2e785df07ee1fdc05d85dd082613d414f8beb181a078c117429f8176173c2ee841309ea177c1fb87f7008e308c10a829f18ce318462c8c690d0e1ad4223866902fa1d3c864429f843e151c2a5803703c608bc69a8d210cd205f44ac827920d600b48888061189908be10a87e30cce26ec56a84e51a3e33ac343871b0d6a1d3c8654219819e085411580bb0702316c681836f07121ad4343841319ca341467d874f0cce153c223892b11ea1d32067c0cf043208bc1518381193d08be10c80bb0bba15142e7822f019e08641118c53006e08ac6578ca70cd213940be895512b241fc8358845081e078c09b80d48433033c2a28c6d053e098c1308cab17e24a94653821909c232a210cc35118da314c01b86710462224c47a88450f5a32c20bec71b0d6a139436f40cf8456016404283510a8a0ed401b817d04320b9c15382c504c20ccc95288eb0786224c6258d1f20d6028c09084e5019d0f0e2a292a506a219ac475871b0d6a224c44a906b10961b7c2728ce918890cce1a88c0b17d20484475871b111a22c418a42c5854e0b9c6478c3102420b1445b871b06290b1609080a3006e41ac1628c8506660a9c067433389c2321a162c8650242028c2a292a517da016c07b84fd190d0866153817d04320ed401b822b00b202141628333191e322c39082e70cc230c2199c03706a2098c1c28333112641ac88882e718910b160ee83b4843305f41da822b00b202141a886330432190434783c303c618d401b85df0b120b1417382e51036193c6478c8b18621c84330c12110ae4442327c58b05ce178417281fb0a92152c1318c491a1e4444327885925ba41d402482310ce234721e1cc7d04c633fa162c39707860e9c1d68c79058a32021e1c39704c60e9c1d68cef1a1e0b161e182c48c6b18d41318261180d18d65f68267191508660be86330bc202ec1da822b00b2021418285df0b12162c17382e5103607ec1dc825300ca18d4167864f03c6086463e464f95462ab42178a8a8c6b32041308bfc843309845fd417d876a0164042821f017617742a285cf0c6a05f43518279299a41e433d84f50702341467d82a716a105f631a8059010a0e2410c8bfb181a0adc153907902fa300210cc6350712016404283b5070200dc05d8d0506de0b9c2098ce5187e33ec10c815d0146016c223854f107623b43a6463580b2021431a83b50c9e0e240f182a3043e15242a386810cb653343518c0d04f61982351c5470a96011c5954681846a0c02327c38903c60a8c01b80bb0c9e0dbc173841319e23134690821902ba028c02d9111088e413a327c5cf0bbe0fdc3fb80bb05ce104c0f1854506de1a0467587e30c9d1a06099807503c600dc18280bb0a8a08640ae86810a9e053c51e4681854631143f180a300b644444dd904e8c6b0ed411586810d1e18d41338d2f06de0e241c08cef1a6233fc10c874f0546078c336ccff1a62177c2e787f70e361ad43f186670dba26ec86446358d1e0ed411585df0b9e18d46058c0710de0fdc15181e306de0e245fc8c0d04321d3c3fb87e313764332330c54520f22aa42a78c008c6b190402c8085043e151c2a58660876b0164042821f06a2151c2a583b50c6a19043478c6504ce2fac330c04700ca08f413c802c8c6b0d4402c8085076a08ac10f85490a8e18d45f5826718ca0e0433b8c5b0cb60a8c31ec27b060118d610f80bb0bc2177c2ee85470a96))) (q (ReplayFast.packedGroup 6 0x38c9af4cc9aafa2bda4b2c86b12c9331e30394212aea13b2662d3bf16a6476a28ac5150bd5330e18e874a998309ec1654adf906250843a5912109962b7a65ec791103532ee06c91409973082c53c4cb594f2082c5614cb3978620945e04caf812a28a2655d3cd1325328e6518f0b055e37c2651c2ab055a38ba2e0d1970b82466264fc42d100932762d2807d263d0f7e1ef83dd016e17a264dc61906960d1ca2487552a8932461a58e6e86230c446b44c8f809a52aa423c221043639ba0b9c84702e62972643cb5b16d6100c5574c799bba0a6c7444c719b6e3c441328ffe98db38d414d8f8698d70cdc3f84c67809601140a84c6582ae010c0aa4c5d886e1c149264c599502510453d4c55a8c62efa628cb2310422c72625c7011895313e3828c4b8216144428985e528f92d5e5ab926c989317541f94c439cda0d8c77a4c3b8b5a06f4a004c3783865412549c3651f2d2a0e6288c7906ba3242269c4d315260c945414c35892a306a614c013003603b260dc05d0d0a48ba607c7cd07e52fc62278bf098171134227850d0bd5301e76c8c07054a0a6476a4c0785563b62601c7ad0fe12d560578b5497ff02bc1424bfd8b0255725fcc3892ad12fd65f487468d7b1d1c344874a84eb1af413a4bf1889a143c2f54be98e0a17ac9714bdf8c1a4e4a5eccbd904ba096c6a64bd99a82099c7004b999a8a37ec12f8e1e82a7054c177874696e3178c243914c96df56ac15282a7051e381a5abc023002e03b2584cb091cd92d5602180ec96a3011c0a74b3d9dce0a3c77b41bf803200a40c941b7837e52a40db4b31803a004c0c94b2ba35e4922574c5ad16552b6e56d8ae8965f010ca448eac9617378c5854b2b8c0a428cabb88e8964f3a1c1538dd896273dd41538e12961f0a6c1478dda83b3059c0ec4b0b96160ab46e84b0b9bca0a547014ae995d23bb2584c28f15652c06011801701c92ba614a8f6c95cb00549394adf8d4e0cda56dc28f24692b5633d91d495a30d241a3865300460a1255dc5cd0bb21fba559ce87054239aa182c305054249d23cdc70d0f365152556d55105ea07e2554c97903252a9e30387f695471e4440a4aa18f220e0440a4a9d8c82192c923433f867e1d5a54cc6030b56256a548c5b10c4d2a2e333909e930f109c4c34a85950a2b8a1e5d0e507952a1654c8a9495072b7c5484a2b88da15a2514c5b710f92896286850f0dca03c481c880889df17942ea80df021613bc024815094331f1c41387f493cb1f4c1fa492ba4b208e2269c4d31615080e97c892b041e080c57c45418a824dfa4e1c2ad206526ee0b094af082e064a4a6c94d1db60a6c6f5494d855a0a54704494b8b6a1e444158a28927f412c900492ba5f228fc1028a1c921f1c5497348eb8cd200ec22a48e58e2a45f2371c5b5077e0e143dc44e18b3213840a486e291c71994132902689c316642e7814909c2052c4718053038a189c08489dc91c7151499c95ac91c306cc04048c38c3e2f6a270c14b0b3213846018d1b063a23840a485dd0b9e13bc25988e3173a12546928bb10296300c16d8ca91a3600ec0a485dd0b9e13bc259862717c223944758d290e2e1ecc46148eb80ba046c344902b190e095c15694ff112641ac42880d500ff082c03f48e585b632a40a58c0311ca1a248158c8704ae2cc2472c5dd0a1a34a45ec86eb27e22f7a471c599063a05f447048dda7a22bc2270c599063a23840a485dd0b9e13bc0a584b30c4e2374270817d0296300424c8d1d029217742e784ef17621cb43d98d2289c3052c0a485dd0b9e13bc27084930922301c5d8814b0e5a1ecc60748e1829217742e784ef029612cc3138c2917ca309c24988dd973a2e8c2988ba4918705f46918c0f1a56124c5ce48bf852a0c0245ec76f0ead22de71f87291c8122a60189390913316ac2cc48918c0e13ba436ce3f0262371a42dc473107716d42594811851e049ca9391f70625202e92e8db68fa30b1c76c83008f770b9c0a747218f9e1f4448b92468d0336d43ee8db68c67082c0fe8b008acb1f3c3e888bd248d140605d94ec8853004c8c743818d020e0439087cf0f8e1f4c2f3841f0c66216cab58429101614041cb83491f8e15948388af88acb202c20183251f8e20ac40e85e70bc61eec2b2907115ee3f2457d85370a622bc4a968af28a0310a4405956b0c661a041dd85e7170208048388aec885355ac42d86330f8e1f4c20f868107021c84201842907762e0428086a384022bb2280c9d3077627542dc87910f9e1f443e387bb0bbe174c30b81a10b3214045c194670aca2dfc3a6865b0d1a120c7ff8b790d3a2c32280c791129510a631984290bce1a8a214c68107021c8420187d30f9e0e5c1a487c7083e216c1928ce719c655ac31981cb0bf6178c3dd883b040210a47e3890f102223647e68331124e529407885010a222eda41dc7d30f9e0d247e885b90f221f443e385df0ba6185c57c89bf1386209457d912b084620ec571422b845635fa42dc6330bce174ca3586a328ed18ce42d85e72ad621b43198a6e90db55ac42d86810bce21b2437c6d3178d21b64ee820b233e2e0242dc397077d215e4bc818e908f05d40b78a78908700548a4483d95ca08240ff8a608e9b16ac3a647218d021c843e985d328d608045c847218fa6174c390946b17211d36330877d0f711c86340820b0fa6) (q (ReplayFast.packedGroup 6 0x1e342e04b7f8b6206c40b782bb031e2dfc1048a432656246c4bb8bbb17662f3428d8ea9139a107a5bfd1430f7a01b45bf82092a9e28f25bfc7bd00da2dfc9168b8f0412273451e45c18dd611d42e051438b622f4448d8977176a1b4c5e7436986d2222453d830115f2260c5e58b67245a53c45c84cb396ce2efc0ba84191062512c3f88eaf175e1ddc9098ff309be3fe2400d22d14650da61b48801196541be3df884899672d9c53d8bcb178b2e44916898387762e0245dc43d034222ec9aa8cb290030da457c879faafa29ea1b4c3690f3e107c1dd8a7f14da0aec53c818f02e648843d58eae8f3f4b1c1b4c80124f616cc95e83690f3e0aec4c1842724fd260e3de85fb0c1e06844c18b5916b62d948d481cb0a86263449193b90baa17fc0f98b61022e4eaa4c1c98316ee41bc5bf4983a35248b44c68b8f109a23263b189ae8f3f2e548a18b6a86d32db45e88b87172e0c9496f8bc50f3e260c4648368a5bf17f46af92d7979e1b4c9578bb4a28748b45c249af8bf60c3a48acaed245a2bfa400d2d722ae2bac5768afd15fe1e343de914310021b9415d8af723d21674578891515f626bc57a92dda0b61204ad451438bf616cc8a152d794de29fc5368a8114c217ec3de89cb022e29dc15d8a790ec647a4187859d12fa29cc44e8915135e29f2837d1e90f3e15c4837897ca58f0eec34a8a60a57b2bb45778aff245a2baa93fd32f20e149ee5388a6d14de48b45405273a95a36da8a1c98d109a0c3c3b18af722862bec369891b15e532963698a748f3b06b4220879d1949496e83c84f0a49f05340e2433b82fe0cec88240cf83a6033a479c03f11e5492e012927aa48f40fc0c090ba851b0a341e6512f8bee17e45d64ce3a78a055a0a9cce301c2054a698cd31225d48d68fd83f0a45f243484c4a5b8a32296a8dfc82b237d1bce34386f2a15700fc855519f8f8a467a8fecc0b249d451e2269146a10b036484251f78fae4ed262ec11718b9243e32f890ea3d700d4ad244578cc6115a4e1c0a313852b761568adc9c07162c991464784be528a226c44d0c8d23ae3e98e0291c700cc47147d589ca23aa19fc7d5067d22f63c788bca3a7051ca4451cf8bee54d28e0c03529c1119e2d684668df746b437a86fb293217ac19b4477a7ee541a224c44908ed1a2e320868aa2ff4fdc8bf518190464602433c05f10cd46fe6059528a25720ac89550a58b2242928cfc42b2665076e28b81da95bb028c56e518f8b4249fa8c1c0752a5d452610f952080db167c03648e58d062392502d0bb09710e4612483911409262e27e94028e43110c39043838212427c4c5434187060d02887c31b27610d061c283409967069421e8cb2899f4414207427f8dee09fc26750e1a4964964164507d897e443a207c1a1114a103a81cc78d0f8a2334469889d07460f348a488088c8f191c32b90388a2b199c979907d0ed1113e226844f0a291c8639090e0a2fb1de4302883122cb1f343f75163a11e4cb28acc77910621fba8a4c24304d6506a515d43f1455450e41b8978a01b0e04a294fab9f561cac8068723201d45063bc8827290544462d5877d0d561ee2849c6cb28ba17448498a30a21f145c8b950f78d5e411a233c18508cd2a662a2860309922a6487c923708964342866c4811075426e2d587812a7d1fce84d87f2a17b2d34387508f830206148d747f3904e1f1c3c886190a8a16ac302877920c64aa493487f30f72423c1c18c25034242f2865d205060143263e69548a17b0e0407783bea15b1abc9de509f843a087c17c509b8ef2209c9f950979a62189a839c59d0a2e450a837c89d22c941b603d8004a09f17ac9224a6b8c1a46fa2c9c6af14d6164c823c0952a6140e65f4844f23d617aa819c5990a161d0a813c83729bd3fa67fa8f0904b23d2a7e6c4dd03c93f2e357874a954b16142cb87b888ff1abc2da8aa4833b0044833819d08fe2482376c6ed0dde251a360c60723811a4634886c09403181c5004fc789e213cc22e91829f2f036c071916723613e560e9843723f93d6e08b94fa9e8f19d43584f01887a474a514c0950f6628a277cd1630aa93b6620c87f09dab11d428b915c9d5b110c71f92330bd62caa71fc443120a045c2cb81f89c1317443654e079032205c2cb94c49c0710ec0e983f49c03010c73d80e688470eec2f585b910561e4430b86af0f5a108c89585491bc60d1a6fdc2c7191e0b2a6f1c01d033e473a6e8c2c721e20b2a6a6c7912322277248bc72d1f3d1c3e38785eb122d35066dc91aa86d305d43b183689a6b17840f94d318baa07ca697c10b20dd34a634e8736993b148464e4c1b8932306a691c70f28a9347e30086269a3b040c0394d1b822e411a689d53321a1343e0fe8a78899f133c3654d038b6e02549d34cf7a4b60b1a673d3b302ad0f2e1e5898c96e3004caa04797aae235ec5b845658aca1e5a284c6eb0a1132e604a93ba93d327a41dd8cb8996b0c7c0708159037a339a659d233235e07e24f4cce9197232d44f48b7f1966083451e9583178a48b41de8b64996751a48b58cb293d333a465c89e919ed339e18f93bf207e339a67bc9e7041a451c51e4ced8ba64652673cced19cd33be418874a99db05640aa92a505de1d12674c20115ed339e84482c899c74efc952874a9993453444b415382a60b2265acac3171e32d41008cc89997) (ReplayFast.packedGroup 6 0x2942755ca0714e601ec531480b827604bc0a0880a9ce3097412a825b1ffe49cc7884d7385ba3d4a005c00b0bd110b655b842d159534a63ec8bc8993f0eec2224c7b80ee281a584caf30da62bf2437cafb179e10b45c94471951a11c4506480b9cc6202c71a47d990de2eba363c6c70fb12ace2909172953317e42fd8bb2940305c42fb832927c247224b8cb09052a2aca463d32b22de2eec5d9816f897e1bac28d816e8ecb1f145ef898d193d11ee2cf81710a86072c30791512332263423a847b06521a9449181e5239e130c01d8cac87972eb43698bc086d3454421583ca82df183c491890b131a53dc28140bd817a06c40b78369118e1d940c748c786d205bc12080bd1d5e05c45b2876592f22d9a24bc14d2b1d0da61b4824102de02f40d8849682df01b40b7883316cd05be0368241017a06c41b482870eca20cc0b7818f1086181446392a90ef2428c4b3c287207a1fdca4e8c06918f06c40c7860510860a1c95487790b56428c02992552902057c4638287207a1fdca4e9204918f54344ee416f817a0904036883310622f1c0b78ea90e521ecc755485783fa2bea3b2c0bd00da06c441994a080db1d940368241017a06c45b38979031e48845b2476586d202f40d8824100da125e0b78eaf10ae05bc7578287163a0894a428f1080db0da424b8b67017a05bc1b48241092e06c45e48bcb10721ef40368bbf0eca277446386db175d231e42194a113e227b4143897f28a2231c025948122ce55fa463c31d16511d963b292091ce11d962d5828721464c642b48baf15aa488a24bc5b1106e246c8a1432784b63b4a120c0bd03620da4143841d064e0904198c69513b90c9e86e80bc84830a1c4448424818f05ac93540bda00e25c41b48a7b16ce02f45d7929b04822be40e480c7177e05d4935887b10fe221444e86c324022e8c04a83bb1702066c217878d03da201c07886e520b22edc3759137178d031e5d786db1792260c9168b9122fa031a120d21916cd031e36b8bc6817b401c5b38a7b12e2491457c81c9092e401c1b4897114f609049228af92536259c5df860716ce1f341dd8b8115322f1c06380bd0b2a0c9c5db84c91ae50c9e4f589ef064d02f604780df0b7227ac4f781c5163a014c05e8a00818f2efc5b389f113d627b44f780c7176e0c9e05e8b1c818f13240869447119102f6112878d085e066c0ba85f70a86072430786eb100e26344c789930652231c468833103ca0dac1b3948d03da031c05e875f0eca0c9c122805f22061f0c2618922940328045db4a99906244843d68cc292cf07245b38967092f125c5c8496793da45d45d1877908ce1f348be8a99178e2edc37585210a0e259c58e83091a51232626493e521f1125e8cf89828483401c5b38a7b12e22f249228af904822efc464897d113a438c4c14241a00e49141b48287084a2d9c53d897108ce4a6c4bf824124222be45e4883928f6119c143897f048227b48ba8ba316ce183c5db847507761ecc5c08b1d03361e348718225131e31ec7848f0b092e248294dd0071d3649168038a7b16ce25c490cc3bb170248b4abe8b90a4233c44904c2251639481e0b1926ca2bb05d45e1500786d2401c44492af12ee450e8a186d50dae2eca8a1cbcd0db62ec2899c3bb15d9401e1438a6d0576063c0b9888914fe1094757883719671b5453e4bc58182032451c497186d22f2c4448bd10db645bc5da436986d207f44b8498584f20bfc62f82f892e326141b4830114f62d9c5e58bc50776401c8998cb3178e2d9c5df8bcb03ce2e0474d929b175e2c740f381751d361e3421785f703920c644b88ba3012a48445db92250a3603c4283814f10f64f824b8c78d085e495c900852d0d3a48242298bb714ca01d40868970a267401c0f38e9b20c606140c089f113da338e18c924519c5401e5e58b671792260c2fd89f113da07240f3819b085e1e348718e9b131a263c4c98329109a234419889af03da1d643b180f1177e401c0f280bb22662f1c3698baf0c0650fc0c084f389e6054426690e8a26702ec18f8154a00f0d741d04caf863e2dfe0708154930b22241b4898514da2dac9579142930b2dfc1dd8caf0392184453f85fb0f7a401c4bc8a7902e6150c8f487630b3a26bc539897d130a2d244928881226229d40f284db0aad401e6578a7f0f7a17ec0e48611106e29f40ff8a07057629e42a191e90ec615c42ce89af14e625f444e892529ca12f4375913314ed32be1dd8a8096ff4b5c65785b112ee537c5bf4caf8b6220dc3d98b7f03fe4af45c28a43179a2c84217878d255e2ecc15d8bc302ea401c5d38095195e48645dd84732339401e5c2842f179a495c296869d22ba2eec2398a91200e174490352bda57a2e0c95786d316f54af6871898d109a26bc3b192bd0da64abc15d8baca5af2a04a6f8a8117a220dc96b52df82ea480295ec2bb17812dfe53f8a7d0da6246c53a436996fe0da40d8888915f24af4963d54f077d47262fb85430d4a248c8e784bd23914af61b48b7f11124d1a03bc077143e01f451b407780f201dc58a527fa8ca2e3293dc779031d48d68289234a44305c47574b7f86d22dfc57c8b67041228fc910954f170148869108bca8b8314842e05221a45a484e4e68b9096ff2dfc5758afd15fe1ef403682bb15ed2dfe2d88b7f16d6246c8a1c97716c21b4c5b445c18b4a)))) (q (q (ReplayFast.packedGroup 6 0xdbc80181239fa221143a791e68067400400080a109aa3c440198db701d238d401c812306773e1c052831381a6092e42a886b25e5048e0508001200200cc6db80e91c6a0b447a982d51cc6048c7fc40e99e2219ac26a94d71f0e0c4c3359335091e12b47fc8ff329b2010442e845480673c44335900101d238d4019824b1ea500ce01980a109aa095c95c889320d64a6a125cf11006619ac00080a109aa0b6c731811d14a63fe2074c66b2002000405080e91f0e0cec7a9805d04ae1a1cabc824a867719ac26a82db0627398c50188ad109653647fc40e980020ad404191991ea5020e16880019f4e028426a84a31ffe1cac32f8ff90e96000471a82a70276020c80083131ea6097454d40838cbe243c5298959000641ac06840019ff2128c7ff865f1f4e1cac00080a109aa020c1898f5304ba1a1419d828722da0bbc731863b113e24bc350849101d10cee317885f1cc60bbc7c343139f4e0bd473182e91f0e45b4408408389461d2c7fc8fa71ffe1cac04190010d6a0c4c143916d06763d4c12e898b23a6398a19dd0011ff2028417383ac8627400435a8c0b09461d2c7fc8fa71ffe1cac0418001008e086c05084d50e3e243c055814700c22544425802d125a22e419d8f5304ba1bcc472852306250cee0309001008e13546848d0b01324de424794250b6e067c3cc811927163fcc19d8b528f33197c487895520fe06f48cd44a38002020c0508677295a1e6427884a325491e66041800118460a1c33b8fa70142135407082b91f0e1adc7fc873127d64e1ca6a9003180a3abc3128667254a1b7c7f9895520fe2b62257c0650d1e4bdc04c8097094e12bc0d2859920be1e645fa485f8d6e47cca654735891e0262000cfa71ff21cc40508f11054219ac26a87351ea6095400090010c5e398c1778f870d6e1b7c4a8895510d641d49798003262d18be398812f18120c4c59a862e80030954150866b29b225444aa90a720ea2c9400093168e6b3e9c7fc87311e220a8433580a109aa1cd417a82e91cc63e1c408c6b720ca549a39acfa71ff21cc478882a10e8e1c7c17382c715551c7e8008ff901420eb6731942b244103de0de929081071c7c6db8fa70142135407b8e3500620a9c09980d510b2217c869884b1ff213c439880550c5e0eb40418fff0cbe099c96640839c6a0a9c01880a109aa04cc06a885510b2213c43587351f0e015433e82e91ea6017412d8083091e4224a5584a3a70e550a1d6cff9200253643339497200503de38f8db71f4e03dc143916d1ff20eb41748f5325963ffc4998a5f0c8d0eb680090791fe619a46db80a109aa4b2c7ff8267037752dca369427094503de7d38ff90e6203dc555874b25961c7a07bcfa71b6e3fe40a087310e3e028407082b9142e3e1c3a3888d1b6e3e9c17a90dd1ea503a683c8ff281433fe40508e3509c62afa073c2870479028691180a101ce05240a68ff91cc636dc07482bf273a3ffc24c90791fe612d426f8acc81d336dc78880e9050e0a547c380af05ae03b4800804f23d63fca073c0a1244603ac15a82bf1f0e3c4407b925d0086039c70080b11ff20eb44088fff04b235cc0dd48119ff2488c7a184a71fe6143c26f8acf0a4e28421d6ca0b0a662a5a07bc0eb057e0a1c0748ff881433e9c050925d1cc603dc08d8ff90e620eb47888ec31f0e45b4432480b8cce1b7a1d6cff91f4e202c13182551ffe3d4c7a18065260e3fccaa783ad09be3fb40f58a8e90173e9c7fc873110161d2c54d480b9e863fcc26f8a9681ef028492e80431f4e488c07380b11ff2202c3988a11142e14648f28a1281433e9c6db871f1d863e1c8b6804d01423fe4398811b1022096c7a980f7111b398c432d2032a4d03de17a80f690233e9c6db871f1d863e1c8b6804d01423fe4398811b1022398c07b82f51ea601746388313091e22cc457884f10d6020c00192f281ef3e9c7fc873124461d1c5698519021a2b5a050d22301ce02840558e63024e016ca938a111156219407b85191ff11c7e6db8fa71e2209841508cd3111a22c447a41bb8cca3fe4731801b1a12342c80085110e3e13f481a896112be434c8488a031cf60964112809929b63d4c2db81bb271604b41db8a2e9cf71a0c350848f1cf5466e22a803f1d5d43ae26f91d0948f291c5eac53317a931c684592551fe600d495991c091eb3e9c7fc873102820c5a251c715258903a67888db71a1623d47f9804f01d231c412b94cf0952128c7a993390d1e380c3d390ea81d3013c3358db70066334c449889510a2212c49780e9233619d47ff84990e52191c3508f530d064b828cdcdb72336123c041805b00ba398c16d8f5281d3046c299853d01d2293652686de91eb3c443358db70926137c8e091d111ea095c4ac8f5329b24b8616e9000a5af04d47fc5083814a1adc75786df006e420a95ec1391ff14a6e09880d4a1031a248154a4d8d6e3e1a523ca470a622932529c0d521025362523ca530a6e291a939c36f07d549167fc874b09be491292ac49909263ffc922d4cf1fe5488ea958ac4a44313f456b521989c63fe2908c7a71f9d4826347902a908316744205205975e2efc2298ba2a3932f2c2178b809c0f110c3818e06a333095c582517580864de28b9d40f159544de1438320a2072adc565842b1569437612d8a0aa00f3fcc2728e349a6306846984a518a5a) (q (ReplayFast.packedGroup 6 0x32b6715829b1ef931c657186df04be13947174c099e6637f44a78f48964b16e41df46658d0a199434f9241256d08ae592822a97eb374c1568e46977b3c141568e28953b10fc16c8a9d04a52dbe78582951f012c96592825904be35a259ace47052a394a596cd8f14063542592cf0b1b62095c7a648998a8a2262571cff11b5a097c7a44817a3be527440b4ad9859a432a56bcf09055a38b2569d39b09c6137c7154a179efe0a547844297aa560a5c50b8001122e2b1a14bc00115360a5c37f87050e061be42f58c6b0c8d297e3f8877b0d12294e5298a5e959f2ecc4128bae9563095c6cb4aab8e4e3e8250bc0010e5e2b1c50b874a94bf297c3f84a179806285a54dc21b043e1f4254bcac510462b2a547c77b26d5297e3e88dd12ad1294e10f86c518d528be56488251589285e50b80010e5e2b1a50bc2970e0600044bb86469427086c6df88e706de1d5a505c01b002a026a446c4e51bf91a8644686a09317262c12a825d1e15262e76382631e9925867a584df1e91257e7e48f0906b23aa247ac5b511ea01542da94b5008e23d24acc81108a63152499cbb7177a20845dd492f8436239c878492d8c32502a47ad4972249239668a8cf891c7459c0fd489f963a081c5714895aa4a290a446c141026638b214bc747052e00047d18717158d219602390ee90bf2d4c30387f10fea43c48ca485d809a215602a84f4887f10fc9ba4845877a0272408d46117451e665d98bb510422eba38fcddd09ca3a9a043cabf157a2b040438ac28de73d447a4854f1d011b7e6a384e51b591a866a3813b06f51a0e1658b6f060119c604c809d0b72545232ec3b90759191e5628ac910422b2a31dc25d1afd18de133825b1e9901e603c8b2c898f341467d854f18b5128e435906088b31f746da43c9827a565a1d6c68f0f6e484219dcd8f2a4e354214bc0010e5e0a5a189c8b906290a5e3a38ac68497092c6b482671e15092e13182611b6108b6ac8826104aa35fa10ac61f178d084e2998bc68247124487540d5891e11b2069cb290791028610f90512939010676382a11e6d00ce021814d2abd004624786b0800300cc00080a109aa00447ff865f007a38d406980411b6e3fe427887290cfa41e42639387050e420c7c3404181aa0284000803300223ffc01e8e3509aa00c412f8f5305ea0b447318f870536010484692d081ab034c0508001006600447ff803d0cbe135406a8db705ba011c7a986851ff213c4394867d20f2131c1438f870d6e2dd436f8e6312aa052c03090d30132123c35040d58142000401980111ffe00f471a865f0062084c7a98ff90e5204d460d40d380223ffc01980011e22034c12c8d7281a70284000803300223ffc01e8e3500720ab426a94ff112641ac95e80d4807b197c26a82d71f0e085c35b803d1e22013415f9377047241e48018ff3088e0b747a98685024500f616b8f870d6e135414a80d31b6e0b747a9825905ba3d4c34282d71f0e0a5435b865f16ea398c7fc87290dbe255483a9317007a540475740d38cbe1354471889510961b7c3948ff8802300cc00080a10e761a241098f53002238d410a902b01a6000401982d71f0e0a6c05280a109aa00c418942158142000401982131ea6004471a84d51e220ab410a8f87014a092c19d421580020b5c01940d39b6e12b42784041814a0a6c06940118d121cec26a939d1e220b5c7c386b7052a08b412b8db705c6398c02f80a707b6229c10a8041002108b69ce8f1105ae3e1c14a86890e760b8c73186371116334c1168db7042b3fcc2568f46842700cc16e800083770ee49834083810636da0b6c6710082095c02e849325262c920adc4fd1ff1034619d8297256d020e0a68320802341fc83a8213088e19c422c8011046215340ad816d06a253d47574033a002000405084d50d6a00cc143808301a23e1c10b829b052a38d4788939d26ee4c9c5a78fff200641e432e868303763fca068c2870d6a13540688c23264e2d3c16890791ffe197433d8f531fe61a0c80182150377111c091d48506de048c75740d19e220ab4a6b8e34810700cc14390010d6a000405084d51b6e020c0688f87042e0a6c71a804d273a3ffc32f868320f23fcca5b8035195a4ddc11c900306de1d3c7e840d19b6e000405084d505a23d4c0dd8fff0cbe097c83c80d083770004050939d24b5020e6db8f1101063d4c800825700660a547c386b50376398c7fc8719131506ee16a8000810700cc0418f1081a336dc0dd8ff281070a540418f868067400400080a109aa00cc7ff890f12a22554435907f01a20eb46db84551f0e280c9648e63014a38d415f91d288ab131c158867b0cfa400c7f98845290a3aba1d6c0d12002028426a890f12b241ac4aa907f21a651b47f983ad1ea6191c7fc43ad8002028426a82d120f23e1c15f8e35014a00c406940d1a002028426a890f12a221ac85380011e2203447c38a031cc60b6c7a9825920c10cee01c8ab081a3028426a890f12aa41d478888e31b6e2544853800101063d4c12c94ff257e38d473182b523a500ce800800101421354019939d0cee38d419d8db7295a131c7c380a5259222ac83580d301a200dc01d811b1d5e3fcc9c292a5095a180c87f809c867700049ce8e352002028426a8031067619dc35a82d105623d4c11e908720f2085434380511fe63abc22386690712) (ReplayFast.packedGroup 6 0xc64a4242139c6a084c2098db6846300c47a9803d1c6a084c6db80011e220ab401c866b04b23ffc3d682cd0296398c7fc81dd15ba3abc42c8c67037a41d41188351166e3712166ce351e220ab40008301059a077474d821f05ae0b541698eaf089e01149244413808e557c023800103ba3a6c7579501070e06f4a4081f28427000412b825f04263c4211ac31b1845084e7ff8677270e077475740e998e203a20f8ca8f0fe1046609f8d46806300f401881190a46288c11a87cf042619f410d844b00aa1e44567959b23ae104c5a98617186a42bc61284ad077a05440f889dc842700c429181190f9e19f4511821b089601543c88acf2b36475c11a8213007a1ffc46191aa959f16ac2da908891872b1c33e8a230f22185c20990af184a12b45e3815103e2205e1008afa8fff174c86147cf842600f42784235842600c42918a23023200f419087cf0ba6513411a8e9a8f9f1e448d582e11029198e1068bc6846b086c3908443046a2a82109c0310a46046401e82130f9e198c56747cf807a00c408c852304262ec4331cad3063241e2109ca230f22086c1098e7b186a19dc38782e10f9e2052109cbb1158e290406182131c59148e08c8031007a1fc43bd885f16a61eb4218ce7b15a62ec208cc0310232288c01e8ad905a60b5c3184119807a2b6410f80310fe2046466487c7235a1b144e38b1f066e10c473d41198cc61fc43bc87ad0ffe39ec4618fe880630464018821f05ae46fa08cc817006200f408c82b120f2148a08cc31d007a00c418d811893e717548dc481780621fc440b82b117f1205e40b831d18151ffe56987ff1af6478240bc03d102e1cec7f486631ca6187c5d747ff965a44343ff825709c637a23ffc4e31a8d198e44b85e32841046618082d305ae2ef4ad187ff02322b2a10ac1a103f50466522820d179500c601e811915b20c7c83c84f1060232b408d821b042a148c8ee87912a16223433191bf00622b4c5a7932722220ef45d68a75157e52140b88c788a4713c45698798842b046418f803d042911360ee8d5882330c6c01e8ad91d3604642268703220e110c60d444d8106314208cc03d15b2086c74d844d02320b7c1718523008e48cc8d7452395b2086c1808e9b089a1c4c83c8c09195a0854291872110cf19dc3a045238c8e22540608d4714ce01ec44686af102108560418ad882332b6408c8b4f264e19ec5ba411986023a6c7038ad90106191c44a80c101d3351c6e981291c59020e5fc87f0807b00f404180e905ae400415a832102920b4c7318ff91fda07ac27e871915f649345dc40e981060ad416b803d064205341698ffb042a4ddc3f8902a810700f407481191f0e148c78882bf26ee020c18087f12285148e14a9414823303a40a6803d02320afc10a8ea70fe21eb473d8b1e842b3c1410a8b2c823303a40a6803d06023fec08c821b009a4ddc11c87f114463ab40b6c3bd13b904667828215142d03a601e811901d23e1a041c4d51ea64e7483c8fff1fe64bf404140e99ea600041908287057e3c4445f825704b236dc7ff80331ff23a6c0b682e324ba03a4800416d9cc607e4053812d05c2219c800411982da0afc01e8523008627cc05582df05c64cd492e937900c2509408c8ea9205718c45114ea99ac241c24f9c03d02da0afc29180432056288c4f98ead1d3527ce75489f2a05700f40b682bf0a46358401995a68a473fec11585230f4e1eb416f82e30fe220645114ffb99923a94753cffb163d3a968d682e11b25332658f8b1d10462c8a291c22b0f4e1eb43f88a231d36110c40a85e703ed05b6190803d807a148c7a9831d05ae400405782b501d641dc07284d51e22013c0218ff31b6e05b47fc4523863a148a40bcc030e81148e01e80af056a0b5c075907701ca010c291881704560b4c60d4817807a0ad405780eb01ca010c027918520ee0b5c29182d3102e306c7538b2d0d5e4c643d6881118aa225475285390ffe2f2a291c8971136527201ec52319920c7415f939d1ffe03ac01e874099930c7429182bf009a4ddc1d9823916eb1fc45ba8e071d352dd632383bd18b2082444a45238a461cec6648f531f0e3c447ff8ff90d6e1a1414a8259007a048c5828b751fe60c7c92f8e6299930c74291831b0dfe1c0c38282e301d60c0492585eb166a285c664812d1129332666488970c0e35ec91d4c0b952a22fe58e820d143d148e18d85231f0e22fc788452386360c7492580eb0e82302c35386ab0d5e53bc6648301142e2c046288811112a01ec29c85231ae627b45db80432ac247f27fdcb1d104a2c827f8ca2305ba0b643184f839b1e0a6c6a34f4f8e4e1c5c7fd4f47829a010c9ac4f058e5a2cb65968dae9d5327b441289f697a714ec5e94ea79e9e3c3412b8db29cf71cb43938ff4986b1cb438b8ff6983718c46284b2d9e12095c7a54b199e1a0a547c14ae3965a36ca446cf81053638ba1bdcea71fe212646d640318e2600c47f78ff11c563d246d68ae3183500c638984b5111a31443808b191fea0dec7a58e2d0cc600c461a4b199d4e2c62446c4b5111a2e747538e7b1fe93a9e24884931b6139ee1bd825f1e95394e88684e31bd209647174c1b8062306a723cff51e1209946d74e29829a0272628cc51164135ce6b482951b1d3456092812d000933e67bd82951e0931c608f81311aa122365718c711119))) (q (ReplayFast.packedGroup 6 0xc6456c907909e210c20f8c037049a2b642268020806f0c74018c24d00623d3c0f884e300ea008416d803683e300841268ad909c611540328047043a0b6c2278a9d03e2288a22ac455050e00c401082d905b61162271c31b08ab0c840188301049a008456c9079195a223422a8f83092a3a6c16c82db0c32381c2718e0303f1138e320823b07121fc447a881088ab21941de93268063093456c802100620c6c226c21d0d1e19dc16d844f1a82288c8ff914d1c1231aa018c24d15b2008416d830120f2308c7c18ad309e200c451c424d80420b7422684551e9e2f1c271814d0499138e7a7802109c605242278149178e087416c8ffb0c3e391c72e8fe7009a07ac9248afa89c73d3c08e44599b1e36c45718db31b561adc38e44558e821136226830100420c6c6018ff0889b4e74010828705ba11542268d7288ab05347a386af064111369ce802105b62cd450b81290e5a2c6427e828705b6113430f831d178d1136075942b1475104e1058a7c86270c4cacc43c98402082c57d951d14f90c5e1058a06808301046cb43138792049472c424d849a2902162cf7f053638b208ec11d148109361068ac6846b1f1c44b411d8cc62b1a074c55d294100de0748a40806300c4716811d1cb900c609a81291ba5008601880211ea63e9c01b82351ffe1cac12e8b1e846b00c40108f53006e3e9c11a8b1f047b1cc47fc423584aa096c7388f111b6e0d4433b93eb270e0dbc8018eaf1fa21d3c11a848f095a42ac7f940378e963e9c3578037046a2c1411e8db70e8e3fe41268e350596138c31782ef1cc509367fc8fa7266a398c31784d5248908f63578235006e1c4c7fc8141062e22cc83a907f19a647047888ff3211642245a98781070e50fa11acd0b1a12095412d8e711e2236dc1de80470f6e1e9c041c09b007b018c4c04037850e0a9c1508e3525963c42010c031004200f401b808284631cbc48b403d806200f43a54213808e4daa041cb1f0e5e2aaa020c1311c3100de0108031007a00dc3448ea7138e1fc43bd8a52806f00dc58f403d804200c401e89c714be1c0c628403d80621d1a01bc72f006d00860188021007a010479b872f0426262c9f58082842701040108212808300f40108031046208d412e872f13164fac3f880411ff908d67d08727046a4a22118c03d004200c414b8231295a08f41de872f14fa082c5e3423d807a08c40108031122e08d69f587f100823e92118c021006208c412a872f0f5a1fc478787dd2b863c22118c7ad0fe23e943ee82311f3e1cb45f140e5850e039201ec021006200f479b8d7f0c6e084e0188f370e5e1eb4041c7f11ea201063ee8bcc807b00840188039007a0b1412e825b1b6100f614b8677270e010412d8d59007a096c397804d292e1fc422c8bcc808319dc9c382971d1e084c33b8a9b009a323ca4b81f1077a3e9451189dd0fba27ec390403d83ba351a01bc7171f450086018874b046a00c4010803d0e262a6c0208677295a0d449f58083270e0dbc7a886831bfa3a0479f87dd006e1d3c35e8747047a1b147a184f10ffe112c509865a8083034c0208147060232bc7a58f430c3e25845d742358062008479b803d1afe08b431b8677270e3a0401882970e26020c11a423d9ea23d2437984e512b9020e33b9387009a4b2c64782b901c2525c143835106de3ccc7a88f3f0d6e1f74333874f0dba25544b7876b0a9a42d4379402180621d2c041823d27d61fc40238031153619dc61194ad270e09341b786af0f6e1e9c1de809b0042018c033912b1132166495284c718a90b369a190e8847b00c401e8083059a0954069898b028e1d1c7848bf10c3e1eb452f823d1e1d0b363a582cd27d63e943ee87f104622f22166c0d3028e08c43a38bf10f5a297c7d2823d8fba2f22118c61f1f3d084e0ee8e18810700f4018803915360a5c109825d04b636c43d687f108b2020c02a804d09e21b7c5d940839792097412d8db113f227ec3d6811b2956020c1de820b18b1084e14b8d9704be3e8433b86af0f6e1eb49c38fa50fe23a3c3ee8ba700fa29fc1de8b5316d615a48ae40839b6a199c33b8713295608f41b782871b42504c3a78db30d6a564c189403d80620a5c01e8083046235fc9f587f104263d42118c03101063cdc31b86af0f5a1fc41188f50846b07746fe4083807a00c4041874b295a1abc42242138fba2f241068a4281070a5c10980831b2e097c7d086af0f5a3e943f882318fba290c03d8ba6842701340f8821304ba096c6d88c8f077a525c22c8a5714fd084e6cb825f1f42323c35783bd00ee29cc03d8c7a8107097412d8d471b6219dc9c3844c80ff1754ac2403d806201fc79b803d1e9501fe01892e501a64a2401c804300fe09546688fa10f4e1abc338407f9dd63c2401ec61f028628fa01cc22d15623baa018c03d00623d4c71a8213046208d401c8f11163e0c6418080830daa2c8201cc03929fe224c4288b1d00fe36dc0a58e6313863fe203fc11b0002017403f4235842600c445f80008463084c0188001007a38d4118831f06020ab40648f1124b62c5a118c713042600c401e8e351ea60b347888231046a3ffc342865f0d3e252449888ef143e197c00080c10186115452642cd8e260ab43328fff0d5e2c7450f8ff90a722c52118ce351b6e4b5c50f4213807a00c471a8f53000208c410981dd1d5e) (q (ReplayFast.packedGroup 6 0x1daa38fd5430e3d21beaa18569089611b400c912a88fb1ecc3c88443102a179c107820b03ee0424506439b84162ada09cc20b027106764698925098606744538271079e0f341cd847d124121961058ac8862f03a418b8a0c90bf150c2fa892290b314e42998b9c90af0d045624851a6ce2eda422c3411d35207e1a089dc90330824536480b95e607f453a47dd92322474483888309ce171c0f2451d8b3a14723e8c16b20c605ca1a0c3412a5516f62298171239e412c93541cd839a2ada0a9c421063e4efc84481528a0723e447d89090d4a16f4281476b9f2e33b2388c81f15951b7e8b98ac68b7b16f42aa46a1976a45445bd46578f8a0f32284c71105fd11ee3c68508879705fc9a1434186820f2c41b883317990f2e1a08657106e186c1fb881d068220b405e847b179e16c43508a7d0412290448d83ca8d4320b430d83f7103a0ef405e447b8682207430d83f7105a195c23d80bc8caf20dc563447b906e11ec1a0885688f720dc331834186821f4441983410cae202c23d882d103a1a845e8465786821f7441984e288f720cc57e43419032207430d83f70dbe213c422880b0cae0ee441685fb0fb61c4c40e83f70b62246c3b5834108f5195e42282090b62246c32b484f882a1972422c7dd22de3292405c83310161f4440cc5b10de1202e3ee916f03fa1c7a3eec833077a207430d83f70fba4abc41682410c6d1f7640e861b159220b405e47d190662b223e7d09f130a00b23b2c1cd0ec91e7630791ca8eeb17941fa4761997613c223dd39526561b4c5da8b8b13be2dec5d58bad06d21bac2cf8171065a3be43b0847a8ed72c2457d474f94e24544537444d83922bba218c43108991cb639695171a9d1cb609e812b026e34f238fcca514fd1c76538842b14dd1a1634292d3170d1bce57e842f17091a1668886848de31b4c48d8abe8dbf20b412046dd83aa0fd235eca75072229ca35ad23316551a868b7932b17662eec37584bf0a3627345ca87c50d4215cc2ba91968d4345bc54c81cb0f8a231a34fc1fd14fd1a1696c8aec8ce3082453e466b877a2a02332c3bd14dd198e1de8a7c8cbf0ef4530465d8daa0c0232bc6d3147118de3698abe879727343de83b917064cac5dc8bb11726072c8a8898d17be0aec1e54633888604242c0909f01ba4922291c523247118c63ce81ad08822ab2317cd6f1aba0d646d1458182124fe22aec43913c9148e177836d11d514762f986f089c7125c52144af959207fc57e449794fe0824564445588aa144a22ccd3f052a350a22bcac1141a147455f44558a221604227c5d10c4d09d602d827488630a54218444d9c220ab47714431853637ca1e4c9590f310b2e1bd82ca87630eec03285b92a2500e601c852b0a322e7a01ac03508ad0ebe28e8533176d0c8604a89dc827328bc56340219482008451f4119864204e408c433b82ca0d1a08ed1c915f103a608e80e8864338b40988dae85973fd46d784951fdd0a5e023823e84f7019c258424d93fa27b4125c82113ed08f6a2c8a3e8463005c1a3422f895a012435895ad25561a2a116d57d1d35056e8ee94ee823b083ca5040c383423a6a040cddd1c56153c71940418d42010201ccba30a2e2eda018c039045a3cda010c825148500060108001010200c4174811d057238d414382d11f4e400438d80c305ce0b9413d82771cc6048418a88b3116241fc498815b1ffe4864487415b9fda27d46858d09043a1a3c33b86b124ce123c2da8dbf10de1f547e781ad184a3fca08ec2d11f4e400438d80c305ce0c04a8d8e63054e38d4761942d02b62ee2061c2d10e8d02060188081000200847888fa705420ba418082cf1f4e400438d822f1f4e400438d82a10602087413082631b6e3ffc172806507624bdc17380431fda20649b483af089e1d1c4a9886e810300841688000806f0ab471a40018062000401b823d1f4d00de000803100424b8438c8ff8800300c47c38021006e3e9c8b6800105ea398ca93886b115e0c540978ff8800300dc018800122da0c041658fa71f0e008480080c3178e047408d80e1062a2ec445988af109e21ac96495270006002473181471ff236dc105852b010104760188021006e45b4180811d0187342c68487430cba37ea01bc02105ba00dc0188f870d6e000401082db1cc608c41258e350536253c18092d11fe60c6445680551482212ca4b80c31016400a125c04d26ee0afc11c9003060241e4190948506a20dbc7f98eaf1fa2125c47942319f0e0c6c180829b1c6a4e743a0403780623e1c788829506020b1c14a830106320c6c08e4031806208c40108031052e00dc5e3824b049a0bd434987910c2e0bcc5508815077a380c2f38a7d03f618ca126c6310886205a125c031052e00dc5e38a230fe23b3c3bc8bc116d205d40108d61049643c442f938516a61c7c5d8424b8fa20b9c1e441f184963bac6cb82651f4100de018874b049a00c4010803705d21a0a01bc24d0e06093401082e900621f44647909525960a1c02686ab0042093417a86930e26087437c8be90e0a152432b81f102360cec62886af125e36fc408803700ca4bdca1792bb034a448a01bc03700fa0ef462c433b8eea1fc20f8c549191e42540268031004208740f884af06250936018874683e322543b787f0806f365c901833a80630084168802105ba00dc018824d03e2) (ReplayFast.packedGroup 6 0x54c1de831682a702fc0a9954f032e441c1de8ab515961e3452e8199017e29742d1831d0836105c418832b152a09c455e807d1582147c2608421158513062a188ff0d321d2a0cbc153158e0ef405f8153082e29742d1954f156a2adc8b58acb2206208c3e2878d1006264c49e9263157e065c55e945b0a45065e3e288230b46170485f8ac10b7634bc239879c82a70ef410580bf02a645ac5404153841602fc1a083172a9e29bc3c6841714e21f140e581090be2106c305877b02a629f418e832b04e229cc53b85a1032e10868639062832f29cc23a883114f2150c20a81f30b0a065c2cb892910821ee425e8cc714e910562ea931c872332ac3a7432b863a20c47e54153817e29bc3c6841714e21f1438e81cb0be2106c18083f710464a543a7898d13260ca449e81390b3629e483180c70d7904e6931832a817f02fc1a08bc9077a4bac05fc15302720d0405f8bca82a70ef405f815310ad0e3e18e8a59279509c69f7810d1fd63194244809a82a70d040a980bf2941054e1a089dd068202fc9098341017e29ec1dc8b8104e20e441e081cb0856108418f8153078210840e585fb02720d041fb87590f020e3c62a8171281a244c48e88d31106195c28081e482a70e441e08421063e0d045c0842b14f6066440e813907ee31440848caf20722ebc47c88731f960d045d185a500fa054c0da85ab02d615a451884510ba24f8c4284271817e0d04a508391098a02fc180831f023610540e5834114f617ec3de860f0e260fdc1a889dd07722e04215915106d226344c9832d21ca213432b89af0d6e199c0848caf175e135c3b4896d214221ac45a8271062a13040538c39124d135e19485fb0f7a183c0b88fcd10bd131605f834129420a1c2108341082727344ee40bf877a207c1de84c5077a02fc20989cd156d104e05f820b139a29c205fc3bd0682277420980bf098b0d0418b4179863e037452c40bf87722084ada84c50f7e0f042f7839102720fdc00185a30416440c55a878d22a226244c9893d0c622af40849423195e2b0428c8abe800720843df83c10bde0d4438e8a5d14de1d3c0e58369131a264c196832921ca213449e865721b21adc3338109195e29d426b876912da25cc435887104e2000c05f817903c9135e305885f09ae4c3a318d2a30a562b0455f810b195d18861829275055a3892262c2872b69130e16f82f70e89127670a82ad1dcd0e461a0839117920ef424e881e882b0d041808415172112761de834107222f1c24e884f172112761c883c108420d045e394a102120c643698b7f175d0e461c88ac9077a4ba21c8c3b90721104e09c8acb04162a021c8c391077a12742098ac6893b127432e8415156d12761de865d082a4f4a1c8c391068205b21c8c3410272288c1c8849d0cc50e4626187bf078217bc2629103156a46a43c68993252a24f455e86d3157e0e44291cac3261e14f444944c5898a082c33244c58f7e17bc3c691510856082c3698993252a24f4262859b13d20ef435e44c58bde4a541de832b94ea0cac53944c39596082c335449d84162b1a23ec5a526f50e16527807d144d04e61de8138870750744df436d8b362e820cec20115dd02ce10f80b312a504e61a089dd0c62207c1a08139179206745c8841526260c0436a8bc6833b0d0409c8a7b0f220674415836d070a4d1c1a08b1d174601f441583c1170206640a9c34117462efc562815302e218e45d7419d87820d0409c842129420d041c1819c879f352c08085d121350e0e4f889ed08860c6435a80910c6506765628bc7170229ec58e81990f222e8ca50869d00fa27c44828443063204245db8521226a05c40fb81f9177e17542c2838282730d040ce813913ba5684a224139868204e41ced5a113b90e1635786e2827306741a08138833b0d040ce89dc86db20ac3c887810b5644444a5915506da21ba0cec19d070a29c43c88d530876148a1c2c19d102a21940ce839b082a0c0410586d5158d06761c2819d2b4229f20cec38514ba29fc2f78a6314de0f04210847d0f220fdc24e8a790b361b4c53a871f065624dc42687e50eb20db45a6819c865708343108a070a4a42a453b419d87ee166c3698a750a8629740e587bf0bde269c4d589a513520a1c3058905088629dc292930f126a24dc49c893b11a624944268969098613143f286670eb61c8437487370d36251c45692f3079a0f3c195839d033a00bc35a46e9924a131426188d308860fdc37286e909fe206c4a385e7115a07d49798197079a0f3c1ce891e8e43269c395830d0e36281c07091290e1e406238fc6d314ea17bc5318a73217e1a7449c88fd120a1c8453b449da2aa1c7a1c2c3c1084211f43c883f70b4621942f7838510561b8c3b5820b156a2b0c54a8abd033201f41078a0d18962b0428f92a308ea24dc49c884d11fa21dc3f28b3909391dae3c085ab0f710e163b5820b158e2a543698abf15861e441b68385169a2232449ca0d0a4a42a4560488d936624142218ac10a4a4c3c1078939141a23f40708c9d157a44a438787ff10351dae8aa9543041618dc563447d88fa1dac5388a7f082a4c4c6598300902b4c4c1cd476b88fa1e443d9919107351c865318a73160601d403d8c7b01c2160223ec3c108421e443db915506da0e143d9910508fa29fc4d589a7225629f43698a7508861c8440a86750bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e2bc85370d360fec0018319189e17ac1b683c10b721b0438f89e9000616e418c8c4f0bd60f0483787210dc2255c391916916f22e9c91688c117511c8e5bd8bb3245a23045da46e18dc2103a390c9db22d2278238fc16b02ea1b844f3840e8d83000c6278cb513d210740ba86c10dc706fc8a346c18b7217ac0d086190dc23abc0e28c5b081e1e943288c368d37000c18c8537189e15e42f88b5916be2d8c9518935113a4544ac18b6c8aeb402c1e28f8e86330c642ba869b0a6e0e0400181a10f2208344cf8a1f08863ab40fc881b1542024c430805105ea0b8c350c7b312811a6ea1885370af2000c1e085f10c360834a5e8a41146628dc19285a1217e24e447e869b12ae1a844138fe08d430feca1883c1083e3f2234dc5b90342071403a8a1f0d3a44f471f8a3a8aeb0c6429b85750af30eec00145758c360834a5e880114890b3e67b82ce8a6f0ef40014329805a42ec68e43198632560c001431980060c644fe89d3245a1c8218cc71f0006068445283c10c3217c430d85b9077a0eec391873707f656042ea85e10bca073c64d90e9081e1b8c194922d064a2c8c29b80011b523c0c20e826106323e6229bc7a50f6616640078d7d1dfe3b1412f8d66865317c400183bd077656040e785e50e46068445290e90bc21cdc1fd85b90c322e1c5c18b0d06522de434d8d4b0a6e2df43d687b30d5a3d8c36084bf16f514de30c887d16fa3d8c25e84bf16f612e4ac384b50b0e120c0e7845d23150ca65c387c50006072c2f8860b0b4242fc29b869d126a24dc49c889d065223f4a3c9581084e17542f085e7039e4a54402840f0af215d45be816b0936248c05f81e509b61a8239bcb5916d22db48a8878d08561f144c99295127a2d7c39b8b630e9f042cac547379ec6149425f930f16c2516c5b2472393aa27fc91689d08e3f000c1e0861b083e1c7c000958310711c861de89ce8e3f100c1fd871d877a2daa37ecfc31b96098479644bb834212ea374c7151f711b8e9c28b5300a249ba370c1a10c32073c88281f30692042c326875308411afe0ef81e11bbd12ee0f9933d09751a6e3c98b3a8007186c00183168ae31bf437b8c6a8007000c96343cf8602107420281528723107c0a98c870812092e1fd8b9482730c7c07087ff15bd000e1058002818f092c4fe405790462ed2001c61b0006031c02b80a902a620740c48a710806521c53f40578c361afca798c5880071a6c10583b900061dec06394f30be2269c4d58a7d0722083409c90bf140e15bc2b8859b14e629e4302929d00ae456c21386e11502467418c8a7726e20f3a1c8c935113a1d3c5408827290d000e1058a7f14e20ee41c895a10c360c5c20180c7050e000c540439194fe29f4063861b062e0c6408486d316fe29d209cd0bf0271031e06395a10d36082c06380a915020e4453f84fb90623b3a1c8c39109f629e21c8c0a90c360c0453883ff02a6031c3c085f10c360c5c627954f14ee0e4436d929c89f7166c2a180a90c360c0453883ff02a61f140e580c70be2182c18b8c4f0212553c18e8a7714de1d3c38e878d131a26248728923079a13ec1478e588d7f29f44118a808d7b102c35e40c7818e1a6e30d89cd062d031e34d83010d7e082c53e80a90c3629c41ff8153039629bc2f8916b0ef62a0438e87c50e9e1e344c68993252a0ca449e81390b3629e483180c725391b863e388270a451afe105954f297d1af61ff8b948d37082c1808cb314fd19be0a9840b060119ae28d958c894317cc25046658b3a44e20cac195112d19761ae88f284eb04a413a463982362f4a074c11b01d10906054824084ff1f5c13f46338b6a515a318c14722e916f68628ae88b7702a487d433981520ce22c8c5911c05169605491f48a4702a486a439581520e52212c0a908491076054841c883f02a420f45018f9222f2277c0a92a05135e215903888471a9c21144d386a2134a260c64321251126a268fc6832b06543cb44218a96378a0dbc045036d106e14d86e0882f18148ac43b597b22e62195c25f11510a3620183b484d3045c2f591ae82a7207400040a981520d040a98ac4817f132491b90f903a2073c277802c81530ef41a080bf13ba45ac1de80a902a60d041dc89dd294229ec05f815306822e040cc8bcb082e2e4421581cb08360c044f689f107ee13045d7831d02120cac81c8ba310f616f4935913b177d02a61de834102a62f1c5e583b917022774a50834102a629ec0548421177d02a61a08153017e105c5c8841b060204243e2860f03960fdc2a185f702e202a45d785bd24d62e8c43d892514d612f49ed40a987ee02fc20d8301082e054c1a08b9108561e342fb817109ae09a43e2860f0396181c0548ba31a362edc375880914022632134c7c503961c8c404898d0652439414681e4815313541fb8341017e054c20b8b9102e2167c2fb854303321e3421587c50c1e072c4f590e7163a0cb403e869d036a21cc43a887911a6249448f86a511420f3435f80a908925034337826889af05c42fb85430f8a183c0e59151131a0ca4352892324d607948e784bd175e02ec2288890884302fc20d8417084113063bd8831098113164118afe8983181c84291210bce1ffc3e480df12d6459ca868cee84e317442f187ee832f0c7430a947b27de4d9c08685870ba2178c0aa8c652059054e1a0816d0682) (q (ReplayFast.packedGroup 6 0x315a005c219001522d615f9078806f00dc78882af1bed00de15580368aef15dc58988910a9e2c9a2bbc28f053615da195c495065522c64588e6a915322a477248b185363752454c29b1be9228663a82a71829225608f8dee91273cc41538df891234d147054847a61e41348bb4383908e0e0c446c00313650e0e1c188469103071c8cf42c7858e0c02438c25f1ac5211e4f68847105a21c2423c9cf13da0d0410f82211366211c4df8871103a1b8c20483fb13ee275c0e98c0e90e3273c4bc8880908f26cc4e789ed068200a400c8871108e2aa4444881d00da27da438c9ed10e222344f689b3139e17f43bc89f72ace01b2446c9b303fa269a440c341043600a400c8221032621c47374879a61249dc73e4875a9721eac7374289843e086c9be828890e70b1c603830090e3196432488890f1121be2e9923a90c321845b341078912041c99e48658c3651da430c00328ed217e11c804d0d05104620893830eaa1fda428c4e51759213e4b8927106ba49e2400cdc91001206e416952a902b1684930480190022712402c2ab1ded200640085b9134226dc402820d13e120164fd891b12ee278c36989f4900322244d18889100227c2401cee91dea0d7473647838f0645b414c8f769003000c4db47d7899613b23dfc581029d1a8635083188f3b17bc9ad4797a30e561a3c1c2a522d91dae25284ab0b311da65e386d7175d1d7ea7582ab05323b9a330cbaf0a362eda232c6050f061984232867e8eb718149c64741843e47ea39bcb6707f62e42391c40507f22ada266c0d9099a5082390cc991a66099460846e98dd23edc38c8fbe8dd31ca4374471f8e62361a37ed1831b8242dc6b746e3800602f2370cc1d19991b0614c8e448d770aac1578dce8d0f1ef452d46518a8a180c06f93b6865f2ca41978c06872741e41c946398b2a12c22e5d08114b252aa1a1c77106851606086904e8af307249e7452f8a5e291c5258a5114a915ae2d68b5324b24dacab1452f97aa18e45eb852f17b5151e3948fa08a6f4144868802d07de0d1491a44db8bf605d43b1956c89770fdc120444b8fa643441f84417864a1e3490783a0846308c4921440f82a63ffa1c8c3fb01790dc60df837117360fec5b943718812100c5ae43298c0a30ea193c3870ad50c6619483191e7a0c9a1b6d44905fe0be43498c5f1f9e0074aac4329863235dc12a8d8a8633367c79e8ef684fb19141a542118ea60dc20e7d55f1302025a03cc079144d06fe0a980bc80db10240364027804e006c00a802327ee09f2075c2a71f3d031e00e8546813f166c41091e880070834001957d018e027c0df916b172d031e001809f034206fc06390cf013e27f410840c7946a560c5cb409f800606fc04f80c701d6207486489d706d903ae106861b000606fc04f8823018e55f44eb81ce818f027c3fd80c7042102fe14380ea813f0c6410681bf13ae1fec10889d9000606842f88a35017e14dc45292a920c606040c294dd2b022d4c847802d21d2179404f8b8d09124e2425d409f8ff6068445283bb2b02179c5bb878d13ae2764a6e842720c606048748185005a2c442a285b907220ca48a3809f05e60b64a3287a50df90e463fd8b89082e168428f946511450e3e76c8300839f20744ec8a35172616e41de958116b6073c1e7840f032605e42c040bf8632000c2dc8537042206fc0d089d9146a2e3c5ad83bb02ea56045bb85d50bc2179c0e7840f032649b41c7874f017e2e248b48b8a871f1e340e785e50b3627645c68391171254cc5c59373126a51e41c7889d084e49fc4034391a2d250845c54319aafa000a108c20d0422000cabe81bf0006451c51a423d8a564a82108c5370c3620e40df80032afa107c5ca8b5b081200020dfc3190782000c30d83bd072245ac001823d13a6186c1e08319077a273c19283fb072215e4143881d039627f441187c52296195446b88d911b61b0c44081bf0ef218143f785e7041a56044cf41bf939e2654108821d044217c430589e7037e150c2cd81752416154c2e58e7f03ca1d7c26d86bb0d0e2a2a11ec003047a186c18c881d07820ef41c8836d8c0a0684831877925521fbc22585e7211e07ca11ec20d0c360c641e0853707222074001823d06da108e2dc86fb0f22526421187b88bd7551c9868ed486db186c18c85790a6e08f440e800306da1abc1dd831f148a28b451986550dca1d0218fc31f1f950db630d83190af20f0429b8391047a20740e580030be2182c1b68581147a29145168a370a861f141fd8175077628cc8a588d711b21b0c44089270aa648040f284bd08a228e405d88908b0316e40d08619063e313c1dd85eb2b021b842ea85e10bce073c0de87ef24da1eb43d09033029d08f618c86c10006194430d83190a6e15e411e903f012a56040e785808ca30c6432886c18a6e186c1e0916b0721194630d8319078214dc1c88003047a0eecac081cf0bce17540d088a50b7215e440e86190fde4c8437090e90b0349b42c0457987821074a088152863314dc32883190af208345168a33245a4034522469b8152332a328c0030632194434d83bd03424a5c04a903f114a43dc35790ad248e12d486b89d3139e252c91689fc8d37000c3288319207e0ef4371465180060c6434d83bd189e068430c86510006451c18c4651803e19444e989cf091a48b444c879113f9) (ReplayFast.packedGroup 6 0xa6c70b4ad5931607ca38fc48b169d1ba6374872b0e3d1cde0018737037d069e59781a715a92d3e4d18898969b2ad45658a5d155e370c55b4b398c0e24a407387f910de4d5a0d3cb391252069c5a5807f2a192d2e49484f0834f24a410d81ab034e1d8259ccb2f167203640aa4b3984362cbc59c898b03e624a403f4b41a65205540ab931b00c6269a59cc04d16a12cbe59789291672040c10d8b270ec12cee0018bc896732cbc59bca4b0e8213c2597c0fd0206086c52a8055005a2c9c5a9466f8c8e000c3378bc8965b2adc2008ac890ab1864915821b005a269c42a4b2b805a2c9e1c3836f22092c8e7138ddf06ba390a58ace991f320d747e2490fa7be2bca41fcaf306824f7c5d7466d97921946001866c890f180c95384c9246e121c30a8921121e194441f4b058f26253c3fb49d38776255a40bcac70cc7000c40b41db958e198c57d89d30402076a4e9c6630aa22bea331cac70006198a143c28713a52a1e1438a8696070a1c5ff485f850e217a3a0c28724f90e4e143839286031d041804b0199720c02495c28712550cbe143832e8a6f14dc18049c5938a0c0234dc69b06010b3e1678300863f0c7c1804027804e0c020bcc17906010f3e14383ce832f0a1c0cb466f850e19ba09cc13906012ba6887830095c70a1c89649c393860c023e7c7cf06012b861438b5495bf0a1c6834add850e4ffa2dec2870b792b5e143918481430a1c050427f84fe0c0256accaf06012b4e9fe830095a34ec41804acfa1c20c02558cf9506012ab66fd8300955737441804aa9850e458254ec28716ad2a6e6608300951f33141804a8b850e30a2123c287048d2a061438ad494e70a1c83b4a6f850e474a535c2871601298e1438ad08a830a1c2a04a5f850e2cba52cc287217126764ce830094af0a1ca42438d850e0e3252ad3bf0601294e143956e94a30a1cab443b3850e0eca527c287169d2936143910094970a1c8514a47aa9a0c02519c287210d28c61439282945f0a1c8ea447788ee0c02513d4e90601284ea78830094030a1ca4e496f92de0c024ffd1db060127f6143921493f7513c18049f9a4a20c024fbd21f060127d69d0830092d325a418049f1850e308a4f3c28725952796978830093c74a7c18049e1850e471a4efc287264d27661439216800f0a1c0034929850e41e23fec287169519c68228300857b0af418042c385860c0220cc41906010ae615c8300857f0afc18042c185820c02071c0e306010ade15b830085630ac418042b5856a0c02159c2b3060109e613c830081b7036c180423b850e08ea11cc28704710c6e18d830081db0a1c0764285850e0a12164c2c9060110961438424883b0a1c20e427784ee0c0206bc0d70601037606e83008cc72f1c0ed8663179a2b1c33881ff13be2bea338c671158d198e3ed8bc703b6145456389d90cc61f961048ac68c5354ec314455183fe2b1a28ac81d2a550f360d693a883b72f1c1e6881d0a2a29045e781db12f22f020edcafb103a18b45d2859d26562ee423a921b176212fc56385f70c1e150c2d888890c522f342ea87bd03b61ff44e6954f2b022e4c5c18a7d039606644944515903a2b1ca6f81fd14f90f3652089e114fa2f1c5e78ac7079a2da405e84090a290f361e6851591122f321e6c35107722e0c1e6916f17610f3656381fd15f64cac5dc85fb0f7a183c1a084bf139a04245c981cb080645441b4842b131a0cb4872884d124615441e686db0fca30f4053851493c32f1c4448bcd158e0ef44ec49df87223622070c0e1060124064808993100d276e40e8189144520b64ef861b106620b45e689db158d277e5e38ac704020e46563839115f6000c5e34391958e0e4457d89df22322e4a4efc61b10662f341de89db903a27660368b6887232b1c416861b103a0ef41c88b6893af3eec74a83651de12756a84802c93a7053489649d18c021fda4e7c2991ed9236e62f88da8947429c25149c79e120a847cf48018d8a196a328c8010ca11d0640087408a6f200429b411190020442267c801099d271640094428ae320042b840b3900202ca09cc80102711ad640086b49387200467147cf90021f3a050c8010141232640088c8925b200449648e39002238a279c80109e522ee40088ba936f20048b149ab9002555a4d4c8011a25269e4008cba934b200463549a3900236fa4d0c8012361033e40080ce8acb20042b2499f9002475a4cac8012a71262e4009166931320048a44985900244aa23bc80108ed260640090a492e720048bf477390021dca4b7c801291525ae400939692d320049a741af900206ba4b0c80121a12576400915a92b320049244953900246824a7c8012299239e40088e6929320044b54947900243a219bc801066d060e40081829263200486d492f900236e2490c80120a1245e40090528cb7200432d402d900200b2487c8010c0615149f3449da86e0a5424e490585560a6477048ff91fe2b5a225c801089523fe15582af1bdd23e60a684f091eb23d478582a11f4123d615582a51de523ce7d082af1c3d1d86400876091df0a647b748eb9e1e0a9477a48e998863baa46dd3070e850b3640081bd0599062e0c5818f00a623a246bc4071591231e56c82d71651230e2038b209183501c5d18bb70a422f1a18bc317294122fe54a834115c109061fb8a9525b6090245eccd91682))) (q (ReplayFast.packedGroup 6 0x152c5f58a43024e30bc0358c53185b096c5904c138a96161c2be8b1b09652f062768ec282fb016410d85450a9632d458d8a3d02fa161c2be91ec9637022c4b4417d96360c345e04059914a02a427685df0a8a173c3fb805903c630845e18bb302fa304a610c54508361f8c2638bac80b3151402c8ac28837106c2728d210fc633ea20dcc210fc630b202cc5df0b9e229405487f709da131c2478cb900b21f8c56440598152131c6908c2d00761f5433484e500b2106c45e82b1010932e665c8cc1098e32ec1578c2c998315145614cb98bbe173c3fb854503c632ec65c8bac9977131c1578c139826153c6134cb98a8a03245e1840b184122964528cb483c731a461681e31a0932d62be85870965307e6098c2d06ba307a630cd2118c20d7467548a58b0e15f4a5684b089db17742e784ec90ab17842ef85dd0b16173c817831713ba22940f9810310a90cc61a0833108392b3602894a885533e7c1548ef09423054c8014a0f941e2b3429c8a10941f14cc2958a0e99673bc412d8eca992332446554cad872a39bc65543a98f6e16641d4833a8913134c74d4115891204542874b35995a33e2360cb3505561b0250bca1705320aac76f4bf58532358a5b7c299055e383a482c90516dd1aee35d8bf484fb08e411d801704f932be14c8ec0995b0a641558eda90fb00041578e2488ff11fc35785b510fa0124824819527e932ae4bb8c3d90c22aba515cbe90e851c0608d80be8cb345bc05f433f8e0246fa11ac82704690a4e32c833e81a30a4c06848218b5628aa3cec8210f3924ae3978c3c91af101446b4393872624aa1f4c75507d101ae10e806a9003087c40049d186822742083c089020d0eae58582c884230eac108475184421d4432d44238f8e20a455186fb130a1fc41e880a9074a108c1df4ca58bfa2bda090c13d02411c9e2298726992b253c3fa4121a0e6048428e4c498ba6312263dc27705f931e69b785528f2f00543cb4c71810a0a641478cd098d706341ca47978032005c3cb4c6784b23602363c40b080a2daa036c35100d901de03b8eaa87d30fa4363433988660ce262bcc5718ea0a9463e4c5785560a8466846818d021f8c3f08dcc98972afc55e8a0d293e2a5219fc8e7067d30ee9a5802c8a1b30ec2868d6498770a841528d68907b0aac778450d8556365a227c44f0a1911c641e847098730a9470e4be780062a52035c0ab00d600b25f2c96107e52d6e5f28be70bd128fe1478e149127547474d4891851e224c4488e0f14ce350a4b7c1d30839200634488008e4f145c80943ff8e462d6c1ff8aae8abf2e040018ab489a728fc1acc003141908be33a822e82470eec2dc80a907062dd41a0841f294e1dbc3f487770f5a1e841ac8d930d0a048c2af896f03b630ec3938cc909a63f6a393c0a918720af43938dbc98770d048078dbb1eae332439782571f520af478a4c398e4e3f922afc0a907060d044b781db0abe2b3ea0a8e9a8abf3eac61c8c3b0d263f3a091c3bb083e02a41c183591b261a143d687770fd21dbc1a0812300ca317c74d896f282a3eac0ed435992a61112091c1bd0152084c3d6841f0fd21de41dd94a716ea0d046c993a51d36025404791b506b23d047e98efb1fae09640918fd486b30d0474d8b7509a60d647648f15250a1c9c9ea81da86b30d6475882591d050fd6490830107e90dde0548383031e210c214837702c6157c567802c98874c545114c3d8e621c6c80f4c3b9a2e1cbc66a4c399a321cbc66b4c358f222654a2a4c2987762c9659287b8984b123c04d4c2383720704006455b928206f41df43cd8c320f320c8c01d0026156c2dc81908d0f2b2c5648abf158a1a1c5604c0795fa2be44108afe8acb20ac2b2480390062a4e5498e8d06b63a5a549c35915252f6e6038c5697b32f6c5ec4c1d9dce3a2c1b28f9286f341ec3a8837928e607d260dcef71d320d947e24c098b720712603c359199d03be1c080ee97ff2dd40548bff19e5300e71281311b3d2ffe64a835b1a712fe62968ba2911727a45df44a38946222a5dcccf519320d6c69d416781520f640b3834690f321e47818bb91fc52fc6342844520223c641ad8fda97c71a2434782fa97b72f6c78b835d1df52f6e1b283591fb12f6674e8e7306b63aca5ebd0111e320d9475a4bd5aafa2f4e4e6831697532ea47918efd06ba39da5d4cba91fbe0d6475d4bcf9e4a40841b28ebc97730d947514bb586822e045c88b7510ae29ec8fc8bca97530d6c1b28e9e9743177ca2483f4973f2e7c5604931926251525cfc20115e919863308b9b8e262e7a51dca3b176e14a451f4a3b8a7a149451d4b8f86822e6c5cf8b890a362e3a5cfd35d0a4a2eaa5cdcbc726ba2ec25cccaf915ea149457d4b97868223025c7c341176d2e261a08bae970f02a41a08b3313b92e0e7688e6906ba3b125bfcd551acd2df65be8ee1055a383a5bec295053637c25bdc18100592dde7b38ed306b63d125bac34101522dd45b345f58bea0c3a5bac0a916ee2dd40018aae96f3208c292850724612dde0f38b7682d305a40164b77815221925bac0a915d52dce3628284939f2dcc15289ce96e73dec1478f9a96db2b244128ac696bf0a140e988e2965b3eec3948fc08d7b1af45964b5d82a62d665628b9108062f2259dcb3b15912d5e334909c96ab45bc41c4b5196260a6c7114b2f9ed2) (q (ReplayFast.packedGroup 6 0xebc01b8373905619ba0fdcb1905320aac7714037875e0eec0fd85f5006e0c6c3af8153075e2ce4059870320620ef41b9466f877602ca31cc4570fe900de31c8037015e0b5c1d7831d06362b5c33780c10166190c4a2858328a919be1dd83ae8c9308944254639806e02bc143831a88af1f3450043af942a07ee42a80378bea0c7418d80370e7a2b6447f82d305aa18e418b8e9b034207ec92689f308ae134c00183af175d18e641b803792ee00da062cbc5141a031455f4215842a0c6a21fc3b7062d085621f903116721af201bc5f5063a0c6c18b803715b23a6c16982d51c0e0852188c81b01672d5c18880b3177a17549dc40b3818202cc33b867b06222d5c41b85b11abe219c3dc85d505c2165c4d042918e0a045c289427b808e027404b85af04f502ce188916f06360c745ab80bf0bea2b6416982d501661cfc14840b3862245bc18d831d16ae02fc2fa8ad905aa0b4c06086490c8602cc04e94db0b5e0a145af917b009218e2059c31122de0c6c18e8b57017e17d456c82d314420b540608643016600544e5828481672d5c16982d5168e0b4416b831122de0c6c18e80bf1672030432486430bea2d7c337801b0d7a440c0598a350b0a165425c431186222852337c1d3086e09a49ec88e286232f9c5ab86191672030432286410bea0c7418d81a10cde2fac20383bd1956089463e8f110e7e1e943d587b51e163f3c33f83110ed62d6a5f5cb390636235c1de8caa934319241df8b27046e26825f3c31d062e0c6c5ab8bc1834216e41de8a5713be07125dec1a103e60b7c8384b8d83a2043c0f94b5b837a031c64846f38de62f425abc9772b3d2ce606085f51062190432486431349103e0a9840e842b34c410a8d610cdd2c6e14280b51573085474d447f855611fc5fa4a6784be3b02522cff91fe6398ca8c8db6881f103c7f98f5314ce36da50fc1a105b60b640fc4a1da43a0b4c607437386e632aa132c2651e6a095c6ca426584ca09646bc4a0f941e3d5c12b8dba941f099463340c192ee030242ad16f143911fe12f8cae87f30fe478a41958a9e2eb2060c0c1077a2852060c5f5063a0c6c655823b032a0304112847f1e12101446b8723141a2b14a2580bf10aa2afa23fccab0bea0c7418d916f017e11fc5068abf018a37ba23fc405178a37a2060c31d18160c6c18e916f017e17d450f8a950182101471643f99d92097c6b54195832a0efc806847f204e17d418e815309a61b8c562852707f22b0223fd00d0bea0c7423f8977037e2b1242cc9771d3511fe30d8e9a87f350a48218a0e832b32ac1c185f5063a0c6c20283f9148a22245628a0d106214cc2938195175611fc42c4195913606545c64a4591ae0c6a51acbc500ee351a510cbbd055e0aac6f5469785a21a5a50ec31d017e0c6a50ac31d062d267e0268b388beb17d418d8951883a22964b780a9113f3c04abe83be90e3027403b800490ab03142998dee90973cac769825f1aed1b16750853928711506212917d0839002e00585408beb0c7442244ef85362c8a276cf791d160d747c944c7814e291222cc383134630a21fec3fd16fa0a6c4388ec0888f160c592441b913e101e5f38b1c86230c4413282591afd0ff66f88de104be11621f2cedf053637ba1e3c0af01d90dce203943286b30bb44cf428b8d8a21ca10bc3fd08122ada0bec7630be904be030802c814f04bc1ac80a682bb0d041dd8316825f28741b980a7868200fc3fd84bb142900fe28a8488806b029c15f804d0766029c15f804d01ce190c3fc874106de04bc581808514ae4ddc9ce854500b2422414c84c71a0a339462d8cff187e057467d865d006a06c47148bfa806b111c01f8035216223b2097c5e10bbe0fcc16983ee814f151402c90890bc217742a4858b0b9e04bc27a80a716ea0af4ace84ef15ba28cc0be81e3053602149a983d305aa31840fd84e5107d078e5ba85e10bbe17742a4854b0b9e309c60f8b5b18560d2c1d38a67183105f656e8b750a92152c1a690c1183e0a6c04240a7825e15142a5817d280a029a0bec5df0b9e19eca3f87ab0fe9029e2ee85cf0a8a0164844812f09ea17842ef85490a96029c65c821906960ac4510412f81520e1c1b78389014f173c2f0854500b242242ef85dd09ea1fdc65c82b1010a0fcc053841b184234140f18cf1078e2ae2053c54500b242245d98bc3172a0f9426383c719d5016602c8b53077a151402c8855234d01664528387114a0e2402c884b02fa04bc02c8bc119be22940548d21088e31a401f804d051630341b780851a0a17842ef854b07e633c41e3815d014e31340358cb104b62c42053c217014e549c02d94e6851705f409780591782021466f88a50152341410d85e10bbe4f24626836f07e633c409583c7146905f602c84ed0b0e15f49ce82bf096e053405f412f914a04bc45e80a919a2177c2a285cf0fee1f8c5e1412f80b22f04042804d114a02a410d85df0b9e04bc67d828b0fee199c3f18c13163640dc4a8886b2a4e05f46224b1b94860c34590417d8a964f240358c01185a329a097c059114a02a40be84c7025e212e10d854b0b0e15f425984b113e22c6a097c8a50152086c2a285870afa28f42598cfd279204bc61f417d80b22f04042804d114a02a410d85df0b9e0a2c0be87f70a9e1f8c6098beb279230bca9388ad10962d5c26f8c6297d7) (ReplayFast.packedGroup 6 0x90420881db0232188424e82d1081d104601b8a2a84832b9420c834124da2b5c66181db0482046608c882301822b2a120cb7504821c841c78648881f192412043f58ef2093a1e7c24f071649ea1e6c24f071606f493d438f803a152c0af938a86ef46ac17b8aa286d714bc436424f8682107c212824f282a0b0e1168316849f107c212938515a2107c21287ad0f420e2c3d795af00960b0c127836b037a06e4abe88bf0ab62fdc885436b87160efa127c383077610cc0c7884306ee52043b8877d035e093c1fa41e5806e44da08ccac50183046428a841115f203043898a2300ae1dec5b383cf080a1de45df81750eb23324112836b119644c4a06879e8183104428a87131446015c3bd811915f2079428a84110e26288c060811915f210645da8271aa9e0c5a060c3bb023214542088af90e26288c02b877b179603040f2c7370f9a2ac2060cb810ef62d9c3bc8bbf0bee150c30784191722072c3e2914b0caa236437286eb124e2edc25e80c080af14542088bcb02322be43898a23103a10fc02b83bb077a2e045b387f108322e4432a86e50dd62edc13880c1822e144202bc515082220743898a2302322be44f6840f087e07945df80c114f6167c0b880570bf22f2c30787f108322e440e587c50a86139426e8c7883cb15142d592a90c0a418c864838f00a611b43f88bb50fde0f344a740c18822145453d843f081e015c5e58713144620740b885430bf2183c3f883f708322e440e587c503ca21ec43f89250d86030221fc40f0dae015a207c40f0e26145451184111796046457c881d087e291c89085e708e23c045da4471903a291c5c88b7507762e0438b8654887f103c5ba87130a2a288c303881d22ca0f3a208c1190006131208cc20102310e3e30292a90e9a35ec93487950f9a2ed208cc515023207f453d41198a2a20743898a2302322efc1dd8b8103362f2c1dd8b810c0a54f45b3877928be1f344678b90823307243898515144615342fb81fd0822015c1008bcb14f60e3c3ac877b16ce05d42388bb702322e8c902852d2402244c48c891d11a62274483888328320eec8e48b810f1a452c5c8841902a607842738717087d04665b38175077617dc2a691c91702122c0ff888702321a9404a855708a24332238c2010a2a1c4c511838f0ef62d9c0fe8a7b1796104402b86eb03fe046436b83bb170219545c8841904ee5054555438f83fa14541008a7b1796104402b8713144611c42b786d709462edc375851b21320e3c48544a383fa14541008a7b08e216745d1841100ae0eec5c091c90e26288c2a68bcb0dae122c443838fa1ca0e3a245c1e70af23a6c07880951a064334027815088e314541008bcb03fa29ec20880570e26288c238891311a61b5c1c7c81d07762e041de8b6722960e3c5c8447183fa14541008a7b08e20ef45b34471903a14543898a230822015c10081fd14f611c45e583bb170217dc2a181752402154c0ff8ba308a2046404a848b094643345db86eb0caa2e4420c81e102a5128e0ba85f7039207941fb87f089171e340cd861110f6216c48f447197960eec5c0878d033617dc2a181c90c220ef45b381752402154ca0c81ff1746114443d8119123e025442d441184021c4c28a8a23082207f45e58a7b13061dec5b386070a9a150c0f3881d03361e342178471110a234c2bc914b1d3603c45c887cd148e122c5d1859d21be2edc57391b72075122e1c194b3012a26a40a889a70a961eb4a9884b50b1a2932238c1750eb217dc0e481e710f6244c2ab845109e202ec0f28e9b080a2952208c7130a2a288c30381fd103a103c5ba8201179629ec1dd8b810336233c208443f8b8a2022208d1651721103e3898515144620743f840578a2a015c5d743f9844200640148c6a875f1e041c187710efa2d3c245865a86f7128c6694373861a046219cd03d08210c7610d821f10e50c6e9cf85e88623283c1fc42a9938e0a9441e427b85523872101c81b0233122408c84711112186c506803f148601b41de8a2c8233134c44484d312ee134c521916f14721b4c52040c189b2473a059c285282900de08c80b3063600dc1018a59076e080c08c80b305aa0b4c18e831b01820c443218b1a8407046405982d5063a53ec10183111d35080e1dd811982320c4450a4119863a02cc16a932d08e102ce18e81190e060b8c17080b306f609ec4d6820284f70dec08c870301661cec37f873d063600dc494821b0bea0c7413d84b506e60ce43008a510b4a32521bdc1190e7a537c08c873d0e761c0c05982dd063600dc49485f5063a0dec1db866e86f7103c1db89de823300dc18e831b06f6046405f8a7322de02b410acbbd1d3504661bd821502320c6c2fa8c6d02a60eec188437b842a046418d8037125217d418e837306f631b40a9943d04f724a44f8827a86f7219c56f4373813a01dc6db8f830cb2054a10ac119006e17d418d821501660ce43f8838914a10ce618d88d70d7a0ce46554119806e0c7418d8119017e29cc8b780ad1d362ef418b4119875e1cfc18d8037125217d418e843f058a0dcc13d84b502320dec51b443f863600dc18e8e9b17820c5a1d7c73f006e0c7418d866f075e19fc35e843f167119fe01b85f5067202cc21c9272875f0c6c4178835075e02ca088c11123f919be4948cab166e277c20284b518950ebe19c86bc806f)))) (q (q (ReplayFast.packedGroup 6 0x20741dd88270381078e0058419156e06dc5ba83f7103a078c0e6882707762b2c8cf8ab483c706dc1dd83410016078c2698419036e207441382238682157c55b8ac516ea0fdc5659103233e45443c681c70b7e171c4c8951d121a03c408b8ac10a4e14142b7923c83c7002c20c8ab7036e2dd41a083f7103a209c56581e30abe2204ac041e3877606da0e0c0a907ee02f43718b750402245457741b7836e209c005881d103e0d04054841904e22d320dbc81d036e082c41384ba836f0d040c5c55719ba2982042ce171c460d746ed40358a622fe2005c41d03820a5411187eb0fd21ecc5ba80a90682002c2be858b0b12161c2eb85e1031600d42708c15191607cc618829b13ba02141eb83d315063204a5481b703d6014c5f684b7190a1254578418b8bba151405488a1149613d456689df03c60a9c45e885119b1002e00587b30fd21f9c14a81c10316229412382c3071a0d044ee81bd0e9a0d52005c7e90fce07040c588a5048e0b0c1eb82230fd62dd41ea8803054e002a1eac8a5068227740e082950152292c4ef857f0fd61fa43f3818b114a091c161814f021a13c41ef43a786824fb457b42c381520d0458589dd149616f416183a70aee1b0c21f42c38152014432c89bb275a064a123c18b03821fa41e983d116160e345ba83a716a22cbc1ae843e83170a544e6818b07ba0f5c0e082950fd602a41c183411062209c0ed86d713ba20fc16a82c3037a05420c5c18b052a0d042098831104e076c36b81c1052a1f9c3f587b301520eec4e6883f07aa0f641238b7c87b3292c13e877509e90f560ed86d7139a20fc054838307a20f5416f82c3a68613ca0c5c1c10f66062c418882703b60e345be82e10e2a10c20c5c1c104461fa41c687b30586011400b818b222a22fc1fe86e1106210d2161c1c10f660a541c68b7d01520e0c1a0895d13ba20c441682478e520f920e0c0a90e82107414a82230fce1fac3f487b303820b0cad78951081e0f641eb866f048e2932207c34113ba0b0c20784c5037a055a262ca6f05ce0d52207c2c300960d044ee81bd06aa055c03582f10db90d564a088be858727341a089dd0ace0d54537857f2692160c20783d907ae0f445268971058649e2207cb751006213c5d483d305de1cc48e2874503b50d561a089dd01520e0c5ba8355109e02bc1ee82cd02ad0d561a089dd01520e0c1ec83d707a2091c4b8927906aa022404a86c30a9e137452691bb0a96269a1aac971068227749a48a4d05871c5c26e41c1883a0a5411187e70fd61fa43d98149029a07041e8923905861ed43f587e7068227749a483d90afe293414a80a9070607140b281a3106220b43b086d7107d0b0e1ec80a92b5e19bc9038a4d0ab230cc64181eb09890706207804b2b5e0a540a68149083a088c3f387eb01520e0c3d98b8729f607040dc88bf1062209c1dd882d0f4a1b5c1aa88c90b1a003c1618c890b311636054838317e61bf438c8599172e26e4348933b135113162c68c8d17de12e457884991911103e14a814d0292107411187e90f662dd45d48b8729f622fc26282c384461ecc0548831105a1c6439482dd1e4d0a561a082c30839091e639828f18dd002e5ba80a91bea305c4508b0b1baa0d740058de684471fa43b587eb0fce091c111840e848f0a8414a822316ea1df433f808503ca31bc93c82470f011df6150822316ea1df40578ad703ca200a3becb7503ca1df23c0c36512e11df6111927106b649e23b5c41d16ea08944e688be831702a40c7818b0ab24aa2207cb750682107439d83d107a63b5c1ad840e886b070461184350f4a3f3a3a6c2d10f751cee74d8721a22a0c5a38bc54f0d872dd41a08173177e2b0c88a8ce887b30f6420e467f87ae1072337c0a9240e558c88f4659908616f4572465582ea222a21ad13707760d0421a89dc8c231ca438a8f20898b13145c1825f1e5239e41ae8efe80170f5c3fe800a8beb0ffc0a945a5877a40322bcc81b1721155e52e800314f511369c08184839b07340e5844c839b07345464185830a2dea2a9c817178d103e45482ad081d14be2a78a3c89df19d487944e780360074a38828489bb3bbc1478edc89b308442c144c596fe35546d383651aad12f6084932889472c7454a840725b50dd66558b68860b0c141538a3f054a38d45298b75015208e41c68375164512761d292c086ab2bcc9ef8a91175d0d4e1a98e9f06be3bf21a9c35506a639da245c0c1017911c636388d7155d10fe5878e86874f0a3c52982a70152292c5ba8b131bb20d7470289df146609f41d3889088672dd41a08839144621e21fac4ef09d90f961fa82ad07c9103e14a8e1287eb37bc14a8e0c879f1ddc3d687ab0ede1dec1c1841112a60bdc1e6c6e903b50dde5298a810d050ace3d582b314460e041bb42b38f5a1eac3a5424193124ca2068c24f0fd20d041c583830ede1ddc4a987ad0822076c08c838b049e1de40c78241083a048c30c9385077606f43d6838312a61ebc3f483f70dc6440c0688a9506323f94172838f24da0b22068c3f70716093c3bc818f04821074091838312a61b8c9c287e90ede1ddc3d6841103b606f43f683410582287c5de82b3282a17940b090f509ea12d42978f8f1c723c94a7e88b70dfa0342120c24f0fd22dd41a0838b070610644ec83cd079e0704abe83f50ede1ddc4a987ad0776) (q (ReplayFast.packedGroup 6 0x108e0dc89d31662166421186ad2179108e22c91ac8193002c3e387ef0b9e44848d685b90f221ee41dd80a922822aec04280c90372274c598859908461ab422cd5890785108e05483832179032677a868916ea02a44018e6d067613bc777854f20ae2eb2053c0c9014e002c20a8bbc814f3a94053435b80162dd4425902306b635f2210c5b9001602a4320864b241a1162064c00b082a2aec1dd8bff0b722dd40648879037206f413e86a1001a002c1dd8bff0b724f747e781f30f22029a13ec341040f101c45f40c980162aec1dd8bff010a16e45ba80a906820d243aa89d30c8a1934329878f224211641d48fcf0d6212042538319179e2c745cd8b1e810b002c2dc80a90706108c04280c9040e107424d80a6840f002c3e69121015245f420c80c9010a2dd41038a9d10f20f5c60e828f006e306a103c00b0832032404280370c410326042800b07762dd405487f90192106413e8add060a00dc58a40c98016107421040a780160eec222868516ea02a45f889d317ad021625d800b068210742a087cd2242029c04280c9040e164c74d42078682081a042c341080e00dc04244d186822ebc001883e810b2dd4112800b083a1f3489080a9070616e421183bb09a2131c05f80c5060e0212268c00b083a1f348908541068255f40648593040f4fa457840c9907e44bc20e8207019214ac67484c596ea0fdc0ba84530fba4802103cb7506822be45df8b89039205d449f9416814f002c25d841d0f9a448405483830b72108c1dd84d1164a1314053408596ea02a46f2827d15ba0212053c78b0a82002c42b8ac3006e1d0c3828ac1157e2b2c5468ab50336081c0538fcb10822af2268cb75097602a454a8225001610743e691210a8228cc357905d098a2af45618857107e187c2298f1a898b55f420e44bb80161086210849b8342105424d81f3006e0bdc88b449b8016108420a9070890f440c001855f179610ac5c84421908a002c55d841901520e0c2dc8423224a0eec5ba93d5084219142a485010f1e1f247e781670462274c1a387ef28be560400b8da50d0a111445f84871dda3eb41b28e90890f121c12a83a71eaa3d642a78e82890f3c5c7898e730a9e0e9a210c00b27aa1d2c20c800b077602a41a4831f27aa2aec1c185b9084644943d389490d56173c2ea86050cb656043428445090e108461b849b12d2056224dcb750152004c59894ab17b1121e37b911680af015c54b445194462074228879123e11146228881d1036364c5e6918d17262f1c20f815308062db2228cd9308a220942438afd00062b22243c82525dd114640e918d1b26107c40d8d93103a46345ae443f96d620945b340fb8ca22db207ccb0305ae034a004c0f9001203ea21acfa5054e38ca218c2a5055e3512209c64315bd103e7b882991f3d0f7e15282991d0d0f661ef83d887fb0ff4398854687fb3fd43958f9e87cb1e343ce43d987b250d21efc2a528690f767b587e31ee90f6614c8f74872b0e541c143d5a34e40bc84443a38fa62802150c8eb05560a847d2417d9b220a6c6a4400b8016107c0be8b86871b4e543e28b94858738ec38a8e3c82fb002c05483f7103a05f420f82c30342433c3714355901a4eba161c00b02fa109405483830f662dd41a083f7103a3a6c1618839017a4f542dc83bb0be208045768afd15fe027c3c68af706aa1b948c48993127a0e34578809502f22d146738a04871b0d0474d841f01520e0c951823d173e121c41f435580161ecc21283411072278c74d42c3868205f40058425083e1ecc0548355179220ac3c8882d117e0e345db94550dca0e8c1ea825d04b60d0474d83bb282a22fc5ba80a90fb21cc458082c317460e9c23a81750ec61674281849e87ab1ecc1a08e9b06aa002c21288bf07762e041d18245083e20ac054882d04ee50545ba89ef17920f041ea8f730d9e1eac4b1875d1f810f5634e8ba3160234a21d1c00b083e0d041aa87b3084a3a6c1dd882b0f2202a441694550f36185c2dc880f04ee0e8c7e79415117e2f241ea8f3b0d3a1f645808ba287ab002c20f834106aa1ecc2128e9b077620ac3c880a9105a51543cd86170b72203c13b83a31f9e2dd445f8bc90e561eac3988f6505861d8c1d343a38bc22e821aac355071b002c20f87911a450d560be800b04022bf43d98b75068220744158b9906aa0e9c0ba884686ab109445f83bb06823a6c20f80a905871e4430b85450b720e0ca0a84390f3630d47e78ad323de041407f8b53030a361214ac70513c5091e88a841e841f1344016417d82fa0d04562800b159217bc212841f0f6602a440e882b0f2220b42dc820f07762a546918ac10a4a091c55e8637012a03848239129001e1e5c11f86fc848f14943c886170b424a8c34e8475126a24e448488fd093610e4a0a945504ee11443729127231e03c455f836d01c225d42ea855c841f05f4005841f141a44641a0930282fb0d04562800b041e2a340be8207091105f6565881d00160d0441c820f151a10941dd8ab5085e2b243de888f131e23443c6819b01524f5454a83a3048605f455e809526d905f65ba8acb07ee2b243de8a8d156a223c4c6884d02fa2b0c4c9893d06822b1420f80a907064a8428f852b173e121c55f420f8342444c20f41e387ee02a43718341158a50542ab820f09a506de41881da801706dc0f1800b0832) (ReplayFast.packedGroup 6 0xf448c68085164a556c10880a7018e445406481b99446059e9ea874a8193002c5ba834117ae047419d8bcf0402187457e8aff15e247a429583a7180a2bca063c0c709b1029e015841f07a208c400583bb01520214592809509b10216015841f00160f4405483bb2892059c01084250682021422880a72052058c322864d0f1e1ac40dc81bd20e23a6c45f80c918223264130941519c1032645f83411d3616e4054838300160eb427785990632121416087611c7220fa053c02b083e002c1e8918d010a076c1a0845101520eeca2480210b722dd43d380a70d52032442281a111e228ec5e740c996ea0084005802b083e0f445eb918d0776109488a809525fe50541dd86a12662094a053cb7500420d04015841f07a20214228800b17ae0f5c8c680a90776512421285b90192445497f941517c6091c1648cbf014d091e3d3941517c61a8435893dd1f9e190c30a8508810b00ac20f83d1084a02149ea841f06821cea042c6af0056107c1eb83bb004210942dc80a90592021402794cf29c613a460280e109d6060464d8858810b00ac20f83d70d5e16e41e880a9077651240428d8512b640a42e6878f075a06e42cc82fb0a160be2042c02b084a107c1eb802105921abc054800b077651241e885b90706021406d80e101c61e9c42281a122f609cc4964085815200ac212841f07ae008416492070d5e16e4005912507a246341dd808504a632fc03781c4810b1094164800b16ea0d040428bd7048e380418c82fb0e0a2a245e74247884a0b2420f800b222a4bfc18c80a7828e0be2042cb75068231443238c55079205d47498e8504aa39d2010c02b084a107c2dc800b16ea02a41a087f916a60af401083d1231a029c5118c510c8e449412384c7063e13c413a8085295a0ccc2b48c55079205d47498d5b04b63a12042c02b083e002c01083d1231a0d040538085144509d600583bb0b7202a41299475003a52acaad42738a161d1a123c11b0056107c01083d104630d041238e9a814f0084053811b019300ac20f83d1222a2112053c02b083e002c01083d1231a02a41dd8425056e2d4c3fc83c1222a13c406480a916a61fe405340c99c6e40140bb8f88814f002c19d8e3909a100860158425056e0af40548b530ff2107c1e0800b07760d04053802106662c940de879103b6288c0648137038208c40bb872b1c8108c63958f9083831cac80a41379c4a3ed40bb8f768193002c6018341061a106a010c0a70056109415e87f900162dd40108137023600ac20f834113b63a6a010c0a70056109415b82bd01522d4c3fc841f0782002c2dc83410192288c01087911026172c3dc40c980162dd42768b2301924b3c0bb88a71d6e0cd47ee41778076029496784e502ed0326052800b16ea405c75f8965259d029e0158425056e0af405487f9083e0f0400585b907062dd43899125014e032433b8333124213b45918b15237a029432d86b304e621ac457831500162dd409bcb23026e2c52053c5b90056070405380a916a61fe41a083330ad213c430441c1805602a41c185b9130a0d04323800b224a109415e841f16ea15ac62a8175019219dca5586af124220448de865b04fe07043cc85eb12650706265885c819300ac053c00b010b109415e874a80af2f442178afc805702a4015800b0776029c1188501019202142dc838306820bcc02b40a7814e032208cc11903b50326054802b00160eec064841913be28cc56e8446819309d46c980a900562d4c954800b07760d04860823101920af455d8415038209f41aec4870d0909f60058b7520223f6c1ae8eb4838316e400580a903722b34598907127161a146de81c1152909d6054802b16a61fe4042800b077616e41a08275082a09f40de833300a22c945fe8faf0f221114ac084c709e20daa13ec00b005609d486080a9077608c40648415057a02145ba8341162a0d9c222827d080d0d9e054802b00160eec11885010b720e0c179c791235a1ee433b870e84fb076c222958106e503263fc800b16ea02a406442758ff2002c5ba80a908320f441e980c995ba0fd2015c00b16ea00ac1e08419019209f411282f307a20f4c43c81bd167a2dd4112800b1aee3b9c16f82e11c9a3cb413a8f2485e72dd4015841904fa0894064800b077602a41a08aa11e32445408e82f306772b2c55a842f15190bce10082f3005610645ba827d044a032400580a91542445478c8c99192e324c1dd8bff0b720fdc57b8aff15da166c0ba878d1cfa06e40de8b310842094c3248ed30f4e0e641cf859906ce11cc48f88c485e700ac00587cd28bd032601580a7810a002c1a080a7262a0462053c00b262a076a015c02b1d4a029c042834100ad00ae0538085068200ac02bc05703b500ae0058abb0b7202a41c18791235a1f1c8a087b90fde173c21191ad001616e43c887b90d121f1c8908085077602a401586b10c8a0d245ba9589171e2ea2015c0c900161f1c3f785cf235a16e43c887b90d1244846c982f31576029c04283bb01520e0c35690bd2b120cec1d484ef094e02a41c190bd00561cbc5ba8b1f171e32cc317402b8e5e2c7c5d8826104aa00ac26f8d828193002c3e387ef0b9e46b42dc87910f72448404283bb16ea02a4064845915260d2419d8645215e23c45c789d688b3002c3e387ef0b9e46b42dc87910f7202a41c191411576))) (q (ReplayFast.packedGroup 6 0x310a0adc00b0ce602843a883ee80f3224c18b4077801611fc482403f806e002c3d9803f0d4e25e400082ab054a01dc3f089e70fe21e9c355831d10e61d1c057828b05de20041ac8b7305da0a4c1a19287195623a40258b5f0de501de00587b3007e1a9c4bc800113ce1e9c355875f015e01e403b82d7051620045b982a1052632ac1b082a51ded01e637280370e8d00060058000807f00dc01f407785563cb201fc00b13ce1abc43980af02b62b8c286803f077601da01fc00b13ce21cc0578167195a056c53586ab15c6143405f916f01ca013c3538c57054231dc3d987f10f4e1edc3578fcf02e61d1ca61828b05de20041498cab007e01e20b9c34f0ca60a120adc00b13ce059c6568873015e0c744bb8177074a0f84176828514c60bac0ad865302e64ca41a7417780161ecc4f38167195a1fc43a3800b0f66279c43980af29861a9c35580a118ae31dc3d3828b10022dcc14983e70372002c4f3887318ee315c0bb86ab015e0c743d387b70f66037c3a382ef10020d14016803d02ad06e60058609063505de3d386af0d4e1ff41d484e726ce12320b9c00b10e60ee424e8685250d01e60058a090ec601e411288e9060e0e14503407980f229a201fc00b055206c401f86a11186291201fc6c5007d059e00589e710e61a9c35580af01421e9c3d98747051620045b98293240e1d5a0aec299055e3852097d1a5102902a64c5931a8073010c055812e80430bbc17681f880170084005402b978e000c563400b903e002c054802b01de00e209ccbd313b900e60548021077d00ae01c802b015200840058139083e1de41df84151e0104e6015802101522cca01cc02b00422dd4054834102ba04640b9816700062efc18b80391666000c054838300160d0420e841f02723f2c5d78ba30bd6313c5db41678682008418b834102ba04645ba8021005600e4561864702e602a41c1800b077e0cc46278139063e2b0455f85eb1579057605483f700561b8c010815d170e2d320aec02100560d0413841378c36206c05e40c181821c440608ac88247085c1258ac881a31934322894f154d032e3d98f2481933a3c1558e6c818f1b1c24540c38682180431c40a7860a21f2052c2c5055e0a64706408590521fc201cc0a900420efc0108b8700420d044ee841d02ba4f54010800b01520d04077811903c500ae40f80218776021401580210b72002c5ba80a9294e0dfc95683d707a2005c0cf918d26d602943bc80390832029c927894d06764bfc11288b102ea1b0a053cb7506822b6c4b886550675029601080a900564ab400b936b294e002c1e8918d033e00741eb837f0b72029421287ad038a5054005842502ce076c16486e9028e317c56940a5908a02160158379004100e605494a7255a10641eb81e514d60eaa015c021005600e42dc80a904264e141a080c3038900ae01580a5010a00843d680a90706002c574803705921d0c31e86ff066e107a015c02b00720d04116841e8057008401c8085077602a41c1834107ee10644a9802b018e131a052c0a500722112052d57d010a0b0401c83bb01520d041fb80a5098e029c063c1190dc6088a053c0210f5a002c3a1802101520e0c20f87770ede2fa2052c02101520e0c4a9841e810b0084212803903ca21144b7951d079e41c201cc0210f5a1e841dd85b901520e0c01c8085099e029c052842501520e0c2678b75282a22fc56880dd01ae0324063863517b631d2064c08912c20b32063c94117ee003c7e78599033e0942052c00b262a046c01087ad077602a43fc8b530cf608ecace82132b2a0adc01788bf01960ed405280c7019236347b9832b1edd032eaca80132b3a002c46d8c5f0799029600593150782046c01087ad01520d041da80a504da22ac83580cb01a204dc159814e81a30294136886b115e0c5406081770381032612e825b1b29031e6bc8f3504ce3cc2053c039083d021601c824f004100e601087ad01520e0c00587770ede104401087790f5a0eec2dc80a9010a076c01c8419146203441a0811901520e0c0058b75099e029c9d283d3018e089445f40c79e562cf438a82e11e59029e0058b7506820cec08e92ff044a39f40ba89e8807300842dc80a9070600e49c280c6807316e401083bb010a029c3d6800b068203240de802b023200e42438fe4819316e40548383018f133c01540a781520e0c22280d1099d021601080a90706254a01cc341080d00ae010841d0245008606388bf010a090c06480c7004200ac212800b068200e40de8acf06310216053808500420eec01c800b16ea2ffc5dc83ad16ed00e6015841f00160d0462180c7014e0214010802b083e109400585b901520e0c1a09125130a1aac3578647124246f474d80a90706196c13f83010682204449093d5059202ec070879917ba00e42628c5517d21302064c00b010a008406380a70056107c2dc9315108a002c5ba8879084a107c0548383068210cc32391250d561abc9ea8921102246f4180865b059209fc05d80dd01c220843cc8bdd074e00e426240c7815200ac063841e814f16e400583bb0056008404280a9164a1e4c3c880a7083e0d0474d80c783a6227a053c58f00162dd41a080a710f206f41038b75001621e421280a907060d6c129838f0026270a053c42500160d040dc4085804200ac212841f00160eec2dc80a90682) (q (ReplayFast.packedGroup 6 0x18d45b3422195f22b140a9881d262a2e441fd81fd16ce0ef453d4173823203ec8b5817304420ef44324221823203ec8b589dc80531f1c11080190052086c1c183bd0ef6148c635425b8546096c1338f5c85473edc12f8f3882ef1c1c385850281f703ec5114173903a05cc0bb83ee82e7054c21f8351103a05cc0c48afd04022db20b9c12302a503ee0a98173077a0a8c07d8bc908122b1207dc17301f60ef41518153087f10245b6417382e620746a642a3887e0dd210bce23054a085a0cac2a3000105a64b0816881a318dc1fc83a70c760652005c00b01a10b2e00582ca8c77002c80343dd80160f721fec00b07f903e600580f8814f002c05340c980160322207c00b081d0f6600583d88c73002c7c146378016284231ac00b1d9d0a8600582a0863b002c18e422b801608aa317c00b18ad029600580a48c43002c9fa433980160ce230fc00b19590a2e005828a8c3b002c50e4609801631c211ac00b046917d600586808be3002c35d41fb801607ea286c00b0a1917be00589048baf002c50b45cd801631222e5c00b17c9171e0058b348553002c15445bf80161cda2dec00b1609164e00589ce8b1f002c547458d80162a9a2c5c00b13fd162600588c68b0f002c47a444b8016112a2c1c00b11fd15fe005885e8afb002c4794577801621d2144c00b051115c600587828ac3002c3af455d80161d6a2acc00b16510cbe005832e86e3002c1b84537801614da167c00b059d009e0058026837f002c0df4547801615c20a9c00b02a507c600581f08627002c1894081801602022a0c00b11c9149e00589668a3f002c8a2450b80162ab2284c00b194514160058a9a8a07002c4d2450180162862114c00b045113ee00591cc89eb002c34144f380165592276c00b2091139e0058a50858f002c16344e18016532223bc00b08ed1376005897289b3002c73744d38016375a268c00b2a1d133e00594b88997002c81e40d38016034a263c00b1135131600589fa8983002c9b144bb801627e2253c00b27ed12760058cb688d3002c234449b801627d2246c00b0d81121e005934088ff002c8ec4465801631da22cc00b13c9114600592e4888f002c94344358016494a219c00b112d109600591088847002c48b4421801637f220fc00b1d8d10760058c7e8837002c6504419801638ba20ac00b1a01104e0058cfe8823002c7a64407801638aa1fcc00b1fe50fde0058dac87eb002c7be43f380163e721f8c00b0fed0fbe00587f087d7002c3fa43e7801639721f0c00b1fed0f7e0058fa287af002c6d943d3801638c21e8c00b1cc10f3e0058f10879b002c78643c9801637a21dac00b1e0d0ea60058d68874f002c757439f801635621ccc00b1b410e5600583f0871f002c6d5438b80163fd21c2c00b1b610dfe0058fa086f3002c7d2437380163cda1b5c00b1dd50d9e0058f9e86b7002c71643598016351a1a9c00b1b5d0d3e0058d7e868b002c70c43438016365a1a0c00b18810cd60058e5e8663002c6e9432b80160fca18fc00b07d50c6e0058f7e8633002c7c0430580163e12180c00b1b1d0bee0058d5085e7002c72c42cd801638d2164c00b1ff10b160058f528583002c6db42bd80160f7c744828f1d1d0ade14c82a51b1903ae00582b701d638b215bc2af18710ace2098b0285470a94402415d8016057463642938532394213acba300062af20dbc003176d01e6005807909920a4c4398ad9036e1dec419914504ea05b4a868595251901e60058607036e1dec3fb9145052620cc4398ad9050a01e450b886f009e05b40f280d902925434a8e898b1182516c1fc429380163b3c0db4285801613ec0dbc00b00f2064c40e916f113617d20c9c28503260a4c0db4077801601dc115429f833e00b2149c29305090a760058ad88527002c03c8a170f661ca4482428580161d7c03c427d801621ca13ac00b10e6079403c426180160794439419380163a94439418d84fe3a6a03cc00b15b203840c6827501c601e413e86b504c2064a13ec221072909ee40c8aae84eb1eac0c9d16f0016358403c8ad901c6036c07081931d36262c0fa419380163b3c1c140799112002c0c98ad910e6358407082df00f1064e0058ad903260384130c8331d35064e0058ad901c221cc0058833062e1eac8a28bbc831b002c56c8261031a002c1c189c501c6064c3bc8275154d0636005827b04c22b64071887304fa0e2c8a28bbd0576063213fc88d13d909f61de800b15b2038418b427b80162b6407088891d3509d63e585d9032644742d6846503461c7c4a7426191120982139caaf00062d9a130c00b15b20384130426d80161eb43d987f084c3002c4398e9b04bb4ca416f923284ab4d2c4a3404180160102129c25300160954133863a84ab002c12a825b1ea61ce47a64255801636dc39c8db084a7002c7d38f371b2e1ce414f424f80164a247d082551e1500c60058030810b002c042424b801637f414d8f32848f123c2b0423b801620748af81528463206c109422d92620a12111c663178d085e00584348423002c1089280842703040ed4211801609ec14e82a31bdd081e4a3815683c7002c1a9895e83830bbc0ab41238246321a0dcc929096905de08c877b070620743e391ab0ede1ddc38741738016054c5ac8b6d04022db40018afb104a2bf20b3c00b0fe2054c35e800b0fe2) (ReplayFast.packedGroup 6 0x4ac407882c715a60db41198119267d007625386d70ce207540834017806a14c428d8a29176d00263c6860f11120d940f685f91062154c40e81b70b72002425f90690dd646749128275100e4a64239857301e202544c68af903921b5c49194150f8a053c0ce80dd04ee0b1c1de8fae801307b40db888900122bd41008bb680131e34444836503da17e44188553104e20740db811b077a51dc514922d04ea1a7436b819d0f9a005c57c89bd13824a542d087c10f86228c37286e70da20434a0a827720ce0b1c17e8863114e4824004826f1cad005e1c18a2904ea1a74100819b037e077c13b81d7003a005c2e581630f663ae20ebc277282a04341c186150f1a0e5c40e85b9020e0cac191944906961d4c1d0864d11a23f3c4c7955305f9041ea0a810d0c2a16e42f081d7128e1e940a789690232041a0cec19d172107b61cb88891062154c413881d036e0d943ed811b136a26c45628acb151a0cec30585310f1a066c2518935110a233444e8507111e201c56085c90b861ae43728a2903da09d42d086d10dae247c20b91510f821b9c833863f08f22abc55b88df12da53443bd8277081a1d9c18244178336105c55b948d04860434a0a8c7a894714c440e9265102a15bc13a919d14522b020dbc3bd036e5604234c7ab0a3d10965658003179506de0d0888906ca05e456285ed036e025481f874f23462b0456384bf158a2f548b58ab71ec62b2a0dbc889158a0eec2af827500562b2c02080fb158e205449a8909113a46048a881b71eb62ada1b2cbaf04f707ec4874179887e54ac0bc842504f60fec5c8840507de131487884ba82f309ec21f83fb080a077c21285f92a560e0c001820115de1f341b28179044603ec29884690b364c3c49b86a50aaa1d641f74179a7aa05e43a594ab09750d9613a84a301f64f54513860515ee17ac1b28af4894709d43e6916908d3552457b443faa56000221dc09504e9109613d952b0cda1024000427b86ea2abc430897916ca10945b0827b145a18b413a94df14da07f487e8aeb26562d8a13dcaaf10c2186c1ba81ff04f62bac6c491570246122c316807c884b2abc90d886086ab12d413a42358d0a11142c941f5a05e09d20bbd05b00f903be26491c304e902162908517176101f640d802bab4238fc46084430056021421283c104ea01f41de812315420d1c3d9869d071501f6077855f1c7e06dc4608443010a03ec59d802b0aae06642ab8275068e21c434e807d193a0424002913511fa24e40fc81f7254216140d585d5158a35d40b88bbe81df110c0d683b9070203bc8c987b502ed0216413808482ef185c0fc835503e902163f987c7010a206c01491ab0dca08d40bb81b7005603ec13a846903f6463c3938bbe810b20a4014808487f3054c1fc41b7836e2b02212c43b0af210fc40d842488a301ec1a3443f939a15e421dc003156e186c5ea442588761c8220fc003156d09d62128b9d04ea107c5d389770da62e92212d16f04e9107e4448274876325dc1094275974609d446e436590624f542a3911686ab17841aa4347868e128a1b1c60127710d1e444916f162e25dc58f86d316410cce24784d508a611a41fc42c98f660002133c3f709ca0d62131c043008e034a11dc24f06e6098c20f42298f56187a10ccac10a522b1a0e2c0d3160609f20d1c037034609dc13e41a3808220dc4188037038a08ec0e281a3008220c40918837006e40343d583bb037a187c54284450d0a150410c83b1045108ee09187b303e22a120e2c087034606845c685b9006e034c11d925d021240940e2423b806e09f406981a1171a40340208831024620743718cab07064ca4a8e932d03f2071c172823b0062251c914423b953e2c448cf8b0c834701040438837103a00dc65581a3062e0424aa79329068e034c2bb8843204a12f488e41a3808220dc4ee4087808220dc2c583170082162c01b80d301c609f441b808704823a6a043c0410b1620dc74d8041006e034c13e8383138a068c3d980210e89010601b838300820f3c35586a7010e45bc069827d015e08ec19982770246000211dc27d22de06540508153084a11c2043c0370082021c06940bf874e0d9431b4087879e1a9c0208cab0706021c4bb8001080a1024199866c810f0f3c35794cf0d32010401b900d19560e0c54a8abf157a08ec4bb80bf044a06540a9864709da2b0c54e84531cea065c1b1808684770e0c02083cf0d4e0ccc55f82670b721abc01b827d04ee048c55e8abf29be08ec562852b0591099e1e786af157a2a5435386ab0d32010401b838314ba01f41338333159209f413b863d0246268c32d8549087e010ca4887b70136114401e443f8f5a17d2199c037058e18f42814267a01a32ac1c18977032a2b14323852b09da1f443ef8ac281a31bfc3a440a784ce0882020c0370e9610fc4bb80a7006e0e0c35394ad16a6323c28583330c7a09dc281812302a601041fc83a70f5a034431b858f0a5d10fe0538037070616ac1e786ab0d4e142c5a983330c7a15a43b8865a879f00dc3a543518006080460340a792ee00dc273847102a61d0405342c1807e034a151c3f90582124c164426786c20d7c75f42219e5e0f3c1b18e7c810b1bec04241fb957e000c5d741899062235a0b9c48d0bae13f40fd4119834642ca07dc17301f60464562881d02a608840c48b9107f6))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c10385b90776317c3d285990682105495a841a806300e41a38145063a019c01889e7047224a404d809504ea081c1478177015e0954159409b8062012e49489e703d900c601c834704fa00c40128347007209f4057804b00ce0c743178465032e251c0cf81c3241a1e8c61b404b84fa08ec17487448073009401b812b00960674012831d013600e499a9233025a1abc1c5814306fd04b634c84c28137026c0ce412b827e009204dc09b02560d9a04dc143025a0bca025c067004a026c0258c09034204fe41b8e9a81370d1c0ce8067004a20dc74d818d0342026c072813f01061cfc15f82db045504fe0ce80370625026e00d80ab03b1019e0128067106e0c5a041c225027d019e1a38099028a020c18e8025103a019c0d3874512ba026c12982f102ad026e3d287b50479019e0f8834701320514041831d004a323c0338157034e040c593896880cf019c0f88ec30132009439c8347028a1abc982809a83e308a41a38099028a020c06b831d004a07c411d81a70c6201944c581d884530d1c04c8025028a020c13e80310f620c744bb89dd0f4a08f2018c03105ce055a0a2c263009a00c413e82e718c9020e0338099028a2a2c18e802501da2aa4057827d0afe18244f39095034e07642c285950b2e339c2588082834f25dc4ee41459252013c050c3c704f9026601b802480cf00948b780a101c2036406f89dd002e01fc0d38067029a1cfc0f64067868e0c7413e898b03e629bc1738030805740bc15d9398804b1ecc1a3824d033a08a412780430492051410681ff004a2be40c681a1005602340ec803904ba0ff2015c24d033a0d1c114824f049205140ff820d004a00ac57c40258492010c1a386130b66009413a80990d3a018c0334025849206740ff902f004a20cc58442499286027418b902f16e1019e033841312f500960d08043205e0234914925d004a07620a2c347049a0674114824f061a207412d8a8d04c22b1429e8145005700ac99a883908d254720a2c1a11366010c03a80bb011a076407880ab24ba0514434893b261e2b0c0c2824884c306844d9804304c240bc046925d03b109862d9891b1c01096e126819d0452079c74d85b311121bc456442298fca08a453e424f833a0c3412d831306fe1c5412782f507bd096e0ce81e5057e08ac16d82dd04b61c541eb812507a1096e1c28125066909360b187b3068e09341fe424f8e560d0c12f8372849b093426881ed116a0b74115424d829a0ff211ec1472652010c30c80d712d2262c69a803c8477093c11d841084671e9401e422da652035c02189691316022c03381f326c22302114c551072104fe1b3813f068508960a1813d06a504ae09583e6844745bc4ee420786ce0dfc24883f2840723bc1f941ed896a0b2c13a41d9a65227520ebc2bb07a9075630384ca8393125413a41b7890209d20cec203091105f62d7827482f30bbc17183aa82ef0fd418d849309220c0418c89f101ed05ce03e844302c605dc9e389ed02e505de30d816304fe05ce806894b0efe15920b1c1db158e206c111416183b6154c2ff817715f64abc53e81fd158d041e309862881ef09f40a6829c816b0b2c0528b6f092212640be401d92820d1a00cc4c12041005e00b89f3006e005c8b78929003200743a280778f661d1a00ec27d015a04e45b94019802e00741a38037125209f400c807705de041a03bc0371252005c05a801d0032013c13e914700ee111c1a387130e8e03dc0a382e7006206241ba816103aa16020b0c3b70d09041e2ea85e7009e260413e80ad0bb60a2c5b982e903aa25844a3894126760b041d794e281ef00dc4948017003a006405680f702c2081a07bc74701ee075410340f783b208a203bc27d0bca176c2f085d507c6327a01fc7ad007d006610d821f050a0c7400c8025043a02d400b85e522de0a7412685610e7e1cf41d982870a2205cc03b89c8816b00dc00b85e7063a24a413e80f7016a1c0ca1d40f78dea4c4205ac0b50e0608b2050d16f062d005e00b8929006e034a02cc5b52a21005e2758017003a42144948059006e09f405080358dfe00d202cc92909d6421433c867508ba00dc13a85d90bbe09f415485270b0e1d2c1d183e90932187c28687a50f6a00f407b401d9252013c00e832e806b1a9c3a2401d809e41541304017802e0074013c54500b2422200ec0370c5d005e27484eb0bd242546558a4b068e089420e81890e46131c46b400f877603a2004c16d068e2a3474d89dd06ca05e400780092265003e00b8e9b13ba169400e8275001e0d1a00ec66d002e27742d28aff0e262be41b2881d047a007449b86db109a26bc1de94770eba0d9436c86cd0eb23a6c9ea881d15f208f449a890913ba169457f87bd0e26046c4e089bd004e2bd452d907d0dde1bb40d190670c7e22e44568b5312aa23b418a8a0307e62c1c1ee8ec30689009e74d87b30529007620483bd06e9005e5848552801f003c4d98a8d036e451c41c400f877620740078b8115f20ef40048b3b00da09ca007c365012a0eec0018aed1452002457a88390a321abc87b8005001e00dc12d4009904e06dc44481ed260222241b283971062154c00b8827103a06dc0048427023a0d74217801d15ea1e9436b86eb231e09d43e684a713ee009c22c86710bc2075401a930f15ee1134831403588b209dca0a85b9126a) (q (ReplayFast.packedGroup 6 0x3e45dd80fb2772174413a82bb178616742a1932b15fa03d402b8bd10c1e04349b283bb0a1e1b945c284730f1a066c48040fb9592067407c8bbb01ea015c5e884af09c64fecabe8b85172a48b438e40f992ee2f3402b802a81eb004c02b83b0817b2d2413a40579592206c336402b817a2b2428a8bd1005606745c2852900ae2e541c681cb22a2264448680f50bfe4ee424b40f58dd62a645d990990ae605ba05ecac90a2a186c02b80f5024602f207ac02b033a0edc24b40578056067424b802b033a455c257402b959200ac5c2954f15fa0eec34f402b81ea29fc2d9802b0342042484b402ba55e2ecc2d98bd10f1a145457e805724ae48948ce827501e211cc04a802b02a103d65e88ac901ea273432740f58a2a2e541c681cb22a217044c68275205e0aec5d98bdf17850346306922f0af50326774835706d502fe31e827c814f004c11080a7017d01064188040802703ec009881d008318d402040c382363a6a02fc5b704e9004e07d8013073a03ec2d2801280bb2e445e5842b2919004e00980fb103a0f3a009c1530c8e004c1a88b58802703ec35386ab00262074020803704ee09f410d80c912421be436585e506de108a009c05d01f620740208037000e004c02f405d81f600dc13e84f502a624a456f867b07b2295c6c282bd18aa153c02e405f81f6207402083bd18b2017c0a9401381f620740208283019209dc06180d10026039c33d8743154a2ff417482ef00e5032610d867701910346140828301f6207402080d10436239c3b9838706de2a9411b816881931a9c3b940c381f6207413b89f10e9501f6253853680bf2d641058646807f001c06980e101ba09f4057831d24ba0ef401f816301f6017c37480c313ba262c56a81d90baa179c045807d09e624ac7de40c3807e034c00380e124ba0c74116816c80bf0ef4069800704fa02bc06e831d00bd028e4b480a1a652277203bc51f15aa277201fc03f077a034c003827d01ba0c7403b80af00bf00844ee403f877a034c003827d015e037418e8745034e00864c58020800f09f406980af063a001c286826315c229bc571805f007e45bc03f8ad502d9017e06980070a1a09f40578ae314de2b8418e816300be1ba414580f916820954111405f81a6001c286827d15c245bc07d87b30329001e03a80d3000e09f4057804f01da0cbc01f81630142017c33c805902661ea431240a184fa007417486e880bf034c003827d015e013c07682a9065e00fc0b1805f0e52161a02fc7b30f6e18940b38194800f001c07a80a101f606543d98075005e017c2c384b50391028603a802f00be0b04a1e80a2800f02840b18143000d028603a802f00be50f4061400781ea3b341508075005e017c317827d01a602bc0508007019205742a78a78800f16c484a800727ae4a2c312815f07721ecc9c5801c82bb06cc06440a181424abc8a1413381f61ea40ca40f580ea00bc02f80f50f5a12d2094c1d31d3503d613a84950f5a161a061c27509260aa2050c075005e09f406980af08ae16ec06182750142017c24a826d0b0d028605091b70b19030e13e80d3015e115c07a804f018603b207ac07504da12d2066c45701871dec2c640b584020022051c275092a161a02fc2a5090d0176152820280b7016c24c8491055635b202dc2ab1e3a3c9c6b891eb1c95014657e840b1519012e25a80b504e900fe00b858a80773ec424a8fb6805f05dc0f6802f007e00bc012843e805f00ec0bb802f1bda012c14e80510b06124c02f82d5025217c402d805c80bf0a7402f82d50be1017e09a91c120fe244424984df0a7e0b5c099405d87920a7416882d7084204cc12b822725a9014620382ad076900be0bb81ed00be00ec0bb804b0cee0794073811b005e0144051873f0186054c1fc82cd05460b141d387d500ba23dc42988e0818725dc051c67701ce00540518177059213c406680c32285033641991428147028c164804b007605dc06680a303ca046c07a84f1028903d633487130e7e02940ae84df02a6186c1f640a380be092c01d80a304be0d1a066c40705360fd2051c3190536106202fc17703da19dc51980e7002606ea01dc63902ee0d6413381ed00960ab41d482d1069e05dc1fb803b0cee079407382d305aa046c028838f05f60e7c02f80a303ba07ac07a80cc825304a409a8330829f02bc0a74177809600dc025816302ee013c0e182bb03ae070433a933703e313a44cb41c3831a05da0e0c4d105ae175c39485ee82ef058c49485830e321624099c3d3055a0f32041c4b704e9012e02580830339012e025816307fa02640e081770265068e1b382a9051e3b0c18d404b8266012c0cbc0310e8d012e02581c104f9012e02581328143013c84580a0831b00c4000417793ce09f20a7c3a308ae20e20a2c8892285050e184834682670564099413b8c0e115c1f84133833a04ec0998367026a0d12099c14102660d6a09dc34306a604ec1ac413f87120c9a096ccbd1071026e0a7809a82571d34173809b8e5a067204cc0990e621c641ef409986ce1c6c1f04031813200c201cc1a103b100c6018803900ce00941de81a2807300c403382b900720ef42854039806200e40708347028a0c74033809b138607b45a291a6813700c40128039052a0ae406b80e1063a046c0338713028e025404489470e8a09d424d854b033e) (ReplayFast.packedGroup 6 0x2c619e85cc8153178c2f280b70729029653b81fd15e9028e001827307f606fa050c3bd0b7d027640d897703b50256204813680ef2224015406b82620e6202bc40b005d00fe5c0855f0d45008e02a867d234e369409f8b52803b012400e80230cfa469c6d290c50ad5008e024802321ae19e483190b4804700741b1801d0092008c862846b002a0254167851f0429008e00e8f430092005428f802300ae02540ce82cf24520d1c14e803f13a2025416982d5157100fe28f87c7006e0b5c168816f03b613440af803f00963c7c1b0901a80af015c00e4023802a01ac00e802300af0ca48b84023803a06f4252801500920b3c011801d0ace42d4322807706ea015c26c4077833a008c28f801504f20a7492e80b10a1e057c01f81e300af0d341a583a50f9a11da01fcaaf03fe2ef4575401d8092005400e801f007e11ac255805729b601ae13c80f680af015c8a78383011600b403580d3028e0282035c14b0141015e68f8316807f007c1c18049002a00fc02b80d7028e0aec035913f0116028a035c383009201da02bc01d007e0054a0a80d2807f007c5a1842920c5007e00e8049003e11b48b8855d0f9a0124236864322e2282c04e80f701660aec01f401f803a0124255801f0b9e18143008621212a005402b401f8956425400e8049002a007c85a86210f0a0fc42ef888900af1e940e79415007d012e30882590e2a3d7a00fc5bb0eda158c2a284ab212a007400a801f011603dc10f82790305007e3e58049003e268c0e7401f803e2d0a00ec0490cfa36948d3813f052d0056025801d00d6034c00a867d149d0056025806b01a6007413180fb002a33b41f8867b01cd005600e804b00d6034c527804b00d613d407d80d30cf60fc422b80f5003a00540ce80a9068e536c18381b1014a031402b40a9809601ac00e89df01a5029610b82af06f101ae00e804b04c60054197806b106603ec28088310096007400a816107e2132c0a780a5077608d40d08a5e814b01ac4198015062d01ae00e804b07de03ec1f587cb0f9a4fac0e2401d803a20cc00e80fb0c550076035804b0026065405487cd00d6005402580fb0c5e09f4232801d0d9204a42f4401d814a01ac025827d015e02a407d84cb0f9a010400a80cd04fa3a6c00e81d3086e0b9c0fb40cd84fa13cc3cd84390252056a054c06b009600bc00383fe814b012c069806b80d601040178015033a012c27a8431014a0bbc05480eb026a0504710871903b502a607d8500814b01ac00a819d00961cb2035c177009600bc15b8015033a04f40bb804b005e0adc0268015033a04944f0829280b7004c0ca403b896a09d402d806b0076366a035c4910932366202dc4b504ea3edc6ce84931f650096a8e8556802b01ac00a804b00b609f4026802501da04cc0ae815302021982035c83300b6012c052857080b703ec02d8014804b012c0128007133e0052012c01501be0364025831d01f6054422b813b07d627f4317806b14de009401880a907fd01ae025801501be03640a8813b13fa050c07d845707d6055c03580cc82a3012c07d827d06ee292c43783f08287005406f80fb0a96012c06c813b13fa090422b83eb004a055c17380cd8f520072012c01501f60fac0128cab031200c2012c0fb0096005406f89fd019a0aa41f5888901be0c74460802511920ffa066d05b064100564448015009604240aa4015809613d4066828901f6277454383f108ae005401187bf13e202541a3816704ea1a740ae40cd8096034a052c8890025012e01b804b028605440d180a50199068e7c58299071502960f281430096054405285d7029a06e20a8c143009602949ce85d68197032c12b87b31ec1050e0a8814302ef267c761414382a20b5c025816302ee050c161417781f619dc073801508ae0fac3d483f082c31dec51841518096160c07d805b815e115c02d40cd84ea058c34e834680b70fac3d583f08097016c8b780cd04ea012c0ce853b0a7200dc5e3404b8096016e01b80cd02c622240a9404b806e03342668177009604ec16b815100b61424394816080b700dc13a814d0292037c017942b00b6230433c81f082a31334025813b019a03ec0a8867b09e21f5c03f8a2f128a0df430e404b82ee01e4494899f11f2012a0bbc4cd02ee01e49ce8b4a82ef03ec09d84570f520faa0a8d0890f0e292a066c15102ee033424186330d521e4c494807905ae1a5a0bbc0fb0f921dbc1f840cd91120544a0f81e5034600dc0b080fb099a11240a6899f005e01e406681768347086c10f807882ef05dc2028b630a4a2d9a0bbcac10a4a2b120b7c2d505ae41620a8c15103c905a655f85331589057e29485351755054607d905b01f600dc0b1866102be45e482c85e505c207dc19091790bca178c2ee84810c2a0544526883a82bf00dc0b1810d0cc103d607a815f054e0fca0b3c57d054e0a9420c415f855e03d20aec0410aa5054e13a94090a5a2eba0a1c2af09a104ce0d182a91d860a9420740fb8c02181c02081630ed21b5c13d40f9800602d207ace1b054a101a02bc36f070e385c32e8dda80572b243368977179a015c07a802b177503d607a85b101f204cc0a180fb2081050e240810d05de0b8ca6384f482674b7407a40fb8ba2416a07cd02f01eb2b2407c8bbb01f64cac57e869f01f22eec07d932b00ae03d41dd86f281eb))) (q (ReplayFast.packedGroup 6 0x7600f802900ba00740508af8803b020c02e8069175e00a45e5801f002607fc0208163003a0eec05d8b81021a495c5db401d810601740348baf0082058c2968023002601d400e83470d3a12843ef875902d6077c0ee81530062020205dc08300ba01a45d7804102c614b400a81ff02b6079c011845300522f2c00f85f700260eec04d8b81023a02ec3c68a6525be02d61de8860810701740348baf00522f2c00a801f00461534009805f016a2be40ff815b02c201041dd8163170204743c680c7176e1d948ce81c108e609dc16391a704da020a063c10d02ad02d600f80290141028e1de80a280d3017400a801f00d2019c0ff8af917aa02d40e0406782b6019a05ac01f00ba27b4014801503422e3405180b520e254745de811305d61a6c0168b2700f101a6014805d1796007c03481ff15f22f540e087c5014601045e5801302c602d4a8e8f0101e2045c5c0847b176d02d63bd851e80d30054011854d02b603840698a1b03e1017600a801f00461534001820d016a056c02e406782c2072202ec01501c2034c0f8867d00aa05640a08160805346b441387090e1a00a428140538ba2178c1f8401f803e062a011c01f031601745df81ef0046450401183bd07022d9c30b81630b5a151401584091a52119c3c8897f00a650fc0c083bb00ce446421c8af909ba01a401e8119005e09dc17c81ff02b5019e5b38381005625fc029943f13da255c85e8cbd08862be40ff86d502b6019a029c5fb13da004c3ac8c350ee226540e0896b197a072c4c38b8080470ef40508af902c616b42a289ed00262d9c24580c700da0fec01581c10c0a1f341dd855d03fe056c06c87792552552483185bd00a60074011818d01ae1ecc0c283470ab62fdc08c40a197aa02820f7c05d03b30ef45b381a7802601042d2806d0055053e0a381c080bb000c02e85ad19d101760018201041a02d457b860300ba005486280e102b615ac069405d80ba070400180b50c0608044df820d0056100c0da814f00cf119c00980e1031a02240d3818521da1eac03341a781c203fc0aa418d968a069c04d80ff0059017600180b5041a0174015818d036b00dc0ad81998daa058a0c6c60301b208a40a7c393031a034a06cc27701c213d2033c6bf074e0774166405d802a03840ad814e803f082c10481fd15f2042400f802b00ce015c0ad80d90abe06640d8813901362d6407081fb0da6017206cc1fd15f206c41384067803e07f457c806701b22e0421e86951e0248cc2f081d90369036603380d903b3011c0218559006e461c3b440d9872e007c0158067044207f457c89ed0362004c09c80e91d5a07041ae8109084a072c8a8898d21ca195c36d86d504d60d940b18037002e13d403f80d915a906d63ca81ad087a18644f683b913560dc455087b50079019e0fe8af90412042400f802b03624cb44e5855f16b206640da805d8382072c2af810902b60d1c2fd89eb13de004c0b195a1084a0d748d4836909ae26344c7832d12fa4394468830f0cae017433386b704d6091483384f5114e22cc03383db062a396a0dac1fd15f2007c01581b50da607ea0dac1fd15f204240ad817181c2055200fc1fd15f206c40098147038203a4084932d0abe08d421280a322a2263c43b8171045a0d1c03a819902124ca400a89ed036211f40da80910116167c35a81d9005a2efc0f7827901ae02e400f92a8845b07f457c81b101d204241168156846b07f48b58af882e305ac0b89063177d08b600a820902b508a600a840b0055089e01b80fb0e95089605b813a82231c14088422382b604340aa422188162b1210bc10b02ad016e8b7805a834b00f46124097808606940d7809701ad085637482038e8a058a0fbc0fb02c506560768194838713240b741c183822e441cd81c283e3005407084f0838307048b78b8a838322240e0802a83db012409e41e58da600aa0f1c0650235078640e88d50181070e0e18a7083b752b406941d7a01a058a0e9c10902ad073e3828162839303840ac41c383862e440e4841f15dd07260e192fa838b050c017419d834206720e1d3b90c0200ac9578b8b038325dc3698162837f11fc0f0851c8377022404781a1021207620dcc0fd03b106ce34e809c834f056c082809a834716940b1419d888604240fc4195816e04da0c4c1b70a25060e05981b7027505de08b8b3e82df06dc287411b82361cd2072c11b01c9025e08d809681e7046c0794167823607920acc159033905560aa819c82af055c0ce409181220672045c08b0339058621d819c81c303840ce415ba82a06720a4c149033905360a6819c821b04340ce410982120672081c10303390416082819c8217042c0ce40fd81fa067206bc0d70339037606e819c81b303640ce408981120672047c08f033903fe07f819c8197032c8c14021843e00820a9c54d066504ae168812a80a3005402840c7802a031a0a8c4a7089501b63ed806c829f00544ce414b802a11c20a3c0151425050e00a86bc8283123c237413d891e11aa09dc4b904e904de2588274826b12cc13a413388b609d2098c45f04e904a625482748123024413a4101894a09d207dc6af04e903de230827481eb117413a40ed8d5209d2073c6ad04e9037e25682748117022c13a408d811a09d2049c09304e903362d48274818b121413a40b7890609d2059c5b504e9) (q (ReplayFast.packedGroup 6 0x2b602792c3015a118a060c2651ac6299c77040a1877a028205dc12b075502e61028062816f0b4c16a8959018502260448062816b206c06040559a5a33843928d3680372d4c1de801b0cfa015406a821b016a02dc074806d13b902de074815a80db01b408480d72652055c045802c804f10dc01340b58036469c2fe813e804f056c8898109246606ac3e7401b80aa19f400d80530169006e1de89dd01760ac405b80e100aa086c00d898b03a203f405c401b816e0384063821b00aa006c84a80550cfa009c10d9387164e0164aa1802d0b32050406240c780aa086c2cb801b018e040c59540c7843601542cb801b13e62b5200dc01b037102ee1de89dd016e038402a867d043602ec0aa80fd1316009c84a80e100aa19f402c80c7043606e459540c7807a040c04d40bb81c214144d140b7877a03a205ac1f50282525c9c38c04816314f42948bb6815f02bc07240a7806e058a001c00302d1029600182188147000c19d40a180062aba04fc0030d0d02660018b4c812b000c36f408f8006440a044c0030859021600189b28107000c560408180062b1203cc003156901d60018abe80e7000c561406b80062972034c0031595018e0018a8c80af03ec0c1405382fa169c0a0403f8f661edc31280a6806b00d40b18009007e010636a802a807f000c01a81630c82002407080e3047e00ac1a3830d007e09f402086890d260ff48f7853b0a7a1f8c0598ac5165a1eac3124041801200d40b1809904ee048a01fc0e101c600fc3d980030f260384071803f006a0ad41a3800900562abc320823f02c6193402080b70166065409d81330f1200cc5f0928f09b2014c1dd808d069201cc5aa40538c9a19040048383077e25ac5aa40418d3a14ec03d8d2707163c7c69280050fc60d7c08d901b1d72064401e403f806a0d1c004802b0c82058c3268793008200fc3c487b90b6202cc0098044807f25e40098045026600fa022c69d0a764072020c79301da1a3429d807b000a046c07980630b72041c00987ad003100d601b8034807f02dc00fc0b3026d00260208008801f0054034400b9cce1c5473240098012002c01f80030012002c1a38aaf1112004c0b18607002a0384186800f0b1a0ce44378b5303260ad43d98b2d07fa0d84064400f80121eac005c015070610cc1f787cb0ffe21bc3bc8777066e038c9368247031e01644d1819f003d00260018aaf1112004c00a838320c6002c21983ef0f961ffc437877721e20cdc06d80e300b2268c26780090282007a005c03f00062abc022801501c222241c187ab001607540078348808b1eac2c684d916a621ba01fd4210f56014a00fc0b717c100261c18165035e4ab2001c045003e00240b1803f00061b4c5b04003801200fc3ed8057003e025400140238126008a034c2b5057e01e202bc2310005007e00f805700d2197a02bc1ff00ad01a6104805680cf20dc113403f807e00aa02bc003007e00ac033806900ae056c06b80dd02ae04140358403038209dc2d88627063a02c4016407388720542035c06b000501a6033800300d201ae018952a80d3000c5488229007e00ac20181c104ee019c06b806b0086000c15d85d30baa1734058849d2a9600b40ef952b0116000c1a381b30ba204542e7806b008a184c311800900d200f404287a31d7101ae0338043007e00ac00194df277202242e985d5006208a420180d70382127461d4067808a000c033803f008a056c0ac806b02c200240b1802b003e1b4c405406b82b6056403a815501fe041407882890446011400182bb003e184c03580730b9e175404085b3011e00b41a3819f035205fc1e5938b06de134a040c003057602046878ca4810302040fe8a75037e29da040caf520e62bca039ca91000501ae0f6813d01ba0562034c0a5003f007c034800302b6042418e806a80db056c084815480d716c40aa909701ae03744c5406980060114033c977028a000a00fc045077a082453a801f000622240f2405d8382051c0154045a2de000a01fc889000500a612e81a1171a1ad4016826905b20234062807280470234016401f8012058a00ec277038100264bb8003803e0eec01f8069000600740158023002621840ba840909f61eac1d3400380060074015801f00d221840228009040207fc0d38161005234a2022c01d005601a4430840900461d8c1c1816b072e007c0098bd50dc607044ab8ead033a0a34192804500d50026001801d0056007c57c8009041a0584014c05700cd000e011859d003a00ac00f8013000603c4014810d00ba2edc1de8c3d09b621240d389130b8a058c4848ab280bb000c014810d02120074015801f004617dc009820115ea4a8c49b86a509b602d2014c0230b3a0074015801f002608340ff8af917aa070483780b48007007c0148003003e01740ec816280bb000c02e8365003a00ac00f801301022edc264873300da02d2040c00315f207fc00e802b01021b540ad408180062be40ff805d06ca0074015808100ae038404d408188ea1484011859d003a00ac03a83470d3a127c47d86a509b62184034c3bd003d000e00e802b003e008c001820100d22bfc04f80b480d3007c106805d06ca068c00e802b036a1b540b8405d89aa03e426a801d003e01745e585a51a51017600f80230b3a0074015801323d202d2014c1a117aa07e40e084430145) (ReplayFast.packedGroup 6 0x1c03d803b040e08842008539010a030c02380e90342012c030407ba2de001c027c0810a72030c054804d003e001c00b84010166011c14784f1015e0c6a023c04700860842026c0090055007e003830b003e14ec03d82a9009a02bc207401f80f6001c00f804f015e01ec00f80070616103c052804f000e02ac0e1401f800e0c2c00480a1081e14a400f81b70daa2eea050c007061600fc01d9187015e01ea00fc03f003d01ee01f8007042a03ac27a853b05de070c052403f807e001c07c80e8807f02841a380090056001c3d681f70f6600fc03d85f481430d1c0188007061a00fc1dd87b3017e34b47de8d2b1b8e02ec1d680ca807f06f41de87ad014252b401f40bf800e14f429d80bd010102ee003939d02ce0032055c0ab01c902de8b780b6801322240044029810a00a406140b781d2001a016c02d038102261e08088804f009c0e040b593360702059c3c10389019e033816280af015c0b140ad8222058a00bc01702c5029638980a481532f540e0409987820d7204bc3c103990256148816281270cfc0b1408f87820262043d57b038101f61e0808e80e353ec0e0406f82c631740e04065a2ae0702030c0cf0381016eabe81c080b313840e04055878252c2029c4cb038101464e581c080974d2c0e040418e2620e201ec3c10889002600380e9077a002201bc0e92a3a030a01ac0c3000d00ce04980e8806345bc009402d97aa030a006c01b09e1001e0068015005600b4003800d0066005c2784007801a00cc8b780070e9600c43a58035027100c60a18030806b00c41de814a8067003400a8199005500be17181c2800f001c006c0e102b6002e00584f0800f00344f38033018e001c0a4814d05ae00bc0e2848d0b8e272c0f58050800f001c0a5803100b500ce00689e7002a00cc003814b0082065c0b14033802a00ac016c0370331003600a802b09e2005c0cc400b8036034a000c02d02b600dc01e80010016003400c81f502c6006c29d82bb028219d41a386fd00c2046a00cc00d007a006415d813c80330034016800b05aa000401e803702b6006c00c8163068e057c01986fd24ba0a72019c2bb266d0066006817d036e113a006c02d00160b7c01e815b0186021435a400b805a056c005800d018500467928f6104b24072006c00b005a00dc0b1815b001a00b40ad803d003200dc008800b0002006c007c619002600dc0b1834701d2021401c80290d3a011478f87b5001d004630c867501be4a9400880f30a8a06843454019800200b40ad801b0032001401981251c9e39247338e5504ae0dea019c00b007a00b40ad821f016d0066005802d006e058c0ad800d8a7614a429e8189176d002e22a801b005a00040058347001a015400c8001005a00cc15a830308860d1c01b81630016006c025815b006a025480c40358cea037c7a192a501e600440c38034806700b41a3800b0c26000401b815b006601940298e4f04ae096400280591cc9019601b8dff04ae09640028e3b00b308bc06f8f43254a1eb487680f280a700b408f815a806700b4005815b003622547244019801600b401b815b1036020c04a949b00c5003e0078d250465003e12c8ca90465003601b81630b62206c0f0400b805a00dc0b1815b0a7606240054001805a0b6c01b816302b6000429d81890149002e29d81f502bd000601682d105b2087401e803702c6056c02c800123c601940f1805f01be040400781c108b20c7c4b083950bbe002c65f809702f5002e019800c800300b416882d9006e058c00581c1001e19d43478011005a00dc0b182d905a2002c0e0800f0252087400c8001125e32f2007c4d120120f147c587151f19000602c803d005a00dc10e82d905a2002c0e080dd000220e40078da5129e42d43bc83f08003004c2ba8000803302cc06c400b800a00b402c82d105b2087401e8037063e021c00580f5001e036c8fb802b1262084c00c8251067a00d200cc02d05b20b4418f8459043a00f401b8921149201f432d875100e201bc3a980190b32014c096400b805a0b6c02c8005010e062416882d9086a116410e803d02b602a400590b50a8a033406c89210d9602b2005c02d05b600dc0b1815b0cea34540054087805a11440ad4059805a0b4400d829c807b00b400d804f018a0124016803702c6056c00d803d00260d1c02a853b0a6a14f40988bae807b2224024802d006e058c0ad8347007a04c429d906c807b006c016815b006e0d1c024804f02c602d401e80558196001201ec03702c614ec0af818905aa0a72016c21501fa004c00d8347019202ec06a802d0d42032407e80bb01aa006c05f831d134609f413c80590026037c9528545010e196c3538055034a00f414f868a80ab058c3d98054810f180c2a2864d0ee20044043909521fe0692016c01b017e0c7413e827900b21a3c17282e70cb603b403280df254a00b461281810ee23012076c09b01c21ad406140d58176032407e8013003602fc85a80d50a8a03b407d80ff043a268c0b187b30b22015427740ff9e8603f4009834700361a8205dc0fd00260d1c00d804901761a8207ec01b01fa013c06940fd819203e415d90b481f316c43d9862481bb189c27585fd2169036634782248177013c02480ba81af043c13c82fe819319d410a40c785c20bb413e40c1928208ac18882d7078a0302062c2d10539)))) (q (q (ReplayFast.packedGroup 5 0x8c4928005188e049c66d4001800e0024053801f00ea003404e80810186205449a8909113a008404184bf264a000400d4021801e01a400681cf00de045c8a8924d087a01e200dc007001a01d404e8081102a24d444e80090186029c008800f00d2021400d802101e201cc038915100f226dc59f85d526a100860909536803f001c38080ea8023002404e80e8801f068c40d80e90011003604e801280031b94000400b800e01d2004c007001a01d403c809d0026020430585ed001e06c40058083001212fc0088063004201a43c6810900a2009400f807d0f8a071c4c68903247900860d1800e8023002c041809d01020024007800d0346001c0f38075097e02042f6860b002601e403480a30f1a057401587bd21c61e744c889930ada15bc486892703d2446a005c007001e0274040800d00f2021403a801102ba024c005802b00d2028c29585a107c90046007808503760042007c09d001e277200fd15100a1003e003809d010201ac2d18013001e021403a80a7003e0084041810b00224ca402180ac8043205449c88fd126a2424295801b236603c4372815722a6085200fc09d014e007c003801302ba05cc0fb809f0dca080a00fc00f010a042c008816f2652010c045820e801f0274007800d014e05640aa802101e2075c00f82230105007e0038081002601d400d81610122007c0478026801f029c007809d0043001c040807502b2055407580090a56042c00f400f813a001c01080810026020c03a80a702b20554078801b001e007a010c0a7013a0554085816c803f05844ee401b825e41f200bc0b90101003604e84f7000e01d404e8081001a004c0078815126a242400b93fb0105005e0038075247e41f2008c0a7042d003e05381d3010a0244036400d813a057436d802a8013001c004400b82c2015a004c0750a32020a003d16f006a002c0148017007e0024003800d0022006c0008179003e0b5c16e82e1068e45bc0208e3f00b202c40608049001d007e01480170022000400d817904fa026c13c80490041002e0148017014e002a008c02909e100360148017001a00a400b8011000213c2008c031007e001c01780a705ba0d1c0228011003e02f4058402f802e002c014d16f000e005c014802f0066036c071831d0186262c17b80c7003601fc0f94033800e005c0618029063a038c35a402f805200fc10a4029a2de029c003801701c60d1c0618009006200fc07480851d5a00a40208044803f00bc0774017800e059c01d801f002e00fc1aa80b722de02340038033010a030c01c8a6f09e100ee00f916f002e00fc003803b0296013c103403b809a007c8b78017007e) (q (ReplayFast.packedGroup 4 0x16c3fd80630056005400e802500e617cc0118013010200b4004930f0002166c0ad893501060eec466810d00f2028c3c6819b11461b9417e82432919009600f802b0c0a1de4029401b800e01aa002c0070009005e00587590ef2266403940078042222400b800b0046004c04080090b46499449a889d000e009400d8082804b004c9fd808722a2157a011c01f00ed0086015801f801a002a000cb790001006e33580008033199400040119ec60002007d0bf000100363698000801314c400040038d3a00060018000800f1f143de805c800b0eec0354003800e002404e8002800300240008005010602740db8095018500160008009000a019c0614005800e01d425f8001001e01a4307800d001200144c689911326243449e8067010217b49b980a90ada15bc3e289232236071c0788036800b00440078069001a00149dc80650baa45447808078800b0044007800d003224d400d86e50009006e00384f900d201d404f94f90f8a053a00cc081001e01a4042800d261e02a40399151117601e2002c00f00d20034002807922a202a2002c007126e0024053801f003210f406b80a9000e242403a80810bda12fc008800100be029c00780690c1e021400487c5000a03c488d847309fe04d409b81c7004649740d481da800b10f459f8b47038e) (ReplayFast.packedGroup 3 0x4c00080690042209c00b83ee800b018c040820500d616e4061800100d202140b0813b01ce00842dc83bd235a254c02a90bc8003002c30787fb000e00043e2806b0046004c04085ed001200440418005036e00540318089012e0eec03c803d0f1a45440cd8d0d131a4e8c51240158016000401180810022020c00281b70c2a00242f6801300420214003806b0ff6068400a807901321e3491e859b00e618143bc92a9113203dc2de4015800e01ac0d08001004602040088083000a06dc02f861502ee1784ab94005801600040118013010217b40078935113a454400280788023002c2f684bf00210006005801f0036))) (q (ReplayFast.packedGroup 2 0x24009800100d2242449a930f00e64504006802a8007008c0028079000e020c0db800b010217b4009800f127223f4239800100d20d1c001801900e64504010400780160204004801308e6018c0cd800100d200848a091ad00e61b942a1859b26160342002c023000201a4002801f016a00aa002c0050102) (q (ReplayFast.packedGroup 1 0x18c01180068003002c01180810006000403484412aa206b40fc80050dca03c49138e3f0105001e0f384f700070084001800122d601a2002c00b0102) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38193 : (runProg 6 (evenMask 217) (s38193,get4 s38193 0) p38193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h54 h78 h84 h87 h92 h96 h104 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3232,Z7795,(R u1 Z3 1)⟩,⟨(R u16 Z781 16),Z4713,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1528,Z6002,Z1528,Z1528⟩,⟨(R u109 Z2358 109),Z6954,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z163,Z3456,Z163,Z163⟩,⟨(R u87 Z1082 87),(R (R Z5020 u32 32) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1815 107),Z6318,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z7206,Z2575,Z2575⟩⟩,⟨⟨Z330,Z3665,Z330,Z330⟩,⟨(R u87 Z1199 87),Z5303,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2012,Z6584,Z2012,Z2012⟩,⟨Z2821,Z7442,Z2821,Z2821⟩⟩,⟨⟨Z489,Z3875,Z489,Z489⟩,⟨(R u92 Z1344 92),(R (R Z5667 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2228 107),Z6798,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2988 124),Z7600,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3267,(R Z7842 u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4792 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6066,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨Z2456,Z6979,Z2456,Z2456⟩⟩,⟨⟨Z194,Z3512,Z194,Z194⟩,⟨(R u54 Z1108 54),(R Z5089 u78 78),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1863,Z6368,Z1863,Z1863⟩,⟨Z2651,Z7246,Z2651,Z2651⟩⟩,⟨⟨Z356,Z3718,Z356,Z356⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R (R Z5380 u32 32) u84 84) u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2055,Z6646,Z2055,Z2055⟩,⟨Z2847,(R Z7476 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4012 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1383 u28 28),(R (R Z5755 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2247 43),Z6830,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7655,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R Z4864 u32 32) u96 96),Z934,Z934⟩,⟨Z1617,Z6136,Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z7030,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3559,Z261,Z261⟩,⟨Z1135,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1135,Z1135⟩,⟨(R u45 Z1899 45),Z6422,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2718 113),Z7398,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z3765,Z372,Z372⟩,⟨Z1292,(R (R Z5465 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2075,Z6717,Z2075,Z2075⟩,⟨(R (R Z2887 u104 104) u118 118),Z7514,(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4215 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1466,(R (R Z5775 u32 32) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2306 45),(R Z6869 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3117 45),Z7680,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R (R Z4927 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1771,Z6206,Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z7142,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3602,Z289,Z289⟩,⟨(R u87 Z1183 87),(R Z5197 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1956,Z6492,Z1956,Z1956⟩,⟨(R u54 Z2759 54),Z7418,(R u54 Z2759 54),(R u54 Z2759 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3821,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1325,(R (R Z5609 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2201,Z6779,Z2201,Z2201⟩,⟨Z2963,(R Z7556 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4558 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1503,Z5849,Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6932,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u54 Z3173 54),(R Z7722 u104 104),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3237,(R Z7805 u104 104),(R u1 Z8 1)⟩,⟨(R u16 Z788 16),Z4745,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1538,Z6012,Z1538,Z1538⟩,⟨(R Z2381 u78 78),Z6963,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z172,Z3465,Z172,Z172⟩,⟨Z1096,(R (R Z5057 u78 78) u84 84),Z1096,Z1096⟩,⟨(R u107 Z1828 107),(R Z6328 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7218,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3680,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1214,(R Z5343 u84 84),Z1214,Z1214⟩,⟨Z2021,Z6598,Z2021,Z2021⟩,⟨(R u87 Z2828 87),(R Z7455 u104 104),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,⟨(R u92 Z1348 92),(R (R Z5708 u32 32) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2233 107),Z6803,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,Z7611,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,(R (R Z4803 u32 32) u96 96),Z904,Z904⟩,⟨Z1584,(R Z6078 u104 104),Z1584,Z1584⟩,⟨(R Z2484 u80 80),Z7001,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z213 1),Z3522,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1112,(R Z5096 u78 78),Z1112,Z1112⟩,⟨Z1877,(R Z6378 u104 104),Z1877,Z1877⟩,⟨(R u124 Z2662 124),(R Z7259 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨Z1260,(R Z5384 u84 84),Z1260,Z1260⟩,⟨Z2059,(R Z6662 u104 104),Z2059,Z2059⟩,⟨(R u54 Z2852 54),Z7481,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4083 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1389 92),(R (R Z5760 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2270 107),Z6838,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3089 124),Z7662,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u23 23),Z4870,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6150,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7076 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3566,Z267,Z267⟩,⟨(R Z1144 u118 118),(R (R (R Z5155 u32 32) u78 78) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u109 Z1918 109),Z6442,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z7403,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z3794,Z382,Z382⟩,⟨Z1302,(R (R Z5469 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6724,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u104 104),Z7532,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4286 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1477,(R (R Z5781 u32 32) u96 96),Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6875,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3137 109),(R Z7699 u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1015 u28 28),(R Z4950 u84 84),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1778,Z6226,Z1778,Z1778⟩,⟨(R u54 (R u49 Z2528 49) 54),Z7188,(R u54 (R u49 Z2528 49) 54),(R u54 (R u49 Z2528 49) 54)⟩⟩,⟨⟨Z296,Z3613,Z296,Z296⟩,⟨(R u87 Z1187 87),Z5214,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1976,Z6504,Z1976,Z1976⟩,⟨Z2793,Z7423,Z2793,Z2793⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨(R Z1330 u28 28),(R (R Z5613 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2205,Z6784,Z2205,Z2205⟩,⟨(R Z2970 u60 60),Z7567,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4568 u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1510,Z5958,Z1510,Z1510⟩,⟨(R u109 Z2328 109),Z6937,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3197,Z7771,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3252,Z7817,(R u1 Z18 1)⟩,⟨Z830,(R Z4760 u78 78),Z830,Z830⟩,⟨Z1544,Z6028,Z1544,Z1544⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6968,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z180,Z3493,Z180,Z180⟩,⟨Z1100,(R (R Z5076 u78 78) u84 84),Z1100,Z1100⟩,⟨Z1849,Z6342,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z7230,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3691,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R (R Z5363 u32 32) u84 84) u96 96),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R Z2046 u104 104),Z6612,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2834,Z7460,Z2834,Z2834⟩⟩,⟨⟨Z509,Z3884,Z509,Z509⟩,⟨Z1352,(R (R Z5712 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u107 Z2237 107),Z6811,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7626,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3301 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4834,Z908,Z908⟩,⟨(R (R Z1596 u23 23) u32 32),Z6110,(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u49 Z2491 49),Z7006,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,(R Z5119 u78 78),Z1122,Z1122⟩,⟨(R Z1884 u104 104),Z6394,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2677 u84 84),Z7267,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z364 16),Z3741,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1276,(R Z5392 u84 84),Z1276,Z1276⟩,⟨Z2063,Z6682,Z2063,Z2063⟩,⟨(R u54 Z2856 54),Z7489,(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z565,(R (R (R Z4149 u32 32) u78 78) u96 96),Z565,Z565⟩,⟨(R u92 Z1395 92),(R (R Z5764 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6851,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3095 124),(R Z7667 u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z981 87),Z4878,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,Z6174,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z7095,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z271,Z3575,Z271,Z271⟩,⟨(R u87 Z1175 87),(R Z5166 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1931 109),Z6458,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u54 Z2746 54),Z7409,(R u54 Z2746 54),(R u54 Z2746 54)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3810,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1307,Z5482,Z1307,Z1307⟩,⟨Z2176,Z6739,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7537,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4432 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1493,(R (R Z5788 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u109 Z2315 109),Z6889,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),Z7704,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3418,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1065 u23 23),(R (R Z5002 u32 32) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1782,Z6298,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z7193,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u87 Z1191 87),(R (R Z5268 u32 32) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z1992 u104 104) u118 118),Z6526,(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R Z2809 u23 23),(R Z7428 u104 104),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z472,Z3847,Z472,Z472⟩,⟨(R u92 Z1336 92),Z5641,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2213 43),Z6788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R Z7572 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z767,(R (R Z4572 u32 32) u96 96),Z767,Z767⟩,⟨Z1516,Z5974,Z1516,Z1516⟩,⟨(R u45 Z2333 45),Z6941,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u118 118),Z7777,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3262,(R Z7834 u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1554,Z6046,Z1554,Z1554⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6973,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3500,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u54 Z1104 54),(R (R Z5083 u78 78) u84 84),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1856,Z6348,Z1856,Z1856⟩,⟨Z2628,Z7237,Z2628,Z2628⟩⟩,⟨⟨Z348,Z3712,Z348,Z348⟩,⟨(R u87 Z1230 87),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2051,Z6628,Z2051,Z2051⟩,⟨(R u54 Z2843 54),Z7467,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u43 Z522 43),(R Z3980 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1371,Z5741,Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z6822,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),Z7642,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3314 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u84 84),(R (R Z4860 u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u87 Z1613 87),Z6121,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2496 49),Z7021,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3551,Z244,Z244⟩,⟨Z1127,(R Z5140 u78 78),Z1127,Z1127⟩,⟨(R Z1888 u104 104),Z6406,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2692 49),(R Z7278 u104 104),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3760,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1281,(R (R Z5444 u32 32) u96 96),Z1281,Z1281⟩,⟨Z2067,Z6710,Z2067,Z2067⟩,⟨Z2871,(R Z7506 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u92 Z594 92),(R Z4172 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5770 u32 32) u96 96),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6857 u104 104),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3099 124),(R Z7675 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z993,Z4900,Z993,Z993⟩,⟨Z1756,Z6190,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z7109,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z3595,Z277,Z277⟩,⟨(R u87 Z1179 87),(R Z5178 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u54 Z1949 54),Z6466,(R u54 Z1949 54),(R u54 Z1949 54)⟩,⟨(R u54 Z2751 54),Z7414,(R u54 Z2751 54),(R u54 Z2751 54)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3816,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1315,(R (R Z5588 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2196,Z6755,Z2196,Z2196⟩,⟨Z2946,Z7544,Z2946,Z2946⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4516 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1498,Z5818,Z1498,Z1498⟩,⟨(R u109 Z2320 109),Z6904,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3153,Z7710,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z159,Z3436,Z159,Z159⟩,⟨(R u87 Z1071 87),(R (R Z5015 u32 32) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1793 43),Z6306,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z7197,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3652,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1195 87),(R (R Z5272 u32 32) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1996,Z6572,Z1996,Z1996⟩,⟨(R u87 Z2817 87),Z7435,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z483,Z3866,Z483,Z483⟩,⟨Z1340,(R (R Z5663 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u43 Z2222 43),Z6793,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2984 124),Z7587,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4583 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1524,Z5986,Z1524,Z1524⟩,⟨(R u45 Z2338 45),Z6946,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3210 u118 118),(R Z7786 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3234,Z7796,(R u1 Z4 1)⟩,⟨(R u16 Z782 16),Z4715,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1529,(R Z6006 u104 104),Z1529,Z1529⟩,⟨(R u109 Z2360 109),Z6959,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z164,Z3458,Z164,Z164⟩,⟨(R u87 Z1083 87),Z5023,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1818 107),Z6320,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z7207,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3671,Z331,Z331⟩,⟨(R u87 Z1200 87),Z5309,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,Z6590,Z2017,Z2017⟩,⟨(R u87 Z2822 87),Z7443,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z495,Z3876,Z495,Z495⟩,⟨(R u92 Z1345 92),(R (R Z5668 u32 32) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2229 107),Z6799,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,Z7602,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3272,Z7848,(R u65 Z28 65)⟩,⟨Z883,(R Z4793 u84 84),Z883,Z883⟩,⟨(R Z1570 u78 78),Z6070,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨Z2473,Z6980,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z195 1),Z3517,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1109,(R Z5090 u78 78),Z1109,Z1109⟩,⟨Z1866,Z6370,Z1866,Z1866⟩,⟨(R Z2653 u60 60),Z7247,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨Z1254,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1254,Z1254⟩,⟨Z2056,Z6650,Z2056,Z2056⟩,⟨Z2849,(R Z7477 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u107 Z547 107),Z4032,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1385 u28 28),(R (R Z5756 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2249 43),(R Z6833 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3083 124),Z7657,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4866 u32 32) u96 96),Z936,Z936⟩,⟨(R u87 Z1618 87),Z6138,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),Z7036,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3560,Z262,Z262⟩,⟨Z1138,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1138,Z1138⟩,⟨(R u45 Z1904 45),(R Z6426 u104 104),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2719 113),Z7399,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3769,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1293,(R (R Z5466 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6718,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u118 118),Z7517,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4216 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1467,(R (R Z5777 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u45 Z2307 45),(R Z6871 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3119 45),Z7686,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,(R (R (R Z4942 u32 32) u84 84) u96 96),Z1002,Z1002⟩,⟨Z1772,(R Z6210 u104 104),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z7144,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3603,Z292,Z292⟩,⟨(R u87 Z1184 87),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u54 Z1959 54),Z6497,(R u54 Z1959 54),(R u54 Z1959 54)⟩,⟨(R u54 Z2760 54),Z7420,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R (R Z5610 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2202,Z6780,Z2202,Z2202⟩,⟨Z2965,Z7558,Z2965,Z2965⟩⟩,⟨⟨Z688,(R (R Z4560 u32 32) u96 96),Z688,Z688⟩,⟨Z1506,Z5864,Z1506,Z1506⟩,⟨(R u109 Z2325 109),Z6933,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u54 Z3176 54),Z7732,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3241,(R Z7807 u104 104),(R u1 Z9 1)⟩,⟨(R u16 Z790 16),(R (R Z4752 u78 78) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1539,Z6018,Z1539,Z1539⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6964,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3488,Z174,Z174⟩,⟨Z1097,(R Z5058 u78 78),Z1097,Z1097⟩,⟨(R u107 Z1830 107),Z6330,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),Z7226,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,Z3682,Z335,Z335⟩,⟨Z1217,(R Z5347 u84 84),Z1217,Z1217⟩,⟨Z2041,Z6600,Z2041,Z2041⟩,⟨Z2830,Z7456,Z2830,Z2830⟩⟩,⟨⟨(R Z506 u78 78),Z3881,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1349 92),(R (R Z5709 u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2234 107),Z6805,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z7618 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3295 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4805,Z905,Z905⟩,⟨Z1585,Z6082,Z1585,Z1585⟩,⟨(R (R Z2485 u80 80) u104 104),Z7002,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u54 Z1113 54),(R Z5098 u78 78),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1878,Z6382,Z1878,Z1878⟩,⟨(R u124 Z2665 124),Z7260,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3735,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1266,(R Z5385 u84 84),Z1266,Z1266⟩,⟨Z2060,(R Z6670 u104 104),Z2060,Z2060⟩,⟨(R u54 Z2853 54),Z7482,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4084 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1390 92),(R (R Z5761 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6848,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7664,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u23 23),Z4871,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6158,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z7077,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3569,Z268,Z268⟩,⟨(R Z1145 u118 118),(R (R (R Z5156 u32 32) u78 78) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u109 Z1924 109),Z6446,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2731 u118 118),(R Z7405 u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z385,Z3795,Z385,Z385⟩,⟨Z1304,(R (R Z5471 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6725 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2892 u104 104) u118 118),(R Z7533 u104 104),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4330 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1489,(R (R Z5782 u32 32) u96 96),Z1489,Z1489⟩,⟨(R u45 Z2312 45),Z6882,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3139 109),Z7700,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R (R Z4956 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1779,Z6232,Z1779,Z1779⟩,⟨(R u54 (R u49 Z2529 49) 54),Z7189,(R u54 (R u49 Z2529 49) 54),(R u54 (R u49 Z2529 49) 54)⟩⟩,⟨⟨(R Z297 u78 78),Z3620,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1188 87),(R (R Z5237 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1987,Z6506,Z1987,Z1987⟩,⟨Z2795,Z7425,Z2795,Z2795⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨(R Z1333 u28 28),(R (R Z5615 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2206,Z6785,Z2206,Z2206⟩,⟨Z2971,Z7569,Z2971,Z2971⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4569 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1513,Z5962,Z1513,Z1513⟩,⟨(R u45 Z2330 45),Z6938,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3200,Z7774,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,(R Z7822 u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1545 u32 32),Z6034,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6969,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z182,Z3495,Z182,Z182⟩,⟨Z1101,(R (R Z5077 u78 78) u84 84),Z1101,Z1101⟩,⟨Z1850,Z6345,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z7231,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3707,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1224 u23 23),(R Z5368 u84 84),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2047 u104 104),Z6622,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2840,Z7461,Z2840,Z2840⟩⟩,⟨⟨(R Z510 u78 78),Z3885,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(R (R Z5713 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R Z6812 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7632,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3302 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z4839 u32 32) u96 96),Z926,Z926⟩,⟨(R u87 Z1609 87),Z6112,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2492 49),Z7007,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1123,(R Z5127 u78 78),Z1123,Z1123⟩,⟨(R Z1885 u104 104),Z6400,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2681,Z7270,Z2681,Z2681⟩⟩,⟨⟨Z365,Z3756,Z365,Z365⟩,⟨Z1278,(R (R Z5433 u32 32) u96 96),Z1278,Z1278⟩,⟨Z2064,Z6688,Z2064,Z2064⟩,⟨Z2858,Z7492,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1401,(R (R Z5766 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u107 Z2275 107),Z6853,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7668,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z4879,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1742,Z6178,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z7098,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3589,Z272,Z272⟩,⟨(R u87 Z1176 87),(R Z5168 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,Z6460,Z1939,Z1939⟩,⟨(R u54 Z2748 54),Z7410,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R Z402 u104 104),Z3811,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1312,Z5484,Z1312,Z1312⟩,⟨Z2177,(R Z6742 u104 104),Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7538,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4474 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1494,Z5791,Z1494,Z1494⟩,⟨(R u109 Z2316 109),Z6892,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3147 109),Z7705,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z139,Z3432,Z139,Z139⟩,⟨Z1067,(R (R Z5012 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1784,Z6300,Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z7194,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3637,Z309,Z309⟩,⟨(R u87 Z1192 87),(R (R Z5269 u32 32) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z1993 u104 104) u118 118),Z6530,(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R Z2810 u23 23),Z7429,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z475,Z3848,Z475,Z475⟩,⟨(R u92 Z1337 92),Z5645,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2216 43),Z6790,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2976 124),Z7573,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4574 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1517,Z5976,Z1517,Z1517⟩,⟨(R u45 Z2334 45),Z6943,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z7781,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,(R Z7835 u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4768 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1563,Z6050,Z1563,Z1563⟩,⟨Z2435,Z6975,Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),Z3501,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u54 Z1105 54),(R (R Z5084 u78 78) u84 84),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨Z2635,Z7239,Z2635,Z2635⟩⟩,⟨⟨Z353,Z3713,Z353,Z353⟩,⟨(R u87 Z1231 87),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,(R Z6630 u104 104),Z2052,Z2052⟩,⟨(R u54 Z2844 54),(R Z7468 u104 104),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u43 Z531 43),Z3984,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1372,Z5745,Z1372,Z1372⟩,⟨(R u43 Z2243 43),(R Z6823 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),Z7652,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u84 84),(R (R Z4861 u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1614,Z6126,Z1614,Z1614⟩,⟨(R u49 Z2497 49),(R Z7022 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3553,Z247,Z247⟩,⟨Z1129,(R Z5142 u78 78),Z1129,Z1129⟩,⟨(R Z1889 u104 104),Z6414,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2693 49),(R Z7281 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z369,Z3761,Z369,Z369⟩,⟨Z1283,(R (R Z5454 u32 32) u96 96),Z1283,Z1283⟩,⟨Z2068,Z6712,Z2068,Z2068⟩,⟨Z2873,Z7507,Z2873,Z2873⟩⟩,⟨⟨(R u92 Z599 92),(R Z4183 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5772 u32 32) u96 96),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2298 45),Z6858,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,(R Z7676 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,(R (R Z4905 u78 78) u84 84),Z995,Z995⟩,⟨Z1768,Z6198,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z7117,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3596,Z283,Z283⟩,⟨(R u87 Z1180 87),(R Z5181 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1950,(R Z6469 u104 104),Z1950,Z1950⟩,⟨(R u54 Z2754 54),Z7415,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨Z1316,(R (R Z5598 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2197,Z6757,Z2197,Z2197⟩,⟨Z2952,Z7545,Z2952,Z2952⟩⟩,⟨⟨Z676,(R (R Z4554 u32 32) u96 96),Z676,Z676⟩,⟨Z1499,Z5828,Z1499,Z1499⟩,⟨(R u109 Z2321 109),Z6905,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7711,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z160,Z3451,Z160,Z160⟩,⟨(R u87 Z1072 87),(R (R Z5016 u32 32) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z1801 43),Z6313,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),Z7200,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3653,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1196 87),(R (R Z5273 u32 32) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2000,Z6574,Z2000,Z2000⟩,⟨Z2818,Z7436,Z2818,Z2818⟩⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,⟨Z1341,(R (R Z5664 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u43 Z2225 43),Z6794,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2985 124),Z7597,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z776,(R (R Z4584 u32 32) u96 96),Z776,Z776⟩,⟨Z1525,Z5994,Z1525,Z1525⟩,⟨(R u45 Z2339 45),Z6947,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,Z7788,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3235,Z7802,(R u1 Z5 1)⟩,⟨(R u16 Z784 16),Z4716,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1536,(R Z6008 u104 104),Z1536,Z1536⟩,⟨(R u109 Z2361 109),Z6960,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z166,Z3460,Z166,Z166⟩,⟨Z1093,Z5030,Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z6322,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7208,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3672,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1201,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1201,Z1201⟩,⟨Z2018,Z6594,Z2018,Z2018⟩,⟨(R u87 Z2823 87),Z7453,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z500,Z3878,Z500,Z500⟩,⟨(R u92 Z1346 92),(R (R Z5670 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2230 107),(R Z6800 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,Z7603,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R Z4794 u84 84),Z894,Z894⟩,⟨(R (R Z1571 u78 78) u96 96),Z6072,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R Z2482 u104 104),Z6981,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3519,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u54 Z1110 54),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1867,Z6372,Z1867,Z1867⟩,⟨(R Z2654 u60 60),Z7257,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3721,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R Z5382 u84 84),Z1255,Z1255⟩,⟨Z2057,(R Z6654 u104 104),Z2057,Z2057⟩,⟨Z2850,(R Z7478 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4081 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1387 92),(R (R Z5757 u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2251 43),Z6834,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7658,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,(R (R Z4867 u32 32) u96 96),Z945,Z945⟩,⟨(R Z1621 u96 96),Z6142,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2508 113),Z7069,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3563,Z263,Z263⟩,⟨Z1142,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1142,Z1142⟩,⟨(R u45 Z1905 45),Z6430,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),Z7400,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z376,Z3773,Z376,Z376⟩,⟨Z1299,(R (R Z5467 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6719,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2889 u104 104) u118 118),Z7521,(R (R Z2889 u104 104) u118 118),(R (R Z2889 u104 104) u118 118)⟩⟩,⟨⟨(R Z613 u80 80),Z4236,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,(R (R Z5778 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u45 Z2309 45),(R Z6872 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),Z7687,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z4946 u84 84),Z1005,Z1005⟩,⟨Z1774,Z6214,Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z7158 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3604,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1185 87),(R Z5203 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u54 Z1962 54),Z6498,(R u54 Z1962 54),(R u54 Z1962 54)⟩,⟨Z2787,Z7421,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z5611 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2203,Z6781,Z2203,Z2203⟩,⟨Z2966,Z7559,Z2966,Z2966⟩⟩,⟨⟨Z696,(R (R Z4564 u32 32) u96 96),Z696,Z696⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨(R u109 Z2326 109),Z6934,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3181,Z7769,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3242,Z7809,(R u1 Z12 1)⟩,⟨(R u16 Z792 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1540 u32 32),Z6022,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6965 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z176,Z3489,Z176,Z176⟩,⟨Z1098,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1833,Z6332,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7227,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3684,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1220,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1220,Z1220⟩,⟨(R Z2043 u104 104),(R Z6605 u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u87 Z2831 87),Z7458,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z507 u78 78),Z3882,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,(R (R Z5710 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u107 Z2235 107),Z6806,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R Z7620 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3296 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,(R (R Z4828 u32 32) u96 96),Z906,Z906⟩,⟨Z1588,Z6094,Z1588,Z1588⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7003 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3525,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u54 Z1114 54),(R Z5101 u78 78),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,⟨(R u124 Z2668 124),Z7263,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z362 16),Z3737,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1267,(R Z5388 u84 84),Z1267,Z1267⟩,⟨Z2061,(R Z6672 u104 104),Z2061,Z2061⟩,⟨(R u54 Z2854 54),Z7487,(R u54 Z2854 54),(R u54 Z2854 54)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4124 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1391 92),(R (R Z5762 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2272 107),Z6849,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7665,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z962 u23 23),Z4872,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6162,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z7081,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3572,Z269,Z269⟩,⟨(R Z1146 u118 118),(R Z5157 u78 78),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 Z1925 109),Z6448,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u54 Z2742 54),Z7406,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z391,Z3799,Z391,Z391⟩,⟨Z1305,(R (R Z5472 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2155,Z6726,Z2155,Z2155⟩,⟨Z2893,Z7534,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4332 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1490,(R (R Z5784 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u109 Z2313 109),Z6883,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3141 109),Z7702,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1063 u23 23),(R (R Z4981 u32 32) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1780,Z6294,Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z7190,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3632,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z5248 u32 32) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R Z1990 u104 104) u118 118),(R Z6510 u104 104),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨Z2801,Z7426,Z2801,Z2801⟩⟩,⟨⟨Z469,Z3842,Z469,Z469⟩,⟨(R u92 Z1334 92),(R (R Z5616 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2210 43),Z6786,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2972 u60 60),Z7570,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z750,(R (R Z4570 u32 32) u96 96),Z750,Z750⟩,⟨Z1514,Z5970,Z1514,Z1514⟩,⟨(R u45 Z2331 45),Z6939,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3203,Z7775,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3260,Z7826,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1550,Z6042,Z1550,Z1550⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6970,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z3496,Z185,Z185⟩,⟨(R u54 Z1102 54),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1853,Z6346,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7232 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3708,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R (R Z5373 u32 32) u84 84) u96 96),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2048,Z6624,Z2048,Z2048⟩,⟨(R u54 Z2841 54),Z7463,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z3935 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(R (R Z5715 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u107 Z2239 107),Z6813,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7634,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3304,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R (R Z4849 u32 32) u96 96),Z927,Z927⟩,⟨Z1610,Z6114,Z1610,Z1610⟩,⟨(R u49 Z2493 49),Z7008,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3548,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨(R Z1886 u104 104),Z6402,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7271,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z366,Z3758,Z366,Z366⟩,⟨Z1279,Z5435,Z1279,Z1279⟩,⟨Z2065,Z6702,Z2065,Z2065⟩,⟨Z2859,Z7496,Z2859,Z2859⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4151 u32 32) u78 78) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1412,(R (R Z5767 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6854,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7672,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,Z4894,Z990,Z990⟩,⟨Z1754,Z6182,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z7101 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z273,Z3591,Z273,Z273⟩,⟨(R u87 Z1177 87),(R Z5170 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,Z6462,Z1943,Z1943⟩,⟨(R u54 Z2749 54),Z7411,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3813,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1313,Z5487,Z1313,Z1313⟩,⟨Z2178,Z6749,Z2178,Z2178⟩,⟨(R u113 Z2937 113),Z7539,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4476 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1495,Z5792,Z1495,Z1495⟩,⟨(R u109 Z2317 109),Z6902,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3150 109),(R Z7706 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,⟨(R Z1068 u23 23),(R (R Z5013 u32 32) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1789 43),Z6302,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z7195,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3639,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R (R Z5270 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1994 u118 118),Z6532,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2815,Z7432,Z2815,Z2815⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1338,Z5648,Z1338,Z1338⟩,⟨(R u43 Z2217 43),Z6791,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2979,Z7576,Z2979,Z2979⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4576 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1518,Z5978,Z1518,Z1518⟩,⟨(R u45 Z2335 45),Z6944,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u118 118),(R Z7782 u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,(R Z7836 u104 104),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4774 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6052,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u16 Z2453 16),(R Z6976 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z192 u84 84),Z3503,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1106,(R (R Z5086 u78 78) u84 84),Z1106,Z1106⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨Z2647,Z7240,Z2647,Z2647⟩⟩,⟨⟨Z354,Z3715,Z354,Z354⟩,⟨(R u87 Z1237 87),(R (R (R Z5377 u32 32) u84 84) u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2053,Z6634,Z2053,Z2053⟩,⟨Z2845,Z7469,Z2845,Z2845⟩⟩,⟨⟨(R u43 Z532 43),Z4008,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1373,(R (R Z5753 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u43 Z2244 43),Z6824,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),Z7653,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u84 84),(R (R Z4862 u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u87 Z1615 87),Z6133,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2499 49),(R Z7024 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z255,Z3555,Z255,Z255⟩,⟨Z1132,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1132,Z1132⟩,⟨Z1890,Z6418,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7282 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3762,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1286,Z5456,Z1286,Z1286⟩,⟨Z2069,Z6713,Z2069,Z2069⟩,⟨Z2875,Z7511,Z2875,Z2875⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4213 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5773 u32 32) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2299 45),Z6862,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3108 45),(R Z7677 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,(R (R (R Z4911 u32 32) u78 78) u96 96),Z996,Z996⟩,⟨Z1769,Z6202,Z1769,Z1769⟩,⟨Z2522,(R Z7139 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z285,Z3598,Z285,Z285⟩,⟨(R u87 Z1181 87),(R Z5185 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u54 Z1953 54),Z6476,(R u54 Z1953 54),(R u54 Z1953 54)⟩,⟨(R u54 Z2756 54),Z7416,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,Z5603,Z1317,Z1317⟩,⟨Z2199,(R Z6758 u104 104),Z2199,Z2199⟩,⟨Z2953,(R Z7552 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4556 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5830,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6908,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u54 Z3169 54),Z7717,(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩⟩,⟨⟨⟨Z161,Z3452,Z161,Z161⟩,⟨Z1076,(R (R Z5017 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u43 Z1802 43),Z6314,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),Z7201,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3654,Z328,Z328⟩,⟨(R u87 Z1197 87),(R (R Z5275 u32 32) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2006,(R Z6578 u104 104),Z2006,Z2006⟩,⟨Z2819,(R Z7438 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z485,Z3873,Z485,Z485⟩,⟨Z1342,(R (R Z5665 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u107 Z2226 107),Z6795,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2986 124),Z7598,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4586 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1526,Z5998,Z1526,Z1526⟩,⟨(R u109 Z2356 109),Z6950,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3216,Z7789,Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3236,(R Z7803 u104 104),(R u1 Z7 1)⟩,⟨(R u16 Z786 16),(R (R Z4741 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1537,Z6010,Z1537,Z1537⟩,⟨(R u109 Z2363 109),Z6962,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z167,Z3462,Z167,Z167⟩,⟨Z1095,Z5032,Z1095,Z1095⟩,⟨(R u107 Z1827 107),(R Z6326 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z7215,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z333,Z3675,Z333,Z333⟩,⟨Z1213,(R Z5319 u84 84),Z1213,Z1213⟩,⟨Z2020,Z6596,Z2020,Z2020⟩,⟨Z2827,Z7454,Z2827,Z2827⟩⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,⟨(R u92 Z1347 92),(R (R Z5671 u32 32) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2232 107),Z6801,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2991,Z7604,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3291 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z898,(R Z4797 u84 84),Z898,Z898⟩,⟨Z1572,Z6074,Z1572,Z1572⟩,⟨(R (R Z2483 u80 80) u104 104),Z6991,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u54 Z1111 54),(R Z5094 u78 78),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1873,Z6374,Z1873,Z1873⟩,⟨(R u124 Z2659 124),Z7258,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z359,Z3722,Z359,Z359⟩,⟨Z1257,(R Z5383 u84 84),Z1257,Z1257⟩,⟨Z2058,(R Z6656 u104 104),Z2058,Z2058⟩,⟨(R u54 Z2851 54),Z7480,(R u54 Z2851 54),(R u54 Z2851 54)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4082 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1388 92),(R (R Z5759 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2269 107),Z6837,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7659,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u23 23),Z4868,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6145 u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z7073,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z264,Z3564,Z264,Z264⟩,⟨(R Z1143 u118 118),(R (R (R Z5153 u32 32) u78 78) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1913,Z6438,Z1913,Z1913⟩,⟨(R u113 Z2725 113),Z7402,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z380,Z3774,Z380,Z380⟩,⟨Z1301,(R (R Z5468 u32 32) u96 96),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6722,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2890 u104 104) u118 118),Z7531,(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨Z618,(R (R (R Z4276 u32 32) u84 84) u96 96),Z618,Z618⟩,⟨Z1471,(R (R Z5779 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u45 Z2310 45),(R Z6873 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3134 109),Z7697,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,(R Z4947 u84 84),Z1008,Z1008⟩,⟨Z1775,Z6222,Z1775,Z1775⟩,⟨(R u54 (R u49 Z2527 49) 54),(R Z7160 u104 104),(R u54 (R u49 Z2527 49) 54),(R u54 (R u49 Z2527 49) 54)⟩⟩,⟨⟨(R Z295 u78 78),Z3606,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1186 87),(R (R Z5212 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1965,Z6499,Z1965,Z1965⟩,⟨Z2792,Z7422,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1328 u28 28),(R (R Z5612 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2204,Z6782,Z2204,Z2204⟩,⟨(R Z2968 u60 60),Z7566,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z724,(R (R Z4566 u32 32) u96 96),Z724,Z724⟩,⟨Z1509,Z5956,Z1509,Z1509⟩,⟨(R u109 Z2327 109),Z6935,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3188,(R Z7770 u104 104),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3246,Z7811,(R u1 Z16 1)⟩,⟨(R u16 Z795 16),(R Z4759 u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1541 u32 32),Z6026,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6966,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3491,Z178,Z178⟩,⟨(R u54 Z1099 54),(R Z5065 u78 78),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1837,Z6338,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7229,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3690,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1222 u23 23) u32 32),(R Z5358 u84 84),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R Z2044 u104 104),Z6610,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u87 Z2833 87),Z7459,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z508 u78 78),Z3883,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,(R (R Z5711 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u107 Z2236 107),Z6809,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7622 u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3298,Z35,Z35⟩,⟨Z907,Z4831,Z907,Z907⟩,⟨Z1591,Z6102,Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z7004,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u54 Z1115 54),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1883,Z6390,Z1883,Z1883⟩,⟨(R u124 Z2671 124),Z7264,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z363,Z3739,Z363,Z363⟩,⟨Z1275,(R Z5391 u84 84),Z1275,Z1275⟩,⟨Z2062,Z6678,Z2062,Z2062⟩,⟨(R u54 Z2855 54),Z7488,(R u54 Z2855 54),(R u54 Z2855 54)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4148 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1394 92),(R (R Z5763 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2273 107),(R Z6850 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7666,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z980 87),Z4874,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6168,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7089 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3574,Z270,Z270⟩,⟨(R Z1147 u118 118),(R Z5165 u78 78),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u109 Z1930 109),Z6450,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u54 Z2745 54),Z7408,(R u54 Z2745 54),(R u54 Z2745 54)⟩⟩,⟨⟨(R Z400 u80 80),Z3800,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1306,Z5473,Z1306,Z1306⟩,⟨Z2175,Z6736,Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z7536,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4430 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1491,(R (R Z5785 u32 32) u96 96),Z1491,Z1491⟩,⟨(R u109 Z2314 109),Z6886,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),Z7703,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1064 u23 23),(R (R Z4992 u32 32) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1781,Z6296,Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z7191,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3633,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1190 87),(R (R Z5258 u32 32) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1991 u104 104),Z6514,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2804,Z7427,Z2804,Z2804⟩⟩,⟨⟨Z471,Z3845,Z471,Z471⟩,⟨(R u92 Z1335 92),Z5626,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2212 43),(R Z6787 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2973 124),Z7571,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z762,(R (R Z4571 u32 32) u96 96),Z762,Z762⟩,⟨Z1515,Z5972,Z1515,Z1515⟩,⟨(R u45 Z2332 45),(R Z6940 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u118 118),(R Z7776 u104 104),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3261,Z7832,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,Z6044,Z1552,Z1552⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6971,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3498,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1103,(R (R Z5080 u78 78) u84 84),Z1103,Z1103⟩,⟨Z1854,Z6347,Z1854,Z1854⟩,⟨Z2626,Z7236,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z346 87),Z3710,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1227 u32 32),(R (R (R Z5374 u32 32) u84 84) u96 96),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2050,Z6626,Z2050,Z2050⟩,⟨(R u54 Z2842 54),Z7466,(R u54 Z2842 54),(R u54 Z2842 54)⟩⟩,⟨⟨Z512,Z3976,Z512,Z512⟩,⟨Z1360,(R (R Z5716 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6820,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),Z7641,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3307 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,(R (R Z4859 u32 32) u96 96),Z929,Z929⟩,⟨(R u87 Z1612 87),Z6118,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2495 49),Z7015,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1126,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1887,Z6404,Z1887,Z1887⟩,⟨(R u54 (R u49 Z2688 49) 54),Z7277,(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩⟩,⟨⟨(R u16 Z367 16),Z3759,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1280,Z5441,Z1280,Z1280⟩,⟨Z2066,Z6708,Z2066,Z2066⟩,⟨Z2865,Z7503,Z2865,Z2865⟩⟩,⟨⟨Z593,(R (R (R Z4152 u32 32) u78 78) u96 96),Z593,Z593⟩,⟨(R u92 Z1442 92),(R (R Z5769 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2277 107),Z6855,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7673 u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z87,Z87⟩,⟨Z992,Z4896,Z992,Z992⟩,⟨Z1755,Z6186,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z7102,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3593,Z276,Z276⟩,⟨(R u87 Z1178 87),(R Z5174 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u54 Z1946 54),Z6464,(R u54 Z1946 54),(R u54 Z1946 54)⟩,⟨(R u54 Z2750 54),Z7412,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3814,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1314,Z5504,Z1314,Z1314⟩,⟨Z2180,Z6753,Z2180,Z2180⟩,⟨Z2942,Z7541,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4514 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1497,Z5807,Z1497,Z1497⟩,⟨(R u109 Z2318 109),Z6903,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 Z3151 109),Z7707,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z158,Z3434,Z158,Z158⟩,⟨(R u87 Z1070 87),(R (R Z5014 u32 32) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1792 43),Z6304,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),(R Z7196 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3641,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R (R Z5271 u32 32) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R (R Z1995 u104 104) u118 118),Z6570,(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z2816,Z7433,Z2816,Z2816⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨Z1339,(R (R Z5653 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u43 Z2219 43),Z6792,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u124 Z2983 124),Z7577,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4582 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1519,Z5984,Z1519,Z1519⟩,⟨(R u45 Z2336 45),Z6945,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3209 u118 118),(R Z7784 u104 104),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3266,(R Z7841 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6058,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u16 Z2455 16),Z6977,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z193 u84 84),Z3506,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1107,(R (R Z5087 u78 78) u84 84),Z1107,Z1107⟩,⟨Z1862,Z6366,Z1862,Z1862⟩,⟨(R Z2650 u60 60),(R Z7242 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),Z3716,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1243,(R (R (R Z5378 u32 32) u84 84) u96 96),Z1243,Z1243⟩,⟨Z2054,Z6642,Z2054,Z2054⟩,⟨Z2846,(R Z7474 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4010 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1377,(R (R Z5754 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u43 Z2246 43),Z6828,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R Z7654 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),(R (R Z4863 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u87 Z1616 87),Z6134,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2505 49),(R Z7026 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3557,Z256,Z256⟩,⟨Z1133,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1133,Z1133⟩,⟨(R u45 Z1892 45),Z6420,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),Z7292,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3763,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1287,(R (R Z5464 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2072,Z6716,Z2072,Z2072⟩,⟨Z2884,Z7513,Z2884,Z2884⟩⟩,⟨⟨Z606,(R (R Z4214 u32 32) u96 96),Z606,Z606⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5774 u32 32) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 Z2301 45),(R Z6863 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),Z7679,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3380,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z4921 u84 84),Z999,Z999⟩,⟨Z1770,Z6204,Z1770,Z1770⟩,⟨(R u54 (R u49 Z2523 49) 54),Z7140,(R u54 (R u49 Z2523 49) 54),(R u54 (R u49 Z2523 49) 54)⟩⟩,⟨⟨Z286,Z3601,Z286,Z286⟩,⟨(R u87 Z1182 87),(R Z5196 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u54 Z1955 54),Z6486,(R u54 Z1955 54),(R u54 Z1955 54)⟩,⟨(R u54 Z2757 54),(R Z7417 u104 104),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,(R (R Z5608 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2200,Z6762,Z2200,Z2200⟩,⟨Z2956,(R Z7554 u104 104),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4557 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1501,Z5831,Z1501,Z1501⟩,⟨(R u109 Z2323 109),Z6916,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3171,(R Z7721 u104 104),Z3171,Z3171⟩⟩⟩,⟨⟨⟨Z162,Z3454,Z162,Z162⟩,⟨Z1077,(R (R Z5019 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u43 Z1804 43),Z6316,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2574 u118 118),Z7204,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u87 Z329 87),Z3656,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1198 87),(R (R Z5276 u32 32) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2008,Z6582,Z2008,Z2008⟩,⟨(R u87 Z2820 87),Z7439,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z488,Z3874,Z488,Z488⟩,⟨Z1343,(R (R Z5666 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u107 Z2227 107),Z6797,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2987 124),(R Z7599 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4588 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1527,Z6000,Z1527,Z1527⟩,⟨(R u109 Z2357 109),(R Z6953 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3220,Z7790,Z3220,Z3220⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38193 ok38193)
