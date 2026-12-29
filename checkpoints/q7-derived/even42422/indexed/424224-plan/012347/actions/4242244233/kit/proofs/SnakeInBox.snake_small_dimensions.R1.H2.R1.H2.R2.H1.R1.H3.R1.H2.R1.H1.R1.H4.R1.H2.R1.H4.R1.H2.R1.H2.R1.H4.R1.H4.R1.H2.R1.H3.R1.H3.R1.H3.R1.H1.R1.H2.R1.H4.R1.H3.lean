import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s31802 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 216397) (lf 3589) (lf 3589)) (node (lf 6588487205) (lf 27669325852) (lf 6588487205) (lf 6588487205)) (node (lf 32132931275) (lf 15971283161130) (lf 32132931275) (lf 32132931275)) (node (lf 32408717997) (lf 8601364872617002) (lf 32408717997) (lf 32408717997))) (node (node (lf 70279) (lf 213919) (lf 70279) (lf 70279)) (node (lf 10700453750265872) (lf 11978409008158) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 32941386437) (lf 7329637663262728) (lf 32941386437) (lf 32941386437)) (node (lf 34557255401) (lf 8387374836385852) (lf 34557255401) (lf 34557255401))) (node (node (lf 7259959083209862) (lf 23396663342) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 11126791401138220) (lf 14179591298094) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 25475661) (lf 7329639273875476) (lf 25475661) (lf 25475661)) (lf 130811)) (node (node (lf 15281266961550) (lf 19344157712) (lf 15281266961550) (lf 15281266961550)) (node (lf 10890808901) (lf 34124394560) (lf 10890808901) (lf 10890808901)) (node (lf 29151847) (lf 8316453114640420) (lf 29151847) (lf 29151847)) (lf 208137))) (node (node (node (lf 83591) (lf 218455) (lf 83591) (lf 83591)) (node (lf 31859235493) (lf 34124360732) (lf 31859235493) (lf 31859235493)) (node (lf 15187877453) (lf 31197024304) (lf 15187877453) (lf 15187877453)) (node (lf 17075330607) (lf 34409052208) (lf 17075330607) (lf 17075330607))) (node (node (lf 87691) (lf 21215591452) (lf 87691) (lf 87691)) (node (lf 8201201173) (lf 17475986554910) (lf 8201201173) (lf 8201201173)) (node (lf 111303) (lf 15961199501320) (lf 111303) (lf 111303)) (node (lf 64349875) (lf 17620153180222) (lf 64349875) (lf 64349875))) (node (node (lf 27955371144) (lf 28505319488) (lf 27955371144) (lf 27955371144)) (node (lf 50159263) (lf 27405621300) (lf 50159263) (lf 50159263)) (node (lf 48671) (lf 7330601346556948) (lf 48671) (lf 48671)) (lf 34023004861)) (node (node (lf 84643) (lf 14587881629712) (lf 84643) (lf 84643)) (node (lf 28104297097) (lf 17345794850900) (lf 28104297097) (lf 28104297097)) (node (lf 12674635349150820) (lf 6626366559638566) (lf 12674635349150820) (lf 12674635349150820)) (lf 207141))) (node (node (node (lf 43324037) (lf 201065) (lf 43324037) (lf 43324037)) (node (lf 6319525391) (lf 17344184225820) (lf 6319525391) (lf 6319525391)) (node (lf 15187874321) (lf 16243057796668) (lf 15187874321) (lf 15187874321)) (node (lf 34288819887) (lf 16248963387440) (lf 34288819887) (lf 34288819887))) (node (node (lf 27425576068) (lf 27669317148) (lf 27425576068) (lf 27425576068)) (node (lf 50166443) (lf 14591636564012) (lf 50166443) (lf 50166443)) (node (lf 31765077) (lf 17617723096072) (lf 31765077) (lf 31765077)) (node (lf 34021435093) (lf 8601235755161704) (lf 34021435093) (lf 34021435093))) (node (node (lf 77459) (lf 27700019278) (lf 77459) (lf 77459)) (node (lf 11428729413) (lf 32241664054) (lf 11428729413) (lf 11428729413)) (node (lf 120551) (lf 17614509198372) (lf 120551) (lf 120551)) (lf 9024618093459644)) (node (node (lf 13838868007) (lf 21237873692) (lf 13838868007) (lf 13838868007)) (node (lf 61710027) (lf 14525081352212) (lf 61710027) (lf 61710027)) (node (lf 65919723) (lf 8601226896791590) (lf 65919723) (lf 65919723)) (lf 203057))) (node (node (node (lf 39657095) (lf 216433) (lf 39657095) (lf 39657095)) (node (lf 32128196239) (lf 16521157978140) (lf 32128196239) (lf 32128196239)) (node (lf 16520780026000) (lf 16799283079276) (lf 16520780026000) (lf 16520780026000)) (node (lf 15195757137) (lf 17617734106162) (lf 15195757137) (lf 15195757137))) (node (node (lf 27821153927) (lf 34142485532) (lf 27821153927) (lf 27821153927)) (node (lf 17205419926682) (lf 14591639726124) (lf 17205419926682) (lf 17205419926682)) (node (lf 114397) (lf 6626363338413070) (lf 114397) (lf 114397)) (lf 25854794590296)) (node (node (lf 41760403) (lf 14175560022032) (lf 41760403) (lf 41760403)) (node (lf 8036632797480068) (lf 27680349248) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28625445) (lf 14315683864612) (lf 28625445) (lf 28625445)) (lf 34560932593)) (node (node (lf 61164169) (lf 23367539740) (lf 61164169) (lf 61164169)) (node (lf 31864494789) (lf 16246159497252) (lf 31864494789) (lf 31864494789)) (node (lf 15195216429) (lf 17616121390122) (lf 15195216429) (lf 15195216429)) (lf 215361)))) (node (node (node (node (lf 9735) (lf 215375) (lf 9735) (lf 9735)) (node (lf 14641550885) (lf 31483932) (lf 14641550885) (lf 14641550885)) (node (lf 32132404935) (lf 16795916888106) (lf 32132404935) (lf 32132404935)) (node (lf 34019330765) (lf 14317562913840) (lf 34019330765) (lf 34019330765))) (node (node (lf 38081157) (lf 211867) (lf 38081157) (lf 38081157)) (node (lf 10703754299202576) (lf 21231593502) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 8600134121530564) (lf 6626087655197704) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32408720081) (lf 8317830725410876) (lf 32408720081) (lf 32408720081))) (node (node (lf 10876100105) (lf 42778676) (lf 10876100105) (lf 10876100105)) (node (lf 97855) (lf 16516057710638) (lf 97855) (lf 97855)) (node (lf 32815701) (lf 11702187873300) (lf 32815701) (lf 32815701)) (lf 16807942749)) (node (node (lf 25443869) (lf 14587878473744) (lf 25443869) (lf 25443869)) (node (lf 10890807817) (lf 26875052104) (lf 10890807817) (lf 10890807817)) (node (lf 27037223) (lf 8598065532402724) (lf 27037223) (lf 27037223)) (lf 199957))) (node (node (node (lf 99979) (lf 213345) (lf 99979) (lf 99979)) (node (lf 89647) (lf 28476211228) (lf 89647) (lf 89647)) (node (lf 10892382737) (lf 32807643184) (lf 10892382737) (lf 10892382737)) (node (lf 17074789935) (lf 16380765699120) (lf 17074789935) (lf 17074789935))) (node (node (lf 53302923) (lf 26217568284) (lf 53302923) (lf 53302923)) (node (lf 15717393941) (lf 14040004859934) (lf 15717393941) (lf 15717393941)) (node (lf 126675) (lf 7330599735944200) (lf 126675) (lf 126675)) (node (lf 8813030826419378) (lf 8601230923323460) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 47001235) (lf 51167296) (lf 47001235) (lf 47001235)) (node (lf 34141461662) (lf 31506484) (lf 34141461662) (lf 34141461662)) (node (lf 25473617) (lf 6697969839011860) (lf 25473617) (lf 25473617)) (lf 34560400093)) (node (node (lf 84517) (lf 17474107523088) (lf 84517) (lf 84517)) (node (lf 8177645701663940) (lf 33855434848) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198025) (lf 13491315433510) (lf 61198025) (lf 61198025)) (lf 202023))) (node (node (node (lf 100997) (lf 199021) (lf 100997) (lf 100997)) (node (lf 14910508559) (lf 27405621276) (lf 14910508559) (lf 14910508559)) (node (lf 32401366733) (lf 16383604743228) (lf 32401366733) (lf 32401366733)) (node (lf 34288291535) (lf 16799258171440) (lf 34288291535) (lf 34288291535))) (node (node (lf 10611335695) (lf 28496930844) (lf 10611335695) (lf 10611335695)) (node (lf 49637019) (lf 23102254124) (lf 49637019) (lf 49637019)) (node (lf 56994505) (lf 8317823746088968) (lf 56994505) (lf 56994505)) (node (lf 33887216852) (lf 17624191786092) (lf 33887216852) (lf 33887216852))) (node (node (lf 41758343) (lf 33865660512) (lf 41758343) (lf 41758343)) (node (lf 5840189336398889988) (lf 14595394670656) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 6696735035905060) (lf 124651) (lf 124651)) (lf 13449173914926142)) (node (node (lf 45960839) (lf 23099103260) (lf 45960839) (lf 45960839)) (node (lf 14651005509) (lf 34418272276) (lf 14651005509) (lf 14651005509)) (node (lf 62772939) (lf 12254897004586) (lf 62772939) (lf 62772939)) (lf 202035))) (node (node (node (lf 52252295) (lf 203659) (lf 52252295) (lf 52252295)) (node (lf 16380782793870) (lf 32241664028) (lf 16380782793870) (lf 16380782793870)) (node (lf 108227) (lf 34423809652) (lf 108227) (lf 108227)) (node (lf 15195742769) (lf 17620150034482) (lf 15195742769) (lf 15195742769))) (node (node (lf 23529856651) (lf 26213908510) (lf 23529856651) (lf 23529856651)) (node (lf 96829) (lf 23370688558) (lf 96829) (lf 96829)) (node (lf 113307) (lf 6909075267811342) (lf 113307) (lf 113307)) (lf 128635)) (node (node (lf 79499) (lf 19358824464) (lf 79499) (lf 79499)) (node (lf 19172871) (lf 16521157978176) (lf 19172871) (lf 19172871)) (node (lf 62247653) (lf 16789594464292) (lf 62247653) (lf 62247653)) (lf 34560669936)) (node (node (lf 10488109895271434) (lf 14042147085340) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 58038981) (lf 16797525927972) (lf 58038981) (lf 58038981)) (node (lf 6561611630829422636) (lf 8316453919946794) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 198981)))) (node (node (node (node (lf 4650039322884967428) (lf 212309) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14645748269) (lf 26862447644) (lf 14645748269) (lf 14645748269)) (node (lf 8389164252632262) (lf 29977240624) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8882986311862476) (lf 34406425648) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 52765321) (lf 219519) (lf 52765321) (lf 52765321)) (node (lf 15449483827) (lf 13765120655390) (lf 15449483827) (lf 15449483827)) (node (lf 45639) (lf 6907837511914504) (lf 45639) (lf 45639)) (node (lf 16593399697616) (lf 8389848737566780) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 21242377) (lf 26894700608) (lf 21242377) (lf 21242377)) (node (lf 8740691487) (lf 26862452788) (lf 8740691487) (lf 8740691487)) (node (lf 32815645) (lf 12939141603348) (lf 32815645) (lf 32815645)) (lf 13378667733366844)) (node (node (lf 17054225) (lf 17336668028944) (lf 17054225) (lf 17054225)) (node (lf 5912387943877872708) (lf 14596203128910) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 8599302482993188) (lf 61197991) (lf 61197991)) (lf 220445))) (node (node (node (lf 68101) (lf 220075) (lf 68101) (lf 68101)) (node (lf 14911036971) (lf 33855406108) (lf 14911036971) (lf 14911036971)) (node (lf 13040392777) (lf 15349722937394) (lf 13040392777) (lf 13040392777)) (node (lf 6597710796859939886) (lf 16244131530800) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 45425285) (lf 42757148) (lf 45425285) (lf 45425285)) (node (lf 15717386773) (lf 14177450105886) (lf 15717386773) (lf 15717386773)) (node (lf 114327) (lf 6909074462504968) (lf 114327) (lf 114327)) (node (lf 16807945781) (lf 8389851421921360) (lf 16807945781) (lf 16807945781))) (node (node (lf 11422415381) (lf 51179584) (lf 11422415381) (lf 11422415381)) (node (lf 17070641) (lf 27400372278) (lf 17070641) (lf 17070641)) (node (lf 54887) (lf 8598063384919060) (lf 54887) (lf 54887)) (lf 34021431997)) (node (node (lf 10280715586651140) (lf 21220572188) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8177645701663880) (lf 15352396292104) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 63296201) (lf 6697972254930982) (lf 63296201) (lf 63296201)) (lf 199979))) (node (node (node (lf 69127) (lf 209261) (lf 69127) (lf 69127)) (node (lf 23533014671) (lf 17482160576540) (lf 23533014671) (lf 23533014671)) (node (lf 32401366673) (lf 34415147068) (lf 32401366673) (lf 32401366673)) (node (lf 8953355324476622) (lf 34423760944) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 4866635141830415366) (lf 25200156) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 50161323) (lf 14591636570156) (lf 50161323) (lf 50161323)) (node (lf 47691) (lf 8319473013542920) (lf 47691) (lf 47691)) (lf 33354359)) (node (node (lf 111253) (lf 10877012555792) (lf 111253) (lf 111253)) (node (lf 30791799493) (lf 14183613110336) (lf 30791799493) (lf 30791799493)) (node (lf 124579) (lf 8315216164049956) (lf 124579) (lf 124579)) (lf 34560929471)) (node (node (lf 85669) (lf 14041878648860) (lf 85669) (lf 85669)) (node (lf 11688645605233732) (lf 29973569572) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 8812479994762410) (lf 14316489170986) (lf 8812479994762410) (lf 8812479994762410)) (lf 219447))) (node (node (node (lf 18144091704324) (lf 215971) (lf 18144091704324) (lf 18144091704324)) (node (lf 15179472429) (lf 32243769372) (lf 15179472429) (lf 15179472429)) (node (lf 15725791765) (lf 7328125834763272) (lf 15725791765) (lf 15725791765)) (node (lf 15194169905) (lf 17624981891122) (lf 15194169905) (lf 15194169905))) (node (node (lf 27824823943) (lf 26213924894) (lf 27824823943) (lf 27824823943)) (node (lf 8740166173) (lf 14042147094574) (lf 8740166173) (lf 8740166173)) (node (lf 108235) (lf 17617456232462) (lf 108235) (lf 108235)) (lf 33355379)) (node (node (lf 8138255) (lf 10877029858320) (lf 8138255) (lf 8138255)) (node (lf 54366919) (lf 32241664064) (lf 54366919) (lf 54366919)) (node (lf 64346853) (lf 7330603494040612) (lf 64346853) (lf 64346853)) (lf 201607)) (node (node (lf 23533541003) (lf 16516057685020) (lf 23533541003) (lf 23533541003)) (node (lf 106063) (lf 28364529706) (lf 106063) (lf 106063)) (node (lf 34020383467) (lf 17617732009002) (lf 34020383467) (lf 34020383467)) (lf 209221)))) (node (node (node (node (lf 83589) (lf 210263) (lf 83589) (lf 83589)) (node (lf 31855040165) (lf 25193500) (lf 31855040165) (lf 31855040165)) (node (lf 8389164117101710) (lf 28371355696) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8882779749193900) (lf 15968178829360) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 11279883) (lf 21915271184) (lf 11279883) (lf 11279883)) (node (lf 10774259140674578) (lf 21231599646) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 36375) (lf 12937530990600) (lf 36375) (lf 36375)) (node (lf 124531) (lf 8601229849581628) (lf 124531) (lf 124531))) (node (node (lf 38084233) (lf 27691621440) (lf 38084233) (lf 38084233)) (node (lf 17062194735) (lf 31490100) (lf 17062194735) (lf 17062194735)) (node (lf 33880910028) (lf 16787446980628) (lf 33880910028) (lf 33880910028)) (lf 34560407277)) (node (node (lf 18979) (lf 14038125811728) (lf 18979) (lf 18979)) (node (lf 31325523653) (lf 27680358478) (lf 31325523653) (lf 31325523653)) (node (lf 64868007) (lf 17623904475172) (lf 64868007) (lf 64868007)) (lf 198949))) (node (node (node (lf 18098693) (lf 202083) (lf 18098693) (lf 18098693)) (node (lf 8468585999) (lf 14595394670620) (lf 8468585999) (lf 8468585999)) (node (lf 13040392721) (lf 34418287666) (lf 13040392721) (lf 13040392721)) (node (lf 34288819943) (lf 16245742149680) (lf 34288819943) (lf 34288819943))) (node (node (lf 23123268740) (lf 51150876) (lf 23123268740) (lf 23123268740)) (node (lf 8470154775) (lf 17338547093534) (lf 8470154775) (lf 8470154775)) (node (lf 8670640303869078) (lf 8386818101245960) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16271067701) (lf 17623916009552) (lf 16271067701) (lf 16271067701))) (node (node (lf 55913093) (lf 34142485568) (lf 55913093) (lf 55913093)) (node (lf 101059) (lf 32241647670) (lf 101059) (lf 101059)) (node (lf 120549) (lf 8319474624155668) (lf 120549) (lf 120549)) (lf 9024618900871356)) (node (node (lf 60115589) (lf 14177439071260) (lf 60115589) (lf 60115589)) (node (lf 20223499) (lf 15346493835284) (lf 20223499) (lf 20223499)) (node (lf 28628523) (lf 8316453383075878) (lf 28628523) (lf 28628523)) (lf 210223))) (node (node (node (lf 18632199) (lf 209263) (lf 18632199) (lf 18632199)) (node (lf 32123999887) (lf 27680349212) (lf 32123999887) (lf 32123999887)) (node (lf 32401363601) (lf 16246167885892) (lf 32401363601) (lf 32401363601)) (node (lf 8953355323415726) (lf 8316454993688626) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 23526186635) (lf 51179548) (lf 23526186635) (lf 23526186635)) (node (lf 47011483) (lf 17340426125356) (lf 47011483) (lf 47011483)) (node (lf 42523) (lf 17624165571592) (lf 42523) (lf 42523)) (lf 66973415)) (node (node (lf 8141339) (lf 19341522960) (lf 8141339) (lf 8141339)) (node (lf 30789700229) (lf 27411912768) (lf 30789700229) (lf 30789700229)) (node (lf 30724709) (lf 12254091698212) (lf 30724709) (lf 30724709)) (lf 9024756340341950)) (node (node (lf 119463) (lf 16515789248540) (lf 119463) (lf 119463)) (node (lf 31863445189) (lf 15349719267364) (lf 31863445189) (lf 31863445189)) (node (lf 14657821229) (lf 16790399770666) (lf 14657821229) (lf 14657821229)) (lf 197951))) (node (node (node (lf 18151609733636) (lf 199555) (lf 18151609733636) (lf 18151609733636)) (node (lf 8737020433) (lf 34124394524) (lf 8737020433) (lf 8737020433)) (node (lf 6128982939130169364) (lf 8172963088050184) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 12955628752379952) (lf 17617736727612) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 7258857692533894) (lf 26217594924) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16793233965) (lf 16516057694254) (lf 16793233965) (lf 16793233965)) (node (lf 104091) (lf 11289871009812) (lf 104091) (lf 104091)) (lf 66451179)) (node (node (lf 25677344399) (lf 11976533105680) (lf 25677344399) (lf 25677344399)) (node (lf 54365831) (lf 32243769408) (lf 54365831) (lf 54365831)) (node (lf 64342693) (lf 6697971986495524) (lf 64342693) (lf 64342693)) (lf 198921)) (node (node (lf 45962891) (lf 14182428) (lf 45962891) (lf 45962891)) (node (lf 6020121941324106766) (lf 15349720840234) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34019333805) (lf 17620147937322) (lf 34019333805) (lf 34019333805)) (lf 216393))))) (node (node (node (node (node (lf 5637) (lf 221517) (lf 5637) (lf 5637)) (node (lf 8200149547) (lf 28476205084) (lf 8200149547) (lf 8200149547)) (node (lf 28105873039) (lf 16246161070122) (lf 28105873039) (lf 28105873039)) (node (lf 34020383437) (lf 17624174484522) (lf 34020383437) (lf 34020383437))) (node (node (lf 52761223) (lf 215421) (lf 52761223) (lf 52761223)) (node (lf 10703754299202604) (lf 11978412153886) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 29718055573) (lf 8314800089090056) (lf 29718055573) (lf 29718055573)) (node (lf 32409244369) (lf 8598481070491708) (lf 32409244369) (lf 32409244369))) (node (node (lf 74257) (lf 26218119214) (lf 74257) (lf 74257)) (node (lf 11126790996121628) (lf 14591908161582) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 32817757) (lf 8314801699702804) (lf 32817757) (lf 32817757)) (lf 128755)) (node (node (lf 7824008685366414) (lf 13763241607184) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 9816541705) (lf 17488603052096) (lf 9816541705) (lf 9816541705)) (node (lf 27577895) (lf 8597928093448228) (lf 27577895) (lf 27577895)) (lf 197903))) (node (node (node (lf 99975) (lf 210267) (lf 99975) (lf 99975)) (node (lf 62216869) (lf 26862452764) (lf 62216869) (lf 62216869)) (node (lf 10892384785) (lf 31730751536) (lf 10892384785) (lf 10892384785)) (node (lf 15195741743) (lf 13494536666160) (lf 15195741743) (lf 15195741743))) (node (node (lf 104075) (lf 21918923804) (lf 104075) (lf 104075)) (node (lf 15719492147) (lf 7261745772531742) (lf 15719492147) (lf 15719492147)) (node (lf 126681) (lf 16236078456840) (lf 126681) (lf 126681)) (node (lf 65924851) (lf 8319480261300286) (lf 65924851) (lf 65924851))) (node (node (lf 13380115) (lf 25198627) (lf 13380115) (lf 13380115)) (node (lf 66944687) (lf 27674057780) (lf 66944687) (lf 66944687)) (node (lf 114383) (lf 8315763772384276) (lf 114383) (lf 114383)) (lf 34560404205)) (node (node (lf 85667) (lf 16512031178768) (lf 85667) (lf 85667)) (node (lf 31329718981) (lf 17483234328660) (lf 31329718981) (lf 31329718981)) (node (lf 12674084653025352) (lf 8596691411293222) (lf 12674084653025352) (lf 12674084653025352)) (lf 208165))) (node (node (node (lf 51712645) (lf 202089) (lf 51712645) (lf 51712645)) (node (lf 14910510631) (lf 17481623703580) (lf 14910510631) (lf 14910510631)) (node (lf 15192072721) (lf 16246165788732) (lf 15192072721) (lf 15192072721)) (node (lf 32409231023) (lf 16386402865200) (lf 32409231023) (lf 32409231023))) (node (node (lf 27425579140) (lf 27691621404) (lf 27425579140) (lf 27425579140)) (node (lf 50166427) (lf 23110641708) (lf 50166427) (lf 50166427)) (node (lf 25473609) (lf 7331836686534664) (lf 25473609) (lf 25473609)) (node (lf 34021427925) (lf 17623922301032) (lf 34021427925) (lf 34021427925))) (node (node (lf 81559) (lf 28505325652) (lf 81559) (lf 81559)) (node (lf 13576213061) (lf 31506486) (lf 13576213061) (lf 13576213061)) (node (lf 124647) (lf 11704335356964) (lf 124647) (lf 124647)) (lf 130687)) (node (node (lf 10347922430116870) (lf 17338547059740) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 54367883) (lf 15971277393940) (lf 54367883) (lf 54367883)) (node (lf 62248651) (lf 8601364335746086) (lf 62248651) (lf 62248651)) (lf 207153))) (node (node (node (lf 43851399) (lf 218023) (lf 43851399) (lf 43851399)) (node (lf 13080233331854) (lf 28485658652) (lf 13080233331854) (lf 13080233331854)) (node (lf 16520779501712) (lf 16799286225004) (lf 16520779501712) (lf 16520779501712)) (node (lf 15195757105) (lf 8317004749506610) (lf 15195757105) (lf 15195757105))) (node (node (lf 23529857679) (lf 21223196190) (lf 23529857679) (lf 23529857679)) (node (lf 17205419922586) (lf 14591646017580) (lf 17205419922586) (lf 17205419922586)) (node (lf 113363) (lf 12938336296974) (lf 113363) (lf 113363)) (lf 13237654830239832)) (node (node (lf 41760395) (lf 14587878455312) (lf 41760395) (lf 41760395)) (node (lf 101959) (lf 17344989535296) (lf 101959) (lf 101959)) (node (lf 30722629) (lf 15964957597732) (lf 30722629) (lf 30722629)) (lf 34560669936)) (node (node (lf 119433) (lf 23368064028) (lf 119433) (lf 119433)) (node (lf 54893253) (lf 16247770109988) (lf 54893253) (lf 54893253)) (node (lf 16805841485) (lf 6909079025907754) (lf 16805841485) (lf 16805841485)) (lf 219457)))) (node (node (node (node (lf 34311) (lf 216399) (lf 34311) (lf 34311)) (node (lf 14645746219) (lf 33855399964) (lf 14645746219) (lf 14645746219)) (node (lf 27836386959) (lf 34415137834) (lf 27836386959) (lf 27836386959)) (node (lf 34019330733) (lf 15966836646960) (lf 34019330733) (lf 34019330733))) (node (node (lf 70277) (lf 213375) (lf 70277) (lf 70277)) (node (lf 10703754299201552) (lf 16513910204446) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 7755433910044820) (lf 7329775102217224) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557254353) (lf 8388199470112828) (lf 34557254353) (lf 34557254353))) (node (node (lf 12853775) (lf 51167284) (lf 12853775) (lf 12853775)) (node (lf 8740695599) (lf 23385391150) (lf 8740695599) (lf 8740695599)) (node (lf 24422941) (lf 8315214016566292) (lf 24422941) (lf 24422941)) (lf 16807942717)) (node (node (lf 17055249) (lf 19352551440) (lf 17055249) (lf 17055249)) (node (lf 11964549641) (lf 14595934693452) (lf 11964549641) (lf 11964549641)) (node (lf 62771943) (lf 17617730436132) (lf 62771943) (lf 62771943)) (lf 205077))) (node (node (node (lf 83603) (lf 215393) (lf 83603) (lf 83603)) (node (lf 6589011495) (lf 25198620) (lf 6589011495) (lf 6589011495)) (node (lf 15192072783) (lf 67216944) (lf 15192072783) (lf 15192072783)) (node (lf 6597710796861000750) (lf 34409577520) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 45425291) (lf 23396637724) (lf 45425291) (lf 45425291)) (node (lf 8201194005) (lf 8950870523287582) (lf 8201194005) (lf 8201194005)) (node (lf 108183) (lf 8175024672367624) (lf 108183) (lf 108183)) (node (lf 125557) (lf 17623912863812) (lf 125557) (lf 125557))) (node (node (lf 47003283) (lf 32255041600) (lf 47003283) (lf 47003283)) (node (lf 8740698673) (lf 33855422516) (lf 8740698673) (lf 8740698673)) (node (lf 12391577405141072) (lf 7331288541329428) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560400061)) (node (node (lf 10277415978025988) (lf 11840967949340) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 7614145052117128) (lf 34124394592) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32407669449) (lf 15965226033190) (lf 32407669449) (lf 32407669449)) (lf 207143))) (node (node (node (lf 43330181) (lf 200045) (lf 43330181) (lf 43330181)) (node (lf 5444222897855681550) (lf 16520084232220) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 28105874065) (lf 16385215355964) (lf 28105874065) (lf 28105874065)) (node (lf 34288291503) (lf 34421659696) (lf 34288291503) (lf 34288291503))) (node (node (lf 10615529999) (lf 28505319452) (lf 10615529999) (lf 10615529999)) (node (lf 65895091) (lf 13766999703596) (lf 65895091) (lf 65895091)) (node (lf 111317) (lf 8388192490790920) (lf 111317) (lf 111317)) (node (lf 32946899156) (lf 17624997095532) (lf 32946899156) (lf 32946899156))) (node (node (lf 77461) (lf 33874049120) (lf 77461) (lf 77461)) (node (lf 5840189336935760900) (lf 26868748352) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 6907841270010916) (lf 120515) (lf 120515)) (lf 13449173378055230)) (node (node (lf 60645031) (lf 23099627548) (lf 60645031) (lf 60645031)) (node (lf 5984586550283113540) (lf 14522669618212) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 12942094393386) (lf 62772907) (lf 62772907)) (lf 212277))) (node (node (node (lf 6977933276680327) (lf 211321) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16380782791822) (lf 31506460) (lf 16380782791822) (lf 16380782791822)) (node (lf 124627) (lf 34423815796) (lf 124627) (lf 124627)) (node (lf 15195230801) (lf 8319478650687538) (lf 15195230801) (lf 15195230801))) (node (node (lf 27824823947) (lf 21231584798) (lf 27824823947) (lf 27824823947)) (node (lf 8740170285) (lf 23379077166) (lf 8740170285) (lf 8740170285)) (node (lf 114379) (lf 7331287736023054) (lf 114379) (lf 114379)) (lf 33356411)) (node (node (lf 16005653) (lf 17336668010512) (lf 16005653) (lf 16005653)) (node (lf 27041351) (lf 28485658688) (lf 27041351) (lf 27041351)) (node (lf 64344805) (lf 34402754596) (lf 64344805) (lf 64344805)) (lf 67501296)) (node (node (lf 10492233332577826) (lf 14179586563100) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 62233285) (lf 34415134756) (lf 62233285) (lf 62233285)) (node (lf 6561189211801688108) (lf 8386822664648746) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 200005)))) (node (node (node (node (lf 69253) (lf 214357) (lf 69253) (lf 69253)) (node (lf 14645746213) (lf 27400367132) (lf 14645746213) (lf 14645746213)) (node (lf 7825252091006094) (lf 28369254448) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8882986311862444) (lf 13081949796400) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 52765321) (lf 221567) (lf 52765321) (lf 52765321)) (node (lf 10770135703634962) (lf 14039999610910) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 61017) (lf 7330049980126216) (lf 61017) (lf 61017)) (node (lf 17624595028176) (lf 8600954971672636) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 10884489737) (lf 27423184960) (lf 10884489737) (lf 10884489737)) (node (lf 17062723119) (lf 27669332020) (lf 17062723119) (lf 17062723119)) (node (lf 58043085) (lf 14313536380948) (lf 58043085) (lf 58043085)) (lf 13378667731269692)) (node (node (lf 25442833) (lf 17474107506704) (lf 25442833) (lf 25442833)) (node (lf 5911824443228325896) (lf 8458845508642894) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64872167) (lf 17620146364452) (lf 64872167) (lf 64872167)) (lf 210207))) (node (node (node (lf 9703941) (lf 221537) (lf 9703941) (lf 9703941)) (node (lf 8468586023) (lf 34124365852) (lf 8468586023) (lf 8468586023)) (node (lf 15187876425) (lf 16247773780018) (lf 15187876425) (lf 15187876425)) (node (lf 34288819947) (lf 16381571008560) (lf 34288819947) (lf 34288819947))) (node (node (lf 53813893) (lf 16795164) (lf 53813893) (lf 53813893)) (node (lf 10844766129637396) (lf 14589760677918) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 126663) (lf 7331286930716680) (lf 126663) (lf 126663)) (node (lf 16808995413) (lf 17623379136592) (lf 16808995413) (lf 16808995413))) (node (node (lf 11422411269) (lf 33865660480) (lf 11422411269) (lf 11422411269)) (node (lf 21998972991536) (lf 27669332022) (lf 21998972991536) (lf 21998972991536)) (node (lf 58987) (lf 17617726241812) (lf 58987) (lf 58987)) (lf 34021423805)) (node (node (lf 5263726381305709572) (lf 21223193628) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8177645701662856) (lf 14522663851022) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524007557320) (lf 6909078489036838) (lf 16524007557320) (lf 16524007557320)) (lf 203051))) (node (node (node (lf 3936775) (lf 197999) (lf 3936775) (lf 3936775)) (node (lf 32123999911) (lf 14596199980060) (lf 32123999911) (lf 32123999911)) (node (lf 32401365705) (lf 34409070140) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476590) (lf 6697973865543730) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 4866635143709728266) (lf 51167260) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 50161307) (lf 23110647852) (lf 50161307) (lf 50161307)) (node (lf 63069) (lf 8389841758244872) (lf 63069) (lf 63069)) (lf 31780407)) (node (node (lf 111241) (lf 11839088900112) (lf 111241) (lf 111241)) (node (lf 28641168005) (lf 14595931543616) (lf 28641168005) (lf 28641168005)) (node (lf 8530729332999330) (lf 8385584908751908) (lf 8530729332999330) (lf 8530729332999330)) (lf 34560925375)) (node (node (lf 43862665) (lf 14179318126620) (lf 43862665) (lf 43862665)) (node (lf 11688645606021700) (lf 14523743364132) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 121453) (lf 15965762904106) (lf 121453) (lf 121453)) (lf 198973))) (node (node (node (lf 9293624183622660) (lf 217465) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8737021457) (lf 17349552955420) (lf 8737021457) (lf 8737021457)) (node (lf 6128983214411523140) (lf 8594763239398408) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 12955629021876304) (lf 6909218880781372) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 27829018247) (lf 23128211500) (lf 27829018247) (lf 27829018247)) (node (lf 16794286637) (lf 14179586572334) (lf 16794286637) (lf 16794286637)) (node (lf 128723) (lf 7331425174977550) (lf 128723) (lf 128723)) (lf 33355371)) (node (node (lf 16530959) (lf 11839094151184) (lf 16530959) (lf 16530959)) (node (lf 60658375) (lf 31506496) (lf 60658375) (lf 60658375)) (node (lf 62245573) (lf 8315765919867940) (lf 62245573) (lf 62245573)) (lf 203659)) (node (node (lf 31587130027) (lf 23385365532) (lf 31587130027) (lf 31587130027)) (node (lf 14919441935) (lf 29975142442) (lf 14919441935) (lf 14919441935)) (node (lf 32408721101) (lf 8317003675764778) (lf 32408721101) (lf 32408721101)) (lf 209223)))) (node (node (node (node (lf 99973) (lf 213335) (lf 99973) (lf 99973)) (node (lf 49633963) (lf 32241642524) (lf 49633963) (lf 49633963)) (node (lf 107089) (lf 28374507568) (lf 107089) (lf 107089)) (node (lf 8882986310277292) (lf 16243057784880) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 19668491) (lf 26210238480) (lf 19668491) (lf 19668491)) (node (lf 63792787) (lf 16513910210590) (lf 63792787) (lf 63792787)) (node (lf 6165082517612825622) (lf 13074970468360) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 30729779) (lf 17623910766652) (lf 30729779) (lf 30729779))) (node (node (lf 54862479) (lf 27669333568) (lf 54862479) (lf 54862479)) (node (lf 17062194719) (lf 33855406132) (lf 17062194719) (lf 17062194719)) (node (lf 49759) (lf 34398560276) (lf 49759) (lf 49759)) (lf 34560407229)) (node (node (lf 20003) (lf 8458287431325712) (lf 20003) (lf 20003)) (node (lf 31325523593) (lf 17344989544526) (lf 31325523593) (lf 31325523593)) (node (lf 60657319) (lf 17624172911652) (lf 60657319) (lf 60657319)) (lf 199973))) (node (node (node (lf 18106885) (lf 207203) (lf 18106885) (lf 18106885)) (node (lf 14914708015) (lf 26868748316) (lf 14914708015) (lf 14914708015)) (node (lf 15187876369) (lf 14527776202812) (lf 15187876369) (lf 15187876369)) (node (lf 32409243343) (lf 16383181627440) (lf 32409243343) (lf 32409243343))) (node (node (lf 27418236036) (lf 26886311964) (lf 27418236036) (lf 27418236036)) (node (lf 10915272581735446) (lf 17475986571294) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 111193) (lf 17617454659592) (lf 111193) (lf 111193)) (node (lf 16271059509) (lf 17624184446032) (lf 16271059509) (lf 16271059509))) (node (node (lf 28493292676) (lf 26894712904) (lf 28493292676) (lf 28493292676)) (node (lf 102083) (lf 31490102) (lf 102083) (lf 102083)) (node (lf 124645) (lf 8601224480872468) (lf 124645) (lf 124645)) (lf 9024618900863164)) (node (node (lf 15691169481860) (lf 14589757504540) (lf 15691169481860) (lf 15691169481860)) (node (lf 54368971) (lf 14522665423892) (lf 54368971) (lf 54368971)) (node (lf 29152811) (lf 17617462523942) (lf 29152811) (lf 29152811)) (lf 216367))) (node (node (node (lf 37556871) (lf 211313) (lf 37556871) (lf 37556871)) (node (lf 25681546895) (lf 17344989535260) (lf 25681546895) (lf 25681546895)) (node (lf 16520780028104) (lf 34418296900) (lf 16520780028104) (lf 16520780028104)) (node (lf 8953285932850350) (lf 8597929972496434) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 27821153931) (lf 33865660444) (lf 27821153931) (lf 27821153931)) (node (lf 65889963) (lf 17477865603116) (lf 65889963) (lf 65889963)) (node (lf 63051) (lf 17624970881032) (lf 63051) (lf 63051)) (lf 34156176614)) (node (node (lf 7616019) (lf 19344144400) (lf 7616019) (lf 7616019)) (node (lf 7473132551373956) (lf 14596199980096) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576901) (lf 12941289087012) (lf 27576901) (lf 27576901)) (lf 9024756338244798)) (node (node (lf 61165193) (lf 23116929052) (lf 61165193) (lf 61165193)) (node (lf 53843653) (lf 15352403632164) (lf 53843653) (lf 53843653)) (node (lf 15195228749) (lf 34404327466) (lf 15195228749) (lf 15195228749)) (lf 209815))) (node (node (node (lf 38081159) (lf 201607) (lf 38081159) (lf 38081159)) (node (lf 15183667757) (lf 17488603052060) (lf 15183667757) (lf 15183667757)) (node (lf 6128983214008076308) (lf 5992631513925640) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 32409246441) (lf 7331843665856572) (lf 32409246441) (lf 32409246441))) (node (node (lf 7259957204161670) (lf 26218096686) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16793233949) (lf 23385374766) (lf 16793233949) (lf 16793233949)) (node (lf 128667) (lf 6274108103346196) (lf 128667) (lf 128667)) (lf 129787)) (node (node (lf 15277104901262) (lf 11976541494288) (lf 15277104901262) (lf 15277104901262)) (node (lf 60657287) (lf 17349552955456) (lf 60657287) (lf 60657287)) (node (lf 60132005) (lf 6909078220601380) (lf 60132005) (lf 60132005)) (lf 200969)) (node (node (lf 61693611) (lf 16803868) (lf 61693611) (lf 61693611)) (node (lf 6020685853485732878) (lf 14525355555882) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31871310509) (lf 8319477576945706) (lf 31871310509) (lf 31871310509)) (lf 211277))))) (node (node (node (node (node (lf 9733) (lf 210255) (lf 9733) (lf 9733)) (node (lf 14642600491) (lf 25192476) (lf 14642600491) (lf 14642600491)) (node (lf 28105870991) (lf 16247771682858) (lf 28105870991) (lf 28105870991)) (node (lf 34020383405) (lf 17624979793962) (lf 34020383405) (lf 34020383405))) (node (node (lf 52761223) (lf 219517) (lf 52761223) (lf 52761223)) (node (lf 10703752285149200) (lf 11978420542494) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 32941386389) (lf 17614233421832) (lf 32941386389) (lf 32941386389)) (node (lf 34557255377) (lf 17618542037052) (lf 34557255377) (lf 34557255377))) (node (node (lf 4464137) (lf 42762292) (lf 4464137) (lf 4464137)) (node (lf 66419373) (lf 8458841213675566) (lf 66419373) (lf 66419373)) (node (lf 25475613) (lf 8596276678510612) (lf 25475613) (lf 25475613)) (lf 128747)) (node (node (lf 8141329) (lf 14038120562704) (lf 8141329) (lf 8141329)) (node (lf 14114132551) (lf 8458294947518536) (lf 14114132551) (lf 14114132551)) (node (lf 29150759) (lf 17617461999652) (lf 29150759) (lf 29150759)) (lf 206095))) (node (node (node (lf 75403) (lf 207763) (lf 75403) (lf 75403)) (node (lf 62225069) (lf 27400372252) (lf 62225069) (lf 62225069)) (node (lf 13040393801) (lf 31733897264) (lf 13040393801) (lf 13040393801)) (node (lf 17074802255) (lf 14319173532720) (lf 17074802255) (lf 17074802255))) (node (node (lf 44899979) (lf 26213891100) (lf 44899979) (lf 44899979)) (node (lf 7126927893) (lf 13765126950942) (lf 7126927893) (lf 7126927893)) (node (lf 111255) (lf 16785836367880) (lf 111255) (lf 111255)) (node (lf 64874163) (lf 17624985036862) (lf 64874163) (lf 64874163))) (node (node (lf 40708755) (lf 42778688) (lf 40708755) (lf 40708755)) (node (lf 66944671) (lf 28479367220) (lf 66944671) (lf 66944671)) (node (lf 130783) (lf 8597238751192084) (lf 130783) (lf 130783)) (lf 34560404189)) (node (node (lf 87715) (lf 19358859280) (lf 87715) (lf 87715)) (node (lf 31325522569) (lf 8953351672225876) (lf 31325522569) (lf 31325522569)) (node (lf 32407670473) (lf 17615046595622) (lf 32407670473) (lf 32407670473)) (lf 197927))) (node (node (node (lf 76421) (lf 207209) (lf 76421) (lf 76421)) (node (lf 14914706987) (lf 14183613110300) (lf 14914706987) (lf 14914706987)) (node (lf 6056784125626454032) (lf 16243057802812) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34288293583) (lf 34420609072) (lf 34288293583) (lf 34288293583))) (node (node (lf 73231) (lf 27669333532) (lf 73231) (lf 73231)) (node (lf 65896125) (lf 16515789252652) (lf 65896125) (lf 65896125)) (node (lf 31769177) (lf 8316999112361992) (lf 31769177) (lf 31769177)) (node (lf 17350255036628) (lf 17624190737512) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 77447) (lf 42791008) (lf 77447) (lf 77447)) (node (lf 10353936901) (lf 34124382262) (lf 10353936901) (lf 10353936901)) (node (lf 118467) (lf 6274522567693348) (lf 118467) (lf 118467)) (lf 13449173917031518)) (node (node (lf 10351222040579618) (lf 17475986537500) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8247326714725514) (lf 16246155302932) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62248619) (lf 17624173435942) (lf 62248619) (lf 62248619)) (lf 197939))) (node (node (node (lf 52240007) (lf 219505) (lf 52240007) (lf 52240007)) (node (lf 16380782793894) (lf 17345794844700) (lf 16380782793894) (lf 16380782793894)) (node (lf 43603) (lf 34421718636) (lf 43603) (lf 43603)) (node (lf 15195755089) (lf 8317829383233586) (lf 15195755089) (lf 15195755089))) (node (node (lf 27824824975) (lf 21918941214) (lf 27824824975) (lf 27824824975)) (node (lf 17205148865690) (lf 23116955692) (lf 17205148865690) (lf 17205148865690)) (node (lf 113355) (lf 16786641674254) (lf 113355) (lf 113355)) (lf 25854794584152)) (node (node (lf 81563) (lf 19352533008) (lf 81563) (lf 81563)) (node (lf 20746823) (lf 17482429013056) (lf 20746823) (lf 20746823)) (node (lf 30722597) (lf 16239836553252) (lf 30722597) (lf 30722597)) (lf 34560669936)) (node (node (lf 31182112904) (lf 23370685468) (lf 31182112904) (lf 31182112904)) (node (lf 58041037) (lf 16385209064484) (lf 58041037) (lf 58041037)) (node (lf 16805829165) (lf 7331291494119466) (lf 16805829165) (lf 16805829165)) (lf 220481)))) (node (node (node (node (lf 9739) (lf 201041) (lf 9739) (lf 9739)) (node (lf 8200149541) (lf 34124359708) (lf 8200149541) (lf 8200149541)) (node (lf 32132404879) (lf 34418283562) (lf 32132404879) (lf 32132404879)) (node (lf 31869737645) (lf 16241715602480) (lf 31869737645) (lf 31869737645))) (node (node (lf 52761221) (lf 215423) (lf 52761221) (lf 52761221)) (node (lf 91699) (lf 21223205918) (lf 91699) (lf 91699)) (node (lf 8600134121530516) (lf 11700577260552) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557252305) (lf 17620152655932) (lf 34557252305) (lf 34557252305))) (node (node (lf 10884489743) (lf 42762294) (lf 10884489743) (lf 10884489743)) (node (lf 8740695583) (lf 17340694577198) (lf 8740695583) (lf 8740695583)) (node (lf 32815693) (lf 17615041877012) (lf 32815693) (lf 32815693)) (lf 13378667733375068)) (node (node (lf 25443857) (lf 16512031162384) (lf 25443857) (lf 25443857)) (node (lf 14112033289) (lf 27411923020) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 8317002870458404) (lf 64869095) (lf 64869095)) (lf 211229))) (node (node (node (lf 99987) (lf 217441) (lf 99987) (lf 99987)) (node (lf 8468586027) (lf 32241647644) (lf 8468586027) (lf 8468586027)) (node (lf 13040393745) (lf 67223088) (lf 13040393745) (lf 13040393745)) (node (lf 6597218146260130862) (lf 14319978842160) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 53813899) (lf 26218093596) (lf 53813899) (lf 53813899)) (node (lf 15719492133) (lf 14177443814430) (lf 15719492133) (lf 15719492133)) (node (lf 114375) (lf 8315762161771528) (lf 114375) (lf 114375)) (node (lf 16808995443) (lf 17624986609732) (lf 16808995443) (lf 16808995443))) (node (node (lf 7400970914441363) (lf 32241649216) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17071677) (lf 34124382260) (lf 17071677) (lf 17071677)) (node (lf 52837) (lf 8597925945964564) (lf 52837) (lf 52837)) (lf 34560391869)) (node (node (lf 10280715588487714) (lf 11978407427100) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 8177095005538440) (lf 14522662278152) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 63296229) (lf 16789862899750) (lf 63296229) (lf 63296229)) (lf 208167))) (node (node (node (lf 51718789) (lf 203117) (lf 51718789) (lf 51718789)) (node (lf 5444222897855679502) (lf 27411912732) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32401366729) (lf 16797532219452) (lf 32401366729) (lf 32401366729)) (node (lf 32138698415) (lf 16799526607920) (lf 32138698415) (lf 32138698415))) (node (node (lf 10615537167) (lf 25183772) (lf 10615537167) (lf 10615537167)) (node (lf 49632923) (lf 14041878659116) (lf 49632923) (lf 49632923)) (node (lf 111305) (lf 8599298724896776) (lf 111305) (lf 111305)) (node (lf 33887209684) (lf 17624997619822) (lf 33887209684) (lf 33887209684))) (node (node (lf 77449) (lf 34134096992) (lf 77449) (lf 77449)) (node (lf 28642218693) (lf 16519547359296) (lf 28642218693) (lf 28642218693)) (node (lf 120483) (lf 7330053738222628) (lf 120483) (lf 120483)) (lf 34560931567)) (node (node (lf 60640903) (lf 23102248988) (lf 60640903) (lf 60640903)) (node (lf 11687544482993220) (lf 15347303339044) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65918635) (lf 13079533871146) (lf 65918635) (lf 65918635)) (lf 210231))) (node (node (node (lf 70153) (lf 213369) (lf 70153) (lf 70153)) (node (lf 8737021485) (lf 33855422492) (lf 8737021485) (lf 8737021485)) (node (lf 108179) (lf 5780013451320328) (lf 108179) (lf 108179)) (node (lf 15195230769) (lf 8601228507404338) (lf 15195230769) (lf 15195230769))) (node (node (lf 27829018251) (lf 21918957598) (lf 27829018251) (lf 27829018251)) (node (lf 8740170269) (lf 16516057688110) (lf 8740170269) (lf 8740170269)) (node (lf 128735) (lf 8175712672446478) (lf 128735) (lf 128735)) (lf 32831091)) (node (node (lf 9998691925767188) (lf 17474107488272) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 20745735) (lf 17345794844736) (lf 20745735) (lf 20745735)) (node (lf 61196997) (lf 6626916047021092) (lf 61196997) (lf 61196997)) (lf 67500272)) (node (node (lf 5372023466279846922) (lf 14591904996380) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 62241485) (lf 34418280484) (lf 62241485) (lf 62241485)) (node (lf 6561611424266754092) (lf 17617463572522) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 202053)))) (node (node (node (node (lf 71301) (lf 217429) (lf 71301) (lf 71301)) (node (lf 25412589221) (lf 27669326876) (lf 25412589221) (lf 25412589221)) (node (lf 8389164252632206) (lf 29979867184) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8460567284127916) (lf 13494268229680) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 103049) (lf 21915252752) (lf 103049) (lf 103049)) (node (lf 10774259140945442) (lf 14177439088670) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 45591) (lf 8315212405953544) (lf 45591) (lf 45591)) (node (lf 17624595026128) (lf 17623373893692) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 21258769) (lf 27431573568) (lf 21258769) (lf 21258769)) (node (lf 17062723103) (lf 28476211252) (lf 17062723103) (lf 17062723103)) (node (lf 66435797) (lf 15962810114068) (lf 66435797) (lf 66435797)) (lf 13378666925963324)) (node (node (lf 25461277) (lf 7191375148781584) (lf 25461277) (lf 25461277)) (node (lf 5912387943877872648) (lf 8951426721556558) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770887) (lf 8319476771639332) (lf 62770887) (lf 62770887)) (lf 215327))) (node (node (node (lf 18092549) (lf 197987) (lf 18092549) (lf 18092549)) (node (lf 6589009423) (lf 14045636759580) (lf 6589009423) (lf 6589009423)) (node (lf 10891858449) (lf 16797529598002) (lf 10891858449) (lf 10891858449)) (node (lf 32409245391) (lf 34411153456) (lf 32409245391) (lf 32409245391))) (node (node (lf 53828241) (lf 42762268) (lf 53828241) (lf 53828241)) (node (lf 8470160935) (lf 16513910226974) (lf 8470160935) (lf 8470160935)) (node (lf 102039) (lf 8175711867140104) (lf 102039) (lf 102039)) (node (lf 16808995381) (lf 8390126299830352) (lf 16808995381) (lf 16808995381))) (node (node (lf 9716666119236100) (lf 33874049088) (lf 9716666119236100) (lf 9716666119236100)) (node (lf 35395) (lf 28476211254) (lf 35395) (lf 35395)) (node (lf 6381115388755739682) (lf 8599300335509524) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34019326653)) (node (node (lf 45435525) (lf 13765120637980) (lf 45435525) (lf 45435525)) (node (lf 104011) (lf 15352397864974) (lf 104011) (lf 104011)) (node (lf 120427) (lf 7331290957248550) (lf 120427) (lf 120427)) (lf 207147))) (node (node (node (lf 10228231) (lf 201071) (lf 10228231) (lf 10228231)) (node (lf 25681548943) (lf 27674057756) (lf 25681548943) (lf 25681548943)) (node (lf 28105347729) (lf 34418292796) (lf 28105347729) (lf 28105347729)) (node (lf 8460704723606702) (lf 7331292567861298) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 4866635143709728262) (lf 32255041564) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 50157211) (lf 16515789258796) (lf 50157211) (lf 50157211)) (node (lf 42571) (lf 8601222870259720) (lf 42571) (lf 42571)) (lf 33353271)) (node (node (lf 29030426760) (lf 11976528377872) (lf 29030426760) (lf 29030426760)) (node (lf 30791801541) (lf 27405621312) (lf 30791801541) (lf 30791801541)) (node (lf 117349) (lf 8596691142857764) (lf 117349) (lf 117349)) (lf 34290392767)) (node (node (lf 61165221) (lf 14591636559900) (lf 61165221) (lf 61165221)) (node (lf 31864494795) (lf 15348377084964) (lf 31864494795) (lf 31864494795)) (node (lf 16806894187) (lf 16240641859626) (lf 16806894187) (lf 16806894187)) (lf 203069))) (node (node (node (lf 18151607897092) (lf 219513) (lf 18151607897092) (lf 18151607897092)) (node (lf 15183667759) (lf 17486992433180) (lf 15183667759) (lf 15183667759)) (node (lf 6128138514200037396) (lf 17611280620552) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 12955629021863984) (lf 8175856285416508) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 27829026447) (lf 26217578540) (lf 27829026447) (lf 27829026447)) (node (lf 16794286621) (lf 14591905005614) (lf 16794286621) (lf 16794286621)) (node (lf 108187) (lf 17620140597262) (lf 108187) (lf 108187)) (lf 66976507)) (node (node (lf 5155429569463331854) (lf 11839102539792) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 52792967) (lf 33855422528) (lf 52792967) (lf 52792967)) (node (lf 62245541) (lf 8597240898675748) (lf 62245541) (lf 62245541)) (lf 206083)) (node (node (lf 45438603) (lf 17340694551580) (lf 45438603) (lf 45438603)) (node (lf 14918913551) (lf 14523744937002) (lf 14918913551) (lf 14918913551)) (node (lf 32408721069) (lf 17618537318442) (lf 32408721069) (lf 32408721069)) (lf 213321)))) (node (node (node (node (lf 71303) (lf 214359) (lf 71303) (lf 71303)) (node (lf 62216875) (lf 31484956) (lf 62216875) (lf 62216875)) (node (lf 10892384841) (lf 29985120304) (lf 10892384841) (lf 10892384841)) (node (lf 122479) (lf 16380497262640) (lf 122479) (lf 122479))) (node (node (lf 73355) (lf 21915287568) (lf 73355) (lf 73355)) (node (lf 32527697042) (lf 21237891102) (lf 32527697042) (lf 32527697042)) (node (lf 111315) (lf 13487288901640) (lf 111315) (lf 111315)) (node (lf 64875251) (lf 17624179203132) (lf 64875251) (lf 64875251))) (node (node (lf 28089589385) (lf 27700010048) (lf 28089589385) (lf 28089589385)) (node (lf 17062190623) (lf 34124365876) (lf 17062190623) (lf 17062190623)) (node (lf 48719) (lf 6626913899537428) (lf 48719) (lf 48719)) (lf 34023009005)) (node (node (lf 22051) (lf 14175564766224) (lf 22051) (lf 22051)) (node (lf 29180138181) (lf 16521157984340) (lf 29180138181) (lf 29180138181)) (node (lf 119401) (lf 17624978221092) (lf 119401) (lf 119401)) (lf 202021))) (node (node (node (lf 70277) (lf 209251) (lf 70277) (lf 70277)) (node (lf 14911036943) (lf 16519547359260) (lf 14911036943) (lf 14911036943)) (node (lf 15192072777) (lf 15352409923644) (lf 15192072777) (lf 15192072777)) (node (lf 32409243311) (lf 16795500060720) (lf 32409243311) (lf 32409243311))) (node (node (lf 14041896522884) (lf 27423184924) (lf 14041896522884) (lf 14041896522884)) (node (lf 10915272581729302) (lf 11980288056364) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473621) (lf 7331424369671176) (lf 25473621) (lf 25473621)) (node (lf 16807930421) (lf 17624989755472) (lf 16807930421) (lf 16807930421))) (node (node (lf 77335) (lf 27431583820) (lf 77335) (lf 77335)) (node (lf 104131) (lf 33855406134) (lf 104131) (lf 104131)) (node (lf 117443) (lf 17623900280852) (lf 117443) (lf 117443)) (lf 9024618898766012)) (node (node (lf 85543) (lf 21231582236) (lf 85543) (lf 85543)) (node (lf 61709003) (lf 28358762516) (lf 61709003) (lf 61709003)) (node (lf 28087851) (lf 17617730960422) (lf 28087851) (lf 28087851)) (lf 198961))) (node (node (node (lf 43848327) (lf 213361) (lf 43848327) (lf 43848327)) (node (lf 32128196263) (lf 17482429013020) (lf 32128196263) (lf 32128196263)) (node (lf 14390073069712) (lf 16248990390376) (lf 14390073069712) (lf 14390073069712)) (node (lf 123505) (lf 17617465669682) (lf 123505) (lf 123505))) (node (node (lf 21378702983) (lf 33874049052) (lf 21378702983) (lf 21378702983)) (node (lf 13081980261530) (lf 8458291189422124) (lf 13081980261530) (lf 13081980261530)) (node (lf 63003) (lf 11289065703438) (lf 63003) (lf 63003)) (lf 13237654830239832)) (node (node (lf 7616011) (lf 13763241588752) (lf 7616011) (lf 7616011)) (node (lf 8036082504795268) (lf 27674057792) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27576869) (lf 13078728564772) (lf 27576869) (lf 27576869)) (lf 9024755801373886)) (node (node (lf 84617) (lf 17340426115100) (lf 84617) (lf 84617)) (node (lf 62233291) (lf 15971281588260) (lf 62233291) (lf 62233291)) (node (lf 16806894157) (lf 7330604299346986) (lf 16806894157) (lf 16806894157)) (lf 211265))) (node (node (node (lf 38081159) (lf 211325) (lf 38081159) (lf 38081159)) (node (lf 15179471377) (lf 11840973199390) (lf 15179471377) (lf 15179471377)) (node (lf 29181184661) (lf 11288260397064) (lf 29181184661) (lf 29181184661)) (node (lf 34557255405) (lf 8176268602279996) (lf 34557255405) (lf 34557255405))) (node (node (lf 7259959083474570) (lf 23396646958) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16793229853) (lf 17478134038574) (lf 16793229853) (lf 16793229853)) (node (lf 8811378329097370) (lf 6625951826855956) (lf 8811378329097370) (lf 8811378329097370)) (lf 66975475)) (node (node (lf 15281266963606) (lf 19344156688) (lf 15281266963606) (lf 15281266963606)) (node (lf 8106588688450694) (lf 17486992433216) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8601235784829092) (lf 7331290688813092) (lf 8601235784829092) (lf 8601235784829092)) (lf 201993)) (node (node (lf 8245123388097674) (lf 26862446620) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 6020685853485730830) (lf 14526160865322) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383461) (lf 8601227433662506) (lf 34020383461) (lf 34020383461)) (lf 212301))))) (node (node (node (node (node (lf 5639) (lf 213327) (lf 5639) (lf 5639)) (node (lf 8199099941) (lf 32241641500) (lf 8199099941) (lf 8199099941)) (node (lf 32132931215) (lf 16383600024618) (lf 32132931215) (lf 32132931215)) (node (lf 32408705709) (lf 12943168136240) (lf 32408705709) (lf 32408705709))) (node (node (lf 38081157) (lf 210303) (lf 38081157) (lf 38081157)) (node (lf 5480322201191733264) (lf 21223204894) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 32939281045) (lf 11425699351560) (lf 32939281045) (lf 32939281045)) (node (lf 34557254377) (lf 8177093236006972) (lf 34557254377) (lf 34557254377))) (node (node (lf 6581132809) (lf 51150900) (lf 6581132809) (lf 6581132809)) (node (lf 66157228) (lf 8951422426589230) (lf 66157228) (lf 66157228)) (node (lf 24422989) (lf 17614236567572) (lf 24422989) (lf 24422989)) (lf 129661)) (node (node (lf 17055261) (lf 14175560040464) (lf 17055261) (lf 17055261)) (node (lf 14114132549) (lf 14595397822536) (lf 14114132549) (lf 14114132549)) (node (lf 31247911) (lf 8316590553594916) (lf 31247911) (lf 31247911)) (lf 216337))) (node (node (node (lf 83595) (lf 211297) (lf 83595) (lf 83595)) (node (lf 16243074880676) (lf 27669331996) (lf 16243074880676) (lf 16243074880676)) (node (lf 15187877449) (lf 32804497456) (lf 15187877449) (lf 15187877449)) (node (lf 17074802223) (lf 16243326221360) (lf 17074802223) (lf 17074802223))) (node (node (lf 53288587) (lf 23128201244) (lf 53288587) (lf 53288587)) (node (lf 15717393957) (lf 8458014432464926) (lf 15717393957) (lf 15717393957)) (node (lf 108231) (lf 34395414536) (lf 108231) (lf 108231)) (node (lf 65922739) (lf 8319481066606660) (lf 65922739) (lf 65922739))) (node (node (lf 47000211) (lf 25200192) (lf 47000211) (lf 47000211)) (node (lf 34275679903) (lf 32241664052) (lf 34275679903) (lf 34275679903)) (node (lf 114335) (lf 17616115622932) (lf 114335) (lf 114335)) (lf 34560404157)) (node (node (lf 91811) (lf 17336668045328) (lf 91811) (lf 91811)) (node (lf 31327621769) (lf 32243769440) (lf 31327621769) (lf 31327621769)) (node (lf 63296231) (lf 12941557522470) (lf 63296231) (lf 63296231)) (lf 200999))) (node (node (node (lf 84613) (lf 209257) (lf 84613) (lf 84613)) (node (lf 14910510607) (lf 14595931543580) (lf 14910510607) (lf 14910510607)) (node (lf 28105874121) (lf 16247776401468) (lf 28105874121) (lf 28105874121)) (node (lf 34288293551) (lf 16386939738160) (lf 34288293551) (lf 34288293551))) (node (node (lf 6316368399) (lf 27700010012) (lf 6316368399) (lf 6316368399)) (node (lf 49637035) (lf 23116933164) (lf 49637035) (lf 49637035)) (node (lf 31765065) (lf 8177086256685064) (lf 31765065) (lf 31765065)) (node (lf 33887216868) (lf 17624996046952) (lf 33887216868) (lf 33887216868))) (node (node (lf 41758355) (lf 51179616) (lf 41758355) (lf 41758355)) (node (lf 5840188786643076100) (lf 14183076237376) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118435) (lf 6626366291203108) (lf 118435) (lf 118435)) (lf 13449173917023294)) (node (node (lf 10351220965000198) (lf 11980286482460) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 105037) (lf 34415126548) (lf 105037) (lf 105037)) (node (lf 65920747) (lf 17624978745382) (lf 65920747) (lf 65920747)) (lf 199987))) (node (node (node (lf 43855495) (lf 205173) (lf 43855495) (lf 43855495)) (node (lf 16378768215182) (lf 17483234322460) (lf 16378768215182) (lf 16378768215182)) (node (lf 109267) (lf 34422236782) (lf 109267) (lf 109267)) (node (lf 15195755057) (lf 8599304362041394) (lf 15195755057) (lf 15195755057))) (node (node (lf 27829019279) (lf 21223997470) (lf 27829019279) (lf 27829019279)) (node (lf 17205417301146) (lf 17340426141740) (lf 17205417301146) (lf 17205417301146)) (node (lf 128733) (lf 34396987406) (lf 128733) (lf 128733)) (lf 25854794059864)) (node (node (lf 79507) (lf 16512031143952) (lf 79507) (lf 79507)) (node (lf 27038279) (lf 28479367232) (lf 27038279) (lf 27038279)) (node (lf 26511909) (lf 16377276031012) (lf 26511909) (lf 26511909)) (lf 67501308)) (node (node (lf 87595) (lf 13767268129820) (lf 87595) (lf 87595)) (node (lf 62235341) (lf 16795915315236) (lf 62235341) (lf 62235341)) (node (lf 6561611630829422668) (lf 8175716430542890) (lf 6561611630829422668) (lf 6561611630829422668)) (lf 222127)))) (node (node (node (node (lf 34315) (lf 211285) (lf 34315) (lf 34315)) (node (lf 14642600485) (lf 16804892) (lf 14642600485) (lf 14642600485)) (node (lf 32132402831) (lf 28366627888) (lf 32132402831) (lf 32132402831)) (node (lf 34019318445) (lf 16791473513520) (lf 34019318445) (lf 34019318445))) (node (node (lf 74377) (lf 217471) (lf 74377) (lf 74377)) (node (lf 7395894803) (lf 21231594526) (lf 7395894803) (lf 7395894803)) (node (lf 8600133718083732) (lf 6626362533106696) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17624595028200) (lf 8319479992864828) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 12853769) (lf 26886312000) (lf 12853769) (lf 12853769)) (node (lf 17062723127) (lf 16804916) (lf 17062723127) (lf 17062723127)) (node (lf 24418845) (lf 12251944214548) (lf 24418845) (lf 24418845)) (lf 13378667733375036)) (node (node (lf 25461279) (lf 19358842896) (lf 25461279) (lf 25461279)) (node (lf 14114132489) (lf 17482160586828) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 8317827504185380) (lf 61198023) (lf 61198023)) (lf 212253))) (node (node (node (lf 6836920372497540) (lf 218465) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6589011471) (lf 31490076) (lf 6589011471) (lf 6589011471)) (node (lf 15187877393) (lf 14525089216562) (lf 15187877393) (lf 15187877393)) (node (lf 6597710796860988462) (lf 15969252575280) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 53828235) (lf 42756124) (lf 53828235) (lf 53828235)) (node (lf 15719492117) (lf 8458426749328414) (lf 15719492117) (lf 15719492117)) (node (lf 126687) (lf 6697968228399112) (lf 126687) (lf 126687)) (node (lf 16271074869) (lf 8319482677219408) (lf 16271074869) (lf 16271074869))) (node (node (lf 76309) (lf 42790976) (lf 76309) (lf 76309)) (node (lf 17071665) (lf 26862452790) (lf 17071665) (lf 17071665)) (node (lf 54885) (lf 17617457805332) (lf 54885) (lf 54885)) (lf 34021432029)) (node (node (lf 10280714512909316) (lf 21220047900) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8177644761352328) (lf 14527762571272) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61197001) (lf 17616120341542) (lf 61197001) (lf 61197001)) (lf 197931))) (node (node (node (lf 51726981) (lf 207213) (lf 51726981) (lf 51726981)) (node (lf 25681548967) (lf 17344721098780) (lf 25681548967) (lf 25681548967)) (node (lf 28105872017) (lf 34409063996) (lf 28105872017) (lf 28105872017)) (node (lf 34288279215) (lf 34422185008) (lf 34288279215) (lf 34288279215))) (node (node (lf 4865508142411944966) (lf 42778652) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 65895083) (lf 14179318136876) (lf 65895083) (lf 65895083)) (node (lf 47699) (lf 17620139024392) (lf 47699) (lf 47699)) (lf 126583)) (node (node (lf 76425) (lf 34142485600) (lf 76425) (lf 76425)) (node (lf 30789702341) (lf 26875039808) (lf 30789702341) (lf 30789702341)) (node (lf 124611) (lf 8174478674646052) (lf 124611) (lf 124611)) (lf 34560929519)) (node (node (lf 15828877395078) (lf 13766999693340) (lf 15828877395078) (lf 15828877395078)) (node (lf 11688645606021706) (lf 28362956836) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 61707947) (lf 13491852304426) (lf 61707947) (lf 61707947)) (lf 214327))) (node (node (node (lf 9802355205) (lf 214393) (lf 9802355205) (lf 9802355205)) (node (lf 6589012497) (lf 34124382236) (lf 6589012497) (lf 6589012497)) (node (lf 109141) (lf 6624438387743752) (lf 109141) (lf 109141)) (node (lf 15195218481) (lf 17623908145202) (lf 15195218481) (lf 15195218481))) (node (node (lf 23529856647) (lf 21231601182) (lf 23529856647) (lf 23529856647)) (node (lf 16794286645) (lf 23379078190) (lf 16794286645) (lf 16794286645)) (node (lf 114331) (lf 8316450161850382) (lf 114331) (lf 114331)) (lf 32831083)) (node (node (lf 81439) (lf 10877021469712) (lf 81439) (lf 81439)) (node (lf 5876288089845695494) (lf 17483234322496) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61196965) (lf 6697284791723044) (lf 61196965) (lf 61196965)) (lf 199555)) (node (node (lf 45963947) (lf 23379074076) (lf 45963947) (lf 45963947)) (node (lf 8318658068976836) (lf 14522670142502) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6561611630827837484) (lf 8316591358901290) (lf 6561611630827837484) (lf 6561611630827837484)) (lf 206149)))) (node (node (node (node (lf 75397) (lf 218453) (lf 75397) (lf 75397)) (node (lf 45438629) (lf 28476206108) (lf 45438629) (lf 45438629)) (node (lf 8389164252630158) (lf 29980392496) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882986311850156) (lf 14318905096240) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 71179) (lf 26210220048) (lf 71179) (lf 71179)) (node (lf 10774258872239122) (lf 14589757521950) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 60999) (lf 17615038731272) (lf 60999) (lf 60999)) (node (lf 17624594501840) (lf 8390123615475772) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 9575653213215752) (lf 27669332003) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8470158879) (lf 25198644) (lf 8470158879) (lf 8470158879)) (node (lf 66435789) (lf 16237689069588) (lf 66435789) (lf 66435789)) (lf 34560407285)) (node (node (lf 25461265) (lf 8458012553416720) (lf 25461265) (lf 25461265)) (node (lf 28104298181) (lf 16520352677966) (lf 28104298181) (lf 28104298181)) (node (lf 62770855) (lf 8601226628356132) (lf 62770855) (lf 62770855)) (lf 217375))) (node (node (node (lf 9710085) (lf 200035) (lf 9710085) (lf 9710085)) (node (lf 14911036967) (lf 14183076237340) (lf 14911036967) (lf 14911036967)) (node (lf 15192072781) (lf 34415141938) (lf 15192072781) (lf 15192072781)) (node (lf 32409245359) (lf 15970863194160) (lf 32409245359) (lf 32409245359))) (node (node (lf 53828229) (lf 17596444) (lf 53828229) (lf 53828229)) (node (lf 7395364375) (lf 21237907486) (lf 7395364375) (lf 7395364375)) (node (lf 126615) (lf 8316449356544008) (lf 126615) (lf 126615)) (node (lf 16271067733) (lf 8601232533936208) (lf 16271067733) (lf 16271067733))) (node (node (lf 55913107) (lf 34134096960) (lf 55913107) (lf 55913107)) (node (lf 36419) (lf 25198646) (lf 36419) (lf 36419)) (node (lf 118501) (lf 17620142170132) (lf 118501) (lf 118501)) (lf 9024618900871388)) (node (node (lf 60119717) (lf 14039999593500) (lf 60119717) (lf 60119717)) (node (lf 20748875) (lf 14521860114452) (lf 20748875) (lf 20748875)) (node (lf 29153899) (lf 8175715893671974) (lf 29153899) (lf 29153899)) (lf 208171))) (node (node (node (lf 10231303) (lf 205711) (lf 10231303) (lf 10231303)) (node (lf 32128196267) (lf 16520352668700) (lf 32128196267) (lf 32128196267)) (node (lf 32401365649) (lf 15350799829054) (lf 32401365649) (lf 32401365649)) (node (lf 8953355324464302) (lf 8175717504284722) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 21378702987) (lf 42790940) (lf 21378702987) (lf 21378702987)) (node (lf 65896107) (lf 23116939308) (lf 65896107) (lf 65896107)) (node (lf 63059) (lf 17623897135112) (lf 63059) (lf 63059)) (lf 66973427)) (node (node (lf 79387) (lf 19340998672) (lf 79387) (lf 79387)) (node (lf 28642216581) (lf 16520084232256) (lf 28642216581) (lf 28642216581)) (node (lf 28627557) (lf 17615046071332) (lf 28627557) (lf 28627557)) (lf 9024756340350174)) (node (node (lf 85641) (lf 23110637596) (lf 85641) (lf 85641)) (node (lf 54893259) (lf 14525085546532) (lf 54893259) (lf 54893259)) (node (lf 16805844557) (lf 16378081337386) (lf 16805844557) (lf 16805844557)) (lf 208189))) (node (node (node (lf 18151609733638) (lf 221561) (lf 18151609733638) (lf 18151609733638)) (node (lf 15179472401) (lf 33855434780) (lf 15179472401) (lf 15179472401)) (node (lf 6128983214411523092) (lf 7328538151626760) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 12955629020815408) (lf 8316593774820412) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 6132957785691270) (lf 23128227884) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8201198109) (lf 23379083310) (lf 8201198109) (lf 8201198109)) (node (lf 128715) (lf 5992633124538388) (lf 128715) (lf 128715)) (lf 66451187)) (node (node (lf 25677346447) (lf 11976530484240) (lf 25677346447) (lf 25677346447)) (node (lf 60661447) (lf 34124382272) (lf 60661447) (lf 60661447)) (node (lf 64342725) (lf 17616119817252) (lf 64342725) (lf 64342725)) (lf 209815)) (node (node (lf 61692587) (lf 17478134029340) (lf 61692587) (lf 61692587)) (node (lf 6020685853485732934) (lf 14525087119402) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019333837) (lf 8317828309491754) (lf 34019333837) (lf 34019333837)) (lf 214345)))) (node (node (node (node (lf 75399) (lf 217431) (lf 75399) (lf 75399)) (node (lf 49633957) (lf 33855400988) (lf 49633957) (lf 49633957)) (node (lf 13040393805) (lf 31193878576) (lf 13040393805) (lf 13040393805)) (node (lf 17075330639) (lf 16792815695920) (lf 17075330639) (lf 17075330639))) (node (node (lf 79499) (lf 26210254864) (lf 79499) (lf 79499)) (node (lf 8201201189) (lf 17338547077150) (lf 8201201189) (lf 8201201189)) (node (lf 114393) (lf 14311925768200) (lf 114393) (lf 114393)) (node (lf 65923827) (lf 17624984512572) (lf 65923827) (lf 65923827))) (node (node (lf 54862473) (lf 28496930880) (lf 54862473) (lf 54862473)) (node (lf 11197297584790558) (lf 26868748340) (lf 11197297584790558) (lf 11197297584790558)) (node (lf 65119) (lf 6697282644239380) (lf 65119) (lf 65119)) (lf 34023008957)) (node (node (lf 26147) (lf 8458424870280208) (lf 26147) (lf 26147)) (node (lf 31327621829) (lf 28485664852) (lf 31327621829) (lf 31327621829)) (node (lf 16270021193) (lf 11704603792422) (lf 16270021193) (lf 16270021193)) (lf 204069))) (node (node (node (lf 39129733) (lf 199017) (lf 39129733) (lf 39129733)) (node (lf 8468059687) (lf 26875039772) (lf 8468059687) (lf 8468059687)) (node (lf 13040390673) (lf 15971287879740) (lf 13040390673) (lf 13040390673)) (node (lf 34288819919) (lf 34414305328) (lf 34288819919) (lf 34288819919))) (node (node (lf 27425579146) (lf 27431573532) (lf 27425579146) (lf 27425579146)) (node (lf 50166451) (lf 23102253100) (lf 50166451) (lf 50166451)) (node (lf 23374409) (lf 8598061774306312) (lf 23374409) (lf 23374409)) (node (lf 6705727163172169780) (lf 8390129521055848) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 14433815) (lf 27691630670) (lf 14433815) (lf 14433815)) (node (lf 100933) (lf 34124365878) (lf 100933) (lf 100933)) (node (lf 117411) (lf 17624974026772) (lf 117411) (lf 117411)) (lf 8918858818762940)) (node (node (lf 7394315783) (lf 16513910193180) (lf 7394315783) (lf 7394315783)) (node (lf 53843595) (lf 14523739169812) (lf 53843595) (lf 53843595)) (node (lf 62773995) (lf 8319477040074790) (lf 62773995) (lf 62773995)) (lf 201009))) (node (node (node (lf 52236935) (lf 215409) (lf 52236935) (lf 52236935)) (node (lf 32123997839) (lf 28479367196) (lf 32123997839) (lf 32123997839)) (node (lf 16520780028048) (lf 16248993536104) (lf 16520780028048) (lf 16520780028048)) (node (lf 15195757161) (lf 8598067411450930) (lf 15195757161) (lf 15195757161))) (node (node (lf 23526186631) (lf 34134096924) (lf 23526186631) (lf 23526186631)) (node (lf 17205419926698) (lf 8458428628376620) (lf 17205419926698) (lf 17205419926698)) (node (lf 6237280849675981850) (lf 6626088460504078) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 25854794590312)) (node (node (lf 8140299) (lf 14038120544272) (lf 8140299) (lf 8140299)) (node (lf 8036632260609156) (lf 16520352668736) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625477) (lf 13491046998052) (lf 28625477) (lf 28625477)) (lf 8989227831901374)) (node (node (lf 119461) (lf 17477865592860) (lf 119461) (lf 119461)) (node (lf 29717011141) (lf 15972892200996) (lf 29717011141) (lf 29717011141)) (node (lf 16806894125) (lf 8315766725174314) (lf 16806894125) (lf 16806894125)) (lf 213313))) (node (node (node (lf 27015844487) (lf 212349) (lf 27015844487) (lf 27015844487)) (node (lf 15183667729) (lf 11840981587998) (lf 15183667729) (lf 15183667729)) (node (lf 32940337813) (lf 6625950216243208) (lf 32940337813) (lf 32940337813)) (node (lf 32409246417) (lf 8317006091683900) (lf 32409246417) (lf 32409246417))) (node (node (lf 7259959083474566) (lf 26218102830) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 11122667827517468) (lf 7473266470984750) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 25475669) (lf 6696320571557908) (lf 25475669) (lf 25475669)) (lf 66975467)) (node (node (lf 15281266963598) (lf 19352545296) (lf 15281266963598) (lf 15281266963598)) (node (lf 102985) (lf 33855434816) (lf 102985) (lf 102985)) (node (lf 118375) (lf 8175715625236516) (lf 118375) (lf 118375)) (lf 206089)) (node (node (lf 88621) (lf 27400366108) (lf 88621) (lf 88621)) (node (lf 6020685853350202382) (lf 14527771484202) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32408718029) (lf 17623906048042) (lf 32408718029) (lf 32408718029)) (lf 215373))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d290f23de8501005c3a2645801630d852610c852930dc3de0ef998e64f80166658cce773800a0d0958a30d8d21005c01665483be66383a26458b060cd9dce002993e2e58e0663880ae11a838e3d28ede3de8fa63e284ae65e83de163996619585061808cba3368e0e6648aea3094e072e5834205284b23814f8b10b852514ad93e0ef998e6648cda0e899160029996348846e5764527773800a64f83427959579005c3a2645801615a997a0ef998e773800a64f834210b808e050837629c8aea0fe999212b8cda3489589005c0160e899160cd800a0d0852a1498d3663b999a0258af210b8375005c3be66383a26458b060cd993e3e38ee23d3801665e846615a8389005c3a264583be6638b063e38ee23d39e7a64f834279783a264583be6638b063e38ee23d39e7a3e28ede773800a64f957a16084326599992336801579ec336114838a0e3856a02b997a12a98e1773c00a64f83420ff9eca29c8ade2ba8af26639992666840a108992665981420fe84527738582654997a0cf8d360e899162c1856a79e5ecb0ff9ea5426d0d24264e4339a8e4276a5ec77ac85117b0c6721b0c7d61b05ebf0d080960dd509343c8f893a0cb6e2c08bd229a909243c906939cce722738e817abc0ca25c5e9f19c86c17a6c0d225c50cf3a98ca5428d0ae433507b425837343d8f7d002c3720024fd329a8f4e43d906d3bbceee4284bb343c8f490dcc3360e89915002cfd210b8009005cf7a7af400b3f4800a0ef998e0e899162c19ec20dc99526499e9e7a685223d88ee23d3838e005907a6648aae2ec507b1118fd3023800a0ef998e0e899162c19ec20dc995264f83420dd8aaa2ba8af62bc9992661999a336866a34d85466598bb2649814205c8582081997a142856a3e0838a3d4cee63d44bb341c8b723db853329a8eee41e400b64f83420ff800a7ab9925002c3fe0ef998e0e899162c19ec20dc995264f8342002999602383762aa8aea2bd8af2664998666684222db866a34d996629a858241b997a3b8856a3d38389002c1420ff83a26459ec20dc99520d08b960fe84b212b98e265e80ae15a83863d28f4e3b78ee23f4907e3e3906e7a883be66383a26458b060dc995264f8aaa2ba8af62bc9992661999a336866a34d8b4229a853235d8bb200286957b0dec20e89e257b0c45264f83420e89916797c46e11a99966388b960528e0710b83f90dcc3420dc98ee0258e060dd8a767695dcf1028422667de5e64950732dc83d5381c37263b824e025993e0d083fe77399260e883be6459e266639e9a2c19da63d78f623d98a862a48a9e34c8d423818ede3b88ee66668f7a3d390722ac838e793801602898e229a805e2dd8b720b49996664844265985c6130999e7afc662141599f32e8ca63a9999d7aecb822e189f97a6c3fe7a65e9f7a79925773c37263b8432664842a65983fe093809664f834216883ea65e86567738a9e01780a20e883be645998e1198b06336838e7adc5067accf4a43c8f79773c34276943730dc992610b9ea62bc999a1579e5d0dcd93e0d09dce0dc9eaf102999230dc08e2ba83750dcddce0ef998e0f383a2789993e0d09ea629d8aea0dc8c3614e99921e3804a2dc8cda0f58f5e05e8ede0819eab3de85097a9c3427a8c08e0dd5dcf0f3993e0ff836e0e883be6459e266638b067a899922dc8aae33683d63d78ede41f90922d09dce3838d6a6668d423635ea31109966157999a3508d8e391999d7a7c3fe0e883be6459e266638b060e28f4e3b88f627a6c3d67a5cb7211199917a4ce4e3635e8f43d8f61149c2461495e8b19c809e2bd86b97a1cea63b55e8319c809e2bd86bd79fd0f23d75e7b0e2852a79dcf4e43d8f8d79cc6ea79bc99a1d85e6b0238171799d09a798d0d23ce5e5f1639965796cede3d783d1795c46a11b98e2665814a794cb960fe4c372aa8aea6648b7233683d62f58f5e43c909130bcc2e29c8c35793c33a02b84820e34f274448f25792cb1676f5e472b68b6507fcae639b41fb07e803a07f5e433508d9578fd902659855663b5e3b2198b3e7575e3702a8b060e35e3305489f978bd0de4388fc178ad0e63fcd0c63fc5e27645993e1159925788ca467765e1f1299e191ccc7461cc8971786cb9632a5e173aa8cad2e6cb9a0fe4d4725c89fa3518aa637f8db5784c5ca783ce0a3818aa5782ddc60c19e070b1805d1d9c6e61ba839d1d6c7662508759780c6722438aee1b05dff3a88ed577ecb922e389f977dd05277cd1024085def440905177ac76e1e65de71f19a25778c78620c488f29186e21dd888e2095ddf37d83de18285c5776c6e220b5dd73808eb5774cdf639f4cb31dd87dd32bccb22a08cad406cb9e27e45bf3f590f640645bb16f89f616e5dcf2dc8bd1772cb022dd8c59771c28e0b08305770c4be0e75dbf2b58b6576ecbee3048aa52fccbf23058aa576dc2ca0be5db319a887a21b868d76bc11e0aa5dab04f814627e448b0ce848a0f55da70938539768c3320d75d9f0228175) (ReplayFast.packedGroup 6 0x6bb4f9f4388f9d540d5024435e7b37f8dfa2a95e772358dfa3545e5f2928e021928ebd796c1ca2095e572338a262465e53233891978fc69a2445e272b48c25780c8ce244505f418905d390cb7e33d8e4177bc6ea25c5dcf3238c962a95da73198c722a955db0b181ae0bd50235769021667cb8a0fe59974139993444910d663cdf6661ca2e3018e7965ec5ea47d592728f8daa1878e8d645ca3e36a86363a358ef36a861e5d758e31b887615d8d10243f5027441902623b4feb40891023fa502743890255d7ca3e37591f63a390fe576d102445558b77b90fd3c7d1023c7557b417906243a55034448fb947dcdd638850cf0a19db50d7c0760d75087289869a245507305084a67944f4b0398b373d290f23bc4b332cd8b3225c506b2e58ca53f7c08a0604fab05081713e4c08a76a81713e2c3de1834f5f2bb890e3664e432b48c292c8c44a39043730dc8f35061cb223d7417f05f802a0614f5f031839d3cecb7612381320f64ee703089713b8c13212083d9390c08a0608e421834e8327e9daa1ed81812f6c34e35085392ead04a3f746c32ec8f3117fc182122c7ba1f689f911dcb722f643d732f8e810f4c6ea017436f19a88e21a4401f64f834e00299020cc85fe0db845211d992610083d21b0848a65983b23b9859666383d62a78d3214d8d426668baa3cc90f23d7906a3b8801e04c999612f98e12eac00a64083325d797620d6835e158806201d98ee017998676a890609d43d7002990210084520d3833276983d663b999601b84be0d798e23cc813279646c300299022a18b2e2c899966638aba0f543d35d7976203480ce03186c26388d4a35089720f4999911dd93e17f836e114800a64084a6127858e665997a659841a3e28cce0ec998d0dbc34e00299020db86c20e783b22cb998e6658aba33383d6649858e168996665e841a11d8f890f5c34e00299020cc84021188b760f58f664348f3a0d7806e76998ed1b0c34e00f85390dbc34e5d797622a18d4a350839e66680d203380c625c98e20f4992616385a216c836e65e830611c82e654043d300299022b28332117840204c83d23d990d23ce835a15882a263b401f2dd8b02007448b0029902100834e1b08f3243c8f5e2ea81326389dc212d999665e8b761224f8b1b086563cd83721414bab0028ee264045ff64f991617f9e2611985a265e45ff64f834e00299020cc975e5d885fe43c8f321b099662ea8ee60d7806201d806e66198ee19c824e09d82a20a589063d88a763538d4a76a897201786ea1ae87b616489f93d8c34e7694ee700299022b2999a3508ee52eac00a64084022ea4ee700299022aa8ac26648e6236346c300299020cc85d21068ee66668d421b099922b0835a0d79e3e01d99862bb890e36546c30d38d4200299020cc86c20d59da678f46c32b8800a640806201d806e66198ee19c890e1b04ee70cc8aca15683592eac58e64945ff645993e0d3800a64085fe14e8a762a48d426668ee600299022b28f5e0cc8f8a64985a2163997a6598656156835a3cd8f3a43d90d23df8faa1418baa1808cba3d899913e2cf5e3d283d60f48a62003838d3d8ce0e10e8c252eac00a640833241c9926168858e65e99661958e1618045ff3d7993e0938baa002990217f8ee7106840266745ff002990263b806e0cc83d664985a2163997a6599e3e19583563ce90d23ea82d617f4bab002990209398ee01b802e0128f5e3d2991664f83322978a620e3800e3b89926168858e65e996678f841a19583623cd8f3a43d90d23df8faa141850218082062ea817210e99913b8c33210083d13b7ccba308456b26489710e2c09a780436f0d1800a640996678f853e15699526668d42769400b0e88009007c3da0078a69006d0d242140172df8c25004c2d20b3805d002d93e00499661989dce00599266459e260ef998e2c1801a4338ede3de993e1418cda6648446773800a55f4013773800a10f957e004857e64f865e65e401b00599260d08b726648aea7a880167a59925004d9160ef998e2c1801678999260ce800a654801a3d88f663b88ee63d38f920e380120db8a6614b436f645995200599260ce9e260ef998e2c1801a3d88ee23d3838a15a997a79398e23d78ede3de9dce64f957a0db84c26658cce1418662562436f0da836e0059e26649833a64583be6638b06654801a3d88ee23d3838e02880123d98ee63e48f8a002834210f91f6017852e34c8d360b3999a1728df6363557b0059e26773800a55e991600599260ce9e260ef998e2c1801a3d88ee23d3838a15a997a79398e20e380a242a8f5e3b78f7a3e29dce64f84c26658cce1428c5a08187e219081f1006d9160ef998e2c180167899926773800a0ce83d60f48a66003801a0e39e7614b558b10f9965433c33a3d28f5e0e3800e0f64fa728b8e753e3cf663d49e4d3e2d9163e28b060ef998d3e2c12e00599260ce9dce78983d23d88ee23d39916793813a6384c3712880c60fe8a820e7452b2c58d024334527)) (q (ReplayFast.packedGroup 6 0x1b8882581ac6ca1fc606740f9081818c0861ad605f1de89f9816c1262d882421d68092815c13a060605377d88e57f8c9fe35d9fe1813c7fa7bc8e91812c8ea77ca0474148a353faca0e1a08fea23a60430a3805d80fcda280ecdd63a360370b282f580ccbba33a602f2bb86b980adf1a23960271dd8821808c6ca1fe4d9b31187f9364cd9a29d8d910dcdda20dc8515807c6ca806c76e1fc60172ae9da17f8ca3677d88ed7a8c28e0965e0b77e8ca9770c18a1fc4a6b37a8eb5008c02229a597b2b686b9440c14206050f74408db943ccffa43c90f619f8d5624751130278af60dd510324b872143dcb3e37350f33fb8ffa2cf872224b8dc9438dfee3ab50df1db87ed434de02431c09a1ae50b31dd882542bcc4218c8e9501fc07e0218915429c0be25c50971e587ee4028ff5423ca4e78250772669fe1418ca467a8435f2b3835d3b8ca2265e4c370d28c35295c3363b843870cd838514bc346770433f0cf852d0e3c3360e343db0ce83d91a3c66a1a3469319a86911a5c66a1a548f323288f10d6c3320d643670cc83651fcca3a1fc48ef23288ed239c8ca23948f723288f528dca362954e8f28f8e8d0baca420ba4e9328f8e913a2ca3e3a247ff28e87fd1feca3a1fe47ef28e87ed1fdca3a1fd43630cc83610d5c3320d5503741890353bed0d23be503f43d903d3f5d0f63f54f1343d8f113cdd0f63cd506f43d9095400d0c64004f0f4318f0d40ed0e240e4ffb43890dd3edd1023fe4f974408f9526fd11226f4f734448f711b7cfb61b7504b3ed90b1411cfb64234fe33ed8fe13c2d04a3c24eff4128efd3c5d0ae3c5504343c90a53ecd0f23ec4f0743c8f0529ad07629a503f41b8a6926fd04626f493740f893540ed03a24d503741089353f9d03624d46df3f986dd7b6ca367b65e932b59e91094cd42094853978fc9922899e3d804c2860be4e9728f8e951a8ca2a1a85fb72669fb5776c89a7765f5b37a9f59061c3460614f3b0ce8f3941cc34a41c600f2bc9e411d9c3461d95e1f2cb9e1d2e6c34a2e65dd72929dd5778ca4677843770d083751afc6721af4d532358d51096c8da096439f0d1839d247c8ce247491723389151e2c67a1e246b719c86b5654c13e76746bb19c86b9209ca4620946fb19d86f90fec34a0fe482b2918829208ca46208482f291882d20cca4620c4ebf2928ebd3abca4a3ab4eb72928eb5640c00a640401f007995114ec34e14e430329383010bdca4e0bd42fb29382f93acca4a3ac4ebb2928eb979dcdae79d5dc72939dc5802c2820aa43072938305801c6e22278761800c76e1e55fff576805d7fec1c67fdc2ca19082ff29382fd7fcdefe3705fd32818dd63689fd11a8c8ce36186a17fbcd863609da57facbe27bd55db29395d9442c67e1d5509b238984d409cd7a4094fdb4268fd9409c8ca28885f6409502f40b9109409ce2209890253facfea1c84dc77c68dc57f9c1ae06e805d7e7dee67e94eeb28d8a560c983123ba88564b99f9e53e5fe322c81220aa896a1d85fd32629fd17f7cda63705fdb0c490ce53e5fd73688dd628885f635a9fd37ca8e2178bde2e1995fcf21e8ced7f2c25e7945fc754086657f0cdf237b8aa57efc9d227d8e7d3fbd0e23fb4fcf2fe9fbd3c8cfce3c85fbf2f88aa57eec8b27dd5fb70a181220aa5ddb3219dd97eccdca435910f4448a3e4438e8d7ebdfaa22b828629381c60bd82c20b19f163f782a97eac28629381c609082f603d810e0b09e057e9c31253e5e5b29386e22279e597e8cda63725f9f072959d7e6cba639e5ddb2939dd97e5c83629391e647a8862212959a56781ca1dd82f620982c20b186f27e4c1660175ddb07a9dd923ac8ca23a472b1b287297e3ccf243790e242f4eeb21b887a215959a565888e5674023008904a3ba5f7b37d9f797e2cad22a9491b2338a2a2465f871df89f97e0c1227dfc8b20905f7b1919f597ddc99a048824204e8182024808a7dcc7567dbc96a0aa502f418902d402d1124025f6b2c58ca17d9c07a05c5f6328f8da27d8599f0d2999d7d8cc4233b8e9666490b57d6ca4a7d6492b24a892615e5f5f23289820988d7628588ed78fc8ce78f508723390857d6cec23208eb5430d0c64305f5728b8c0639b5f5328b8e6d244c3264b946a31a88911433c64a29290cd7d3ca4e4335db72939db57d2ca2e39e4f774318f757d1cc0628b8e7d7cacdc243fdf2a43f5f435d88fbd7cfdf1a3705f3b1dd89f97cdc26e0175f333208ed97cbcd822a95f2b44090d97c9c9ce27485c17c8c8ca35988ed7c7c9967955f1b77c90d97c5c10e03d805d7c4cd763705f0f368975d7c2c8ca1a088e57c1cdd66455f0301e81793e6d1123e64c8f3239ef57bfd9924355efb1b29033444903224d5ef736b8db22a9491b26589193f2cfce3f25ef3447901743190157bbcd6a3705eeb2608a222328d6638882d623b5ee7293864a76d5ee32639edf2cf8dc97b6c98621e8a557b5c1ca2235ed323589f97b3ddaa0175ea3228882d7a5c55a) (ReplayFast.packedGroup 6 0x781621f7bd8eb9886c1b206f805d854c08e854621704e81f5884cc7e1dd8d2a2088b4e2d6896656d620f79e8c8f3ac8c8e3ad620b44483c9881d0463d160471a089fe77a8fb681162030b282fd87fc94a25a875d87ec8aa1d661f71bc81c22095a931079a9187cca923656193049a19187bcda2852615b023a15987ac2c20a382f9879cdaa15d61e3568868d7a8c2c27a861df37090fe38a61db28b8c1e39e61d72d1a1d3039a1cf3bf9089872c2c227e61c720388bd870c07a05d61bf1db87f586ecc0a39e61b70f785b986ccdf617061af27b8eb586ac2ce14e61a73538539810c29281061a326e82d95cac53e68f54433698da2510560f5ca8c4658351e74798dc97beca3a7be4dc72608dc623b619f2a48c29866dd7a734854e6c961972f28e25864cb6222c8759863c402107841a6f4618b103841270d61872a18d95860c09685fcaf20dd617b2cf9f6185dcc0a113617306282e985bc09a7a7616b0738241859ce967bf8dc9858ce966658a352c7cb1e2c68971857c9fe23b615b8548e7a39c8dee2bc8d950cec33a100835d84cc40e1069bb57a5e1328569e9672e615b151854e6c261336cea13274f615736a910f4438a35854caea1118375853c1ca0bd614b27fa0b1851c982850cd76283a0b184fc68223a502f40b91f57fccd6a3a3cdd67fc8e8d84ecdc2626d57a28d586b3688da65a2586361a989a5ec854e618586b84e986a15697a984ec54614f97d184dc43a667613314f9ce184bc3ee2a9612b2608d66284a0b1849de8e3df61231b8889a1d8611f3bb8bd5846cc0632c611731fa025443d10e413611328b8c061f761033598dc183ecc423a560e7052805d30dc14a30d60e307a8831409cdd640960cb05083f97f6c89220a5fa719e89f97e7cc827755f9731f882156dde7a3ab55b33688dc156bcb522d78aa556acb7e2a955a712f8ca9568cfe23d14c8b3248c8a2a9559f7949e0239b8272565cae61ae42c70b181d60bd557f30f8dd653ed9928328e9206286120c0539b78a8db91bec6fa25c52e737188e547acdba479d03643a49132b59dbe1e9ca86363469f37a8a2a2659e527fb8eae25b9fea0aa83c6347411704595a64e68a0a1a7959656b898a0a587a6355a0e243a905e28d83120c994fa7e592e51e9d1ea47995a255f81160a5829e09c826e4e695a628a8996780831253e8912576805e06e82421f18181045d5a6568957e56b898a28a89967948d5683895a255f8a2a2659e522458aee569939a1a795ae26290e63fc81167e982a91a7d5a61a787a555fd5a656c939a56b957e2629fd67f695b5566cd3e36347273018bfa1ae4117565867e1e995a6036811e04592e61ae887e1c986c61b2959e2248776209959304e81713bace023af47a7569939a28295aa56b898a3ba90563fe87a6355a0e11e9e102568a0fa4e695a628a95aa28295ae2628eea4148996780a0e6566886e19f90563fe8fb641399920a595923698dca1e98ba632f9f9e56d8ed63a28dd239b5f9f7e79399843c6e220860e7568939a56995aa28295ae2628eea4158ffa78fa0e5841ddba7f08e6d83ed5a28408a2a56a8996569891679495ae19f8d56262a106565887a2cfa0fa4159eda2829399842c1020a282a9841d5a656aa10256895ae2628a2a2659e523559086566886e2808a364158ffa838610356a95a656c939a55f95ae17d8a062628d6a3ba90525d8831238894fa37582867b995b5839e0e656560ff26d879d83ecffa3fb90f583dc4b27865feb2fe9fe926fc76e26f60f3251896e0aa60ef30188ae34b60d302486b5812c6ca4375faf27f897a218868281241df0c181d307481de01755a37eb959656995a227f897a834959a218868228d905277ca0f623960d383ba0d27eb95965698c0628ba0f220d887e21292e65678cb202486be29b8ada2bd811e0f28d22090852f031852d83cd5a656889fe25e8a364158ffa83c95a283dd5ae35d957d83bdfae56595a683b883621f884a4b9959e4e6831204794fa072824183bd5b256995a227f897a28d90563fea0ee83ce0e256b60ef35995ad32cc89232c60e38388dc183ac7fa0838ced80ecdaa80e60e77b7a0e33699591816cc9e20c5faf569a0d21a7d39a8388b6204a939a26691e647a83120c994fa4b99fae22ca05a1d8875a1d9869e02683760f260e32d8907624460df2bd9e9d836d01641660d720f90dd834d5a656889fe25e95aa4e695ae3ba905277c9f5e55f5fa70a19fa5833c15a01760cb664900a3758c3e3a2892e1fe60c72df8c29830c67e3559e0182fc96620c60bb30188a61f789ee39f60b7405911e3a560b37cf88ed82bc0921ae607b81e911d82ac13a05e60a71e789b638660a3192a09f3808eb13cbd0163cb5def0309ded826dfc227e60971f38179824cc423a4608f0228171822ddba821c77a1f7608326d8e890fcc3f2171607f2f5906e420607b40587f53f9c8ca1d8875a1b1867e3f99df2239510b44288e581dcda23a3607377e881a1e2606f))) (q (q (ReplayFast.packedGroup 6 0x1099c61923c28a035648b06f86ea8fe6487228a169920dc2a70f88e26885f6f2509f6d7ccc6ea0355f131d88756665cada7a7519719199967cc8ee9464c99a04a82a9442c9827c442e3464919601740f3368900a0b88a3d03bc98235da142370825e43682aa77c896a442400303b800203c46872198bb61a1879536fcdbe2498dcd91fcda22868d6a177975d91ecda291dcc3e91cce967bca1bd80ae02a373628319fa28191bc28a04182a97cfc98e283868235d9f3d91ac64276d6467368862a5d7606f227a06d0b8c2e21fc646337a8eb2323894607f645f36b8539916ca1a1a0a449915c1ce327882d28fca3e6649032914c9ae81d644f283a13d87bc98a87b5edf2619edd82eca2e82e5fe32629fe13fac97e3fa50af36a90ad862c28e0bd473725087351b7c402862466f19b86dd907c9fe907490f2bb890d8b6cdd6649435f050a2d90ccc3320d746a326486a1892c82e20a86f28924cf37b6887a41690c233c4eb736c8dae79e9da63ad456b2338569912cd667cfdf3e239644721286ca1fb607327e814e81c5f2b3689f2a47d50971db90956fbc2ca2938df628b89f9631dbee71c8406744586761997c615398c590bc8aa90b644319c8a9e29e89963639e01758dd5e71b8cc6758643f329883190ecda68aeca028ae643716a89f990cc892844c67219ea11190bc67219d8122266875590ac8a219e86767e5642706d878620964238c28c222e08ead907c97a28d603321da0318cacb3a347490f24386bd665c6468274e2b2c58b8e2a94e1f38789a638a57f30528b968ca57e728d99963a457b35f997b25fc841a5e657b310197b15f9d82a5e8840e5f9641b00e81718fae3ea906841a1099849906d7a210897c57b0c0922b99ec161ed7da62a841a61657b761e97b5905cc7a31b8aa5904c312516640f27789da2928a4e19485c684dc14284d640b0d3834a17264072e88aa5900d7a261284125f9632302ba32178dc33678d63ff25689628fec39203563f7258893e0aa63cf27789da2928a4e170a3ce172587b60e841a61e63f308f81715ecc4025ec63ef00c81818fad88e60a841e5ec63e70ec8d218f8d7da606840261663df5f698ca10798598f6c30e55d63d70c793ad8f4cd360cf6047263a0458f3c49e19463cb3d08efe03863c7039a3c33bf8f418efca8230a63bb3c181a10c6c31a5154f3b3cc9e7e3ce63b72dc83d98ecd5ee0c495058ebc31251863ab2db8bd58e9c6fe22d63a30ca83224b8639f4de832e4a8639b0c5830e0c792c98e5c9de2768a4a29386520f785c98e4c3125b9638f02aa3658e2c3220cb93798e1c32654c63832928ed58dfcb760f6637b333a3772c08b458dcc20605d636f02b84928d9636b2c58a462928b7e33d8ca18d9cb0a0e363635bb831251961272dda1258d7ccba8c2635b2fd8aa58d5cefa3e063530e3a34f2d1a34b4118f598d1c0b607c634304c845e849e126140633f0318201669d9426698cc6668633b05284a20fe6337100a3330199da18cbc0d20318825569cb7e2cb8cfe20395a5849e1260f6632702ba3258cac4b20fe63272c1a32311a9eb31429eb20e3631f2968a622f5631b039a3173f88f018c4cc523a4630f1b2884a1fc629301e82328a4630b2df8c218c1cc761bb88218c0ca261dd88922ffa2ff1aa87dd826ca2e826473725a87360aa62fb261884a28d62f7261a2f32818a350f5caae0f562ef2288d218bac0c689e62e72158c3e8b88e8a249892e28da0da1fb62e34479122405905e1fb892228d410f265810e09c82a91d2c0862b6874a1ae62df2e28aea10c8c298b6c42e02381817bfcda27bf62d743090598b4ca2a28b9e9d8b3c6fe2d962cb2b98aee39c6047218a0458b1c02e05d62c36a79bce6bf840270c5a9f8b084061069a9d8b0dac61039ba58afcb9683262bb262886e84e5ccb0148036060404301080467bd5c1b7069cca6c384226bc5ccb106841e73b5c1b6ae9c4e1099c2507fca2a36181fe7805aab6aa9b2e1029ad16efc54e69f589b6268dc96eedcca6ee84126b85a8b6a29bbe70684026b95bbf10284126ac5b9301282756a2dbbe6e4841e6a262b776aa23205c4dc735d8dc58acc08a09d62af28782d914bcb2e14b62ab2c68db58a9ca2a2fe8d8639b61232d8a1218a8ca0228d629f280886e28d629b280886228d41d707881d60176297024a29304e81758a3c14205d628b34b880e34760678198b458a1c3460d083c98a0cb3a87f627f025809e245627b0e78db22cb8ebd044c11202383c989dc69a8646213224a21188bdfee88b8d2589cce7a88b8e7589bcb4e31e8d2989acc9e77562672b88d8d898c3de113625f22ca25b2d887617bfcdc27bf8e89895cb320e76253771a24e0c1908e27c86f2209624f25a8292209a24b1e1805d421c99242162472e18789890c9921d8623f1c2903188ec3fa2e58b8a34962372a08b6588cc08a0248915888e1ea888622f37a9fea438622b2b483c9889c39213162237f99e0787a83020bf8292) (ReplayFast.packedGroup 6 0x987c0ee51550b322590b1986c3124fd66170c494457dcc99a281898a84aa44a865825e19f88367dc66132328d6a281898a2908da609f9fde865a44a435870240c660f369a1957e7e03e4089f9d982ca9a30966073118495366c6ca3664ee70328ee5977e5de23a4feb2198fe9980c0b60175f8f2639f8d976c7c683465d7225a425957c0f692b419b062819a09088a252a602b19fa029840c98284060ff88c8175812c83a81240ef03ba0fd7e7ca1295740ef97580ee35a830e0c7a5da7e7a6024468ffa36f8b3a8e6898e26094be524947687ec69a048a1f9976c31e0c3a5da537660318a9ff1976e0fe0c7830e97694d997fc84e33b65db976a39997dc94e27e65db97fa5f635a831e0c394be50c89821869fde976816a4eb65ff0c7830e03b949197de39a03b830e0c7949297f88ae35a9432186816a4eba5da7f78dbe263a5f5976c5de43690ee3e597623f28e1e199841e13685664f7825e97665ff97f8d6a3b68d920c7830e50c94d21869d4a728864613a93dd97fe39a03b830e0c794923b689961778d6a0c7830e29094325348da6186827e97fa60236f9ee297dcb3a97d660343690ee5d88fca387a5f219993de337864675065ff289883622588aa52a94762638b3e1b2943e479910626b899e93365fb78b8dbd97dd4761a681221d665f318884ea1995f870049f8597bc01227e65e72a98be6566c77a0fd8ba11aacd9227b89ce56686aa97965eb27b89ce78f869a566a5e72b887dd96ac332315a4674128f45896ca06865c98a84e40ef03ba0ff0c3831e5025f432f2a0fe86540ef9758a1a35a85de91980ee0c3831e537560322c8d2d03bc31e97585de35a80ee23382de0c3a39e92ca4a62659432369861a7d094d2580947622c8122802a5aa259a25996aca4a46593de96a93ae7e0a5e377ba4ad934c8b231f9e221b881b607087561a9805d580c27e1868da61778d6a2868a422639fde43590da43b8f263e697623f2857a93386660de89ba26b82ea40c818a11a86ca4f7960219184d57d0c5de35a8a1a2eea5ce9348b3e7d0a1de43e947613a8cce338892240281224f790de95e94a9975c31e97565db926919550fcb3e2638ffa373892e7b840ef0c7a5da03b830e50f830e26094769168da650c543f52094167cf8da650f65df19f875903bc0ee976c30e52f40ef975830e502830e0b785de3598a0e260899a8e794320488da603ba1de22c8bba53465d70c394d9806c83e80665d31a0972d973c5de931572f2608a0e23956130a28569580d61231f8c8258056135cb8c9e58465cb04aa121971c42e94750f726390f57c4c6e22279f11865ca1a179a195970dcc2699854a6c552e726092e5400d0021e5659b1138ba61e750f7239902a77c8ff243690f578cce0278c85c684fcb9e1e260c378389f97e7c62a80f4e1b1919f9d0f4c6760f447a338689b61e860a73ed9762829466f19b8f593faca0e2cfa13e3fa9df224b90da7b84fef7f0a599373cffa3fb8dce830872196fc76e210879596ec4026c265b72b48b655a2c62a186968996ccd6638865af0e483c996acbca1369f41305cd863058e7d969cd862fe8e7d968c89e788659f2cf886633b61bb37a8ec286e64cb210819a9324f2f210819a0ba8f2e932659b39e8e763608bf1965cb3a2cf969622789921b8a5930498761944cc7e9444aa32a88d8d1e9ca6e1e9658f0e786ee2cb883192fca8a2a78db692f658b2c78b6590fca8a19d8a9619ea43d961c98282c658304e80b607b657f5f697921529871837c09e837657b227a16995dc13a07b5f8f2199f8d95ccd3a3638a6e36d5d3374c9c921069b2d15ac6ea15a619f29da19d95bc41a6cc656b06f839213365672cf9d6565ec73e65e65632bd9ebd957c9827c8655b20189f9955cae62e18c21954ca722a48d8d953c1921fc626794da265952c44630b65472bba5430249e9d94fc93e27e653b2b88ae6247653729d8a9230865331db883e314a2e23a5652f1ba876194ac83e8a8652777c9f21948caea0dd651f0508179946c3ea17165172f285f23875ff33689ff1944c8a220a650f6f69bb61069aad942c6f220c433f091833d941cc86940c1ce20a64ff079805d93ecfb61e664f72628a0235da05193cc67e86450ab42a8c5993bcbea2a964eb359a051939dd1a6fc841675c64e320f96bd937cdd6443605321886828148a35936caf23635e332928e0278c85c587cca7287c532f218932d928c0fa92864d701f82a9934c5de35aa4c643f8dbd933c5de35a8e217d0c6667d08e1d932cc4686f5f8f7e38dc983fc9a683f64c735a8bba3875bab6b286de6ea64c33698da259f64bf19d88d225c64bb92a883e51b64b729288ce28a8dea76a64b3452831e46964af0558162017600b265826e80264ab20e886252a64a7467831e451602b260a0298e7e39a8e764a306f839209080d6927c6f222d649b251896e76b649724e89560aa5aab6aa9bfb925841e1009bf9925dc921049bb1096c282096649370a9abe)) (q (ReplayFast.packedGroup 6 0x15e857614685221479f061829e224f784ea97c837e0e0854205a94923fa94be802899628a88ce7b890e643090d63c98b3e37a8a4a2638a427e3a59e2e98b6e2ed849239e82ea0ab89b20af85c247980223a886c6018993625c5e231919e217c1df067c88665788c60a86d5e17047a00a2658a2a88ca5120a2a4a1243c09a24350f31bd80d540dc87a2638a2a43c419b20b866e29082de047831e06694de368862a92ca4a6502943209f903652f910a7cf90d65248f2666488ae81d824226ea17140dcdf6047898e1bf88ce28a89968028fa21b294aa29188a2090a2320709ecd3e8ca2a3688df628f90d63728dc22ce8d567809e52026872639f860a3e8857a0dea5620f24fa33688fa23e79036446a451066cdf60c7811e2638a420b78ec27dea4b2929940a50c93de09f8da60669e2252f88ca4429f3e435949240ca2127855e233b09e227dfc8ae88b9f55788c99628a8ec226386fe524959e355a22e7f7883622890d652a900a8075e171b294a9714d04a3d659832cf9fcd2c4c91680b9e5103cc98e1b280f11facda27ec46db76e8e7d19bc30e19b46d70488b628a1997d19be23e0c786d661a968a20b8df629082de537940a50c827e1b694be232898244290d63c98f9a664903215ea0763a580b22c489ba0ba87ea19ba36d1b6d19e04888ce28aa00a91586da4f7865265f94d23b584ea715597f26681227e0a25e04e83d11b6d19e46981228eb805e06c9f7e3b59daa92b9f0661646d70c3831e88f882e290943209f8da6186940a1b593de1b694be916910a53490d643b8f9a3f2857697c9f22150816a85194911b6d19e469812228aa00a91586da64dc28a94446db4f782de91094d213a8a2a915812280286a246791a6292a51215a8dae1b6889e0708c8a78846db53493de52a8c461b69dfe7859c9d1b6dc563a79c511b5cda646791a60488206114864695e94aa8eba52652f88ca2608d7644290d63e6903215e86d61b6838e3d58efe000997e6609936393866265765270488a2a802a456944e4b601763af048a3ad910df7a910645b22c8ec28648b627b08d2d915c99a88c644322c88ce292899a0489f82964a12277ba4b608063af0a2a48988fc30e0c79475845cc0622b8d257dccb623b55f2350285d64eb5f0753484f64eb5e2b1b8a45547ac34e0d285b91c0c702865a23e43549af0738c8641847231c89e2a7b8482f03b882e8eb96e920bc0ee290882e26b88ca35989827dc9f0684596e259b827e3699f2222588aa5ae96961b28b3e47a5f232608d66284a4425a58b3e7c864432608d662848122266a459845c3127dc5f077dc882e26b898235988ca03b88ae944a4420c4966e3699f064359fdd7c1c27e290999240c9f061b186ca84596ed944c82e22b9f7226b89823598a1203b8a42048899a0c4966e09f8da6916cfe62ce8dba80a90da097a525910e5ea7dce61e26b80ee7dc94464fda612507470326088ca36e92e643590ea40c905e1c08a357dce61e03b9f7226b5f2336e90da77c97629889f220b58e1d26bc0ee26ba12b5b38aa30c4945126bc82e03b89ae2a8a12a288a5e2263831258b966e5b88d6a17d8da6988a1dd84ac82e2a889ae03ba61e516898a281a12a4158ffa5078da67b794452a8c8aa2a8612b28d9eda20d8aa251149af20b80ee29088ae2a8a12a288a5e2263a44258b966e35a85f67f5827e3699fde5bb90d6436976238889ae40c86c61b2a11784596b9910c31284ac82e22b8aa2289a44223380ee987916a507898a2818da651193f635a9fde86590d62129992513a12a291877631f8e0227ea51280982d20b380ca25a810e0174aa3421827278fa1fa9168ad62a865eb03ba5e30c4969593ae1f6004645b2658a2623390861a6812297a826e1d5895a76a83d180adf6e80a875584ad41e7c1946520bc0ee20ba4ea98796aa5b3a45a5b88bba59b8da62608d66288a1de0b5a129916c82e03ba4ea5b3898235988ca9878a22290966e09f8da691688b2048899a3f98b3a36e92e6435867e40c86c61d5645b36996ce26096aa916969593ac82e03ba5160c4945293a9f735078d660488da67dc65170c4944993aca06262945293a944520bc0ee98aa61e5aa962e17d8d6a20b8eda5b8a4c643e910640299923fe966e7c19fde36f96ee248a5965ae88421dba4ca1fb95ee30e8646775482f03ba62a58b8d6a98785f628889965aa924a49488ce290966e09f8da698c90d643699925d89f069458e225bb811626b8a4a047a00a20b9032263969622ca5e27e0482f49292521b1882e5ae86ca897969520bc8a231f882e98dc1c292b663335a899649292527f78dbe2638b3a5a5907604788b209b9f761d886ea92b662b03b898a0c48a0651293f635aa62a516886e28d90563fe9fde507662b35a899645c916a281898a5078da67f7a196435886220f9992511944e7c1812298a946598be00a017662b802a4d1978e592978662735a9fdd988cbbe05a81151a2c68a008659325989462d8a591) (ReplayFast.packedGroup 6 0x1b3c996233891676ba10a0ab86ae2589f850e0c0221a8962e03c898e0e096ce35d86ce7f7966d1b3c0225b3962e15ed0da77c9f5e515438301088ae00886a2492925203c898e1bf882e28b8a42265a00a59b827e1b382720e0824205696ee0178636070857a5ae46cf802815a0ab46a31b386a203c8022904887a0c4945250793f627f8d7698346cf1a880f220b804228b8022290899680286ce09c86d20c4917245a8702225877687da0cd1c0c98e290941e516944e09f8da62cf86ca37391e6415899e7b646d321ea4111b3e00a2658a2e7db9dae795891609e8d5619c86ce1c08a0a45a86d297582ad1c0c98e8658a36369905640d96711b4c98e507945a5138da62cf86ca84e899e47946cf265891619c883621e837e495a4260ab437f21e837d1a8c31203c898e0088a4250793f609f8da61a8945223289fe35d870244246a3008804222b824220b941e09f916a059815a84480f226386fe2908996802838201794660708636513857b1b28fa10bacb3e33c40f301080220ba80f204888aa1a8962e59b96ce35d89827f790da77c9f5e15e46a301080f222a81220ba80220c485791a1c8565a3457b2668a424fd941e514945635d827e369898227fa0b23f9825e2cea0290bac042008882e26582ea03c812290b88aa78f869a355875619b86e24929256486923245a898a3698856282a1390bac04289d80f1080c31245a40f3008a6165a5404300880f25aa80f2010802258b945659b96ce36986a102cc9560a29ecd010c0f200896aa02c80f2010898e1bf882e008899628a924649394565b8966e0ac8a1e2cf886609f8da6372943e4358f2a4468ffe42f8f9a0ba95ee08096ee18d87ea28f8e9615e89b63798de21b486ce1a1903e3d3a365080d24a49482010bacda62638b3e37290d63e6827e18b82ea15e846a124a59d02cc0f2010898e1bf882e008899628a945659b82b209f8da602c96ee18d8df63c990d63c69fde3559e02794809a1c9825e2a88e7d3c9c98e66140b300880f220b94560ac966e4929252010898e1bf899628a8dea02c8ec2567a49a7fa8d560978e7a7f790da3c78aa135cc5ee8ab4aa3174a2ad02ccdea2658a2a02c40f3008a5163cb80f2010802293d8aa103cc022945899620b8a2a01080222188a023cb8fd20c4a4c22628a364158ffa41399923e68f26519941e45b916618d991609f9fde3a5857a26e89b63798de250f8d722c282ea03c903e12490a93f4c98a28080422188a36008882e415831237a8ffa2658a2a1bf898a5078da67f79ede355945a3b0959d3cbc02298642037de9e1502ccec2438959d010c02201080b25aa96ee58b94563688f2e00880b25aa945628782b201096ee36896962668122492925220b82de2338a2a802a45659b827e18d8df665f8ed65b88fea4358ff608089223f490765ae8a462279ece750a3ae194507730fa0b64374fd32668122492925221096ba291a0067b3828a07083b27cc420328a9fde3728d569659e0239b96ba19f8ba696f40b30108022488a5160c48a020b780b20808022930898a516886e28d90563fea01d080c99a04888b28649f822d8a12204e907679c9ec285b82023488af612f83c91b5cd7687b40b3008a51600886d60c48a02930898a516886e28d904e4158f9a6648ffa519941e4fd916e459827e18d90ae6459fde28f857a3a58de63788d7202ca3662c28fd17e3cd567f746d720b8a2a915812280286d57c1ca0294c5223008a615010c02248896aa5a5962e515966e36980423cbd6ce1a8c982098a141010c0220b7882e5aa94567c196e259b82b20488a2a80286a29159f8e09f8a4a8eb95ee18b8f2e5ae81c281b828a15a87820105f8f492925294452230089222048a615488d222008a515488c0224889fb27f38312008945a21b9fee0979f8e5145fef2628a0221b8a364158ffa00891927fb8da6807d3f644294517fbd0563fe905277c961e59a8d765cba28236f5fcf588965e5a696923698d768ae5fb300892229858312802882e28aa4562658a0226280225169172507916a21b8da628d904e415900a3fe8dca2cea006513a4ca4f2a3ae9445f8f7f893f57dfc86e9385223280898a008882e0b79f06488921e588965e3699f7e5a4a14209894457dfcec237a8a2a265959e355a22e20da1957c1e4429165da737a8ec28a99fee79d9da5661cf266648a3e0ba8e961b186ca0628c3a41896b964dcb3a3394feb3c999920ba8e960628c3a30fa5a25ae43f300483f20174eb737a8ec26614bb776a8181148cdea3b0a2a614849b335595b119bca2e22a812678f869a360875a2d4a08a56b45233ad8eb1147c77687d438337a8ec27df437f21296bd0afcae67a742af265a10a24586ae017419b0198ac20d840230c3866e20b819a0c7802253494de368862a7b890d643b8f9a6648fca3a59f0630e8c3e31094aa4f781ce0f784ce50c837a09f8579008c11e26394d2469919e468919a502943209f8da61869ee243590ee3e68fca)))) (q (q (q (ReplayFast.packedGroup 6 0x89fa17d7e9de9a7e961cb236a1c9956c74e231501b40685cd846ca2e8466533284a531955cd423d8654f2738ba13e9cdee3e9a19d950c13a7675e6f04a9e6d7b3c06a7b3653b3198ba194cc97e23b44836d399c61209b95949c29e0e2875d147ca26147651b0a8829625c4dc70988a16371627328a8dea89c65172b48cf63096513161858a1225e4f12080ae793819e3c28f5593fc7c665e4e830248e8193dcada82b63d34108c598d3c996780436f2c1871a01a8abe7fa9e362f0a34d01cc0720db63532c180ae8d44fdb3f68bcd091c2468f440eb3f88f0203a644f2c1a44d935c08656564cb302a27986bca2a80746932b38692568d5a20cc591786b9915930e04225c64a31b288521fe604f314a04d8a9e2a690762af26da2ad8c3cdaa922510f262884a443a30e4029016413911e28d89a681d510f2628da226d89a2443649b368a4893a3cd663688e8d922e2fa314904e4029992820e082911647b28b8c1e89e61af407900a8125ef37bc90dd5a0c2ca27e5037327a1ae40d567328a89f950dd67250d832a5a064771899f0591bcb921e2645b1f1a2957b3cab67b364530b28e0219285c5295cbb279f9e4e2988a55913c38e8d28b41910cda23a5642f3689899859c6263148da28594c232b48c21909ca261a687dd904c64e07a8ebe27b89f620c896a0c16407368a3ad8f0ca123599f0d03bce0e03b63af35da5858eac13e05d50332c18b723e34a3b0d3834a173427f1b2827d26ac2860bd427f28e8da609f9fde435900a40c89aa953414f05381f5429c28a42940b30a080b18e8cda244263870bba5596a3c8822cf9c6d1b7da8e86386de6e55a8f6ad9b021029a8d8c5c05e004a5198bac46e31662b70a1a0354c4d00a66490de24b8e894b1d2c64c46093375a09185ec2ca85e62af24b87fd817e05e2a9617b1909ddd4d0c4ea85e52c74d0832a4b162a77e1904d8a0dd366c284126f6627b37d860a39e625b2ff8aa501fc07e2c4624f057816e01749bf20fa2a226f904d3e3cf8e295623f94e891e79487d6264a0ad88bcea61308cad884c8d223589e2279a40572dcada1af5aeb1e49adb1c4868d696c3fe30a5a4b2b6a54168ee0361945a0b05c99fb04f82f567dd69621496b90c6d56e0ca93810c2d9f68e6830a0c692b50c2c30a0c4931567dd9f68e8a3864b759f78e79365151c54672d9a3a156853e692454715199f66c185526b659f7150855e6ba454767d99fa1519a0968edcb668e854e6965cb715885561529cb5862ccc68ea60c301aa0c20394f6f3d68f6e0e3800e0f655b731f9ef656d617326683d201781061d542c307288a20b0616f3218d25857c0b6885614b0a281ba0bd6147048899a289869a42188aa915875609b815a0f46143210a4755c3d6920ca970d72edcba8509a0e1509aed850c55614f9a4d72edb0a697854a72e613b65d871a74261232bba0ad844cad636361033338cda7645077210907583ac84291e60cf27f8a02282948d830e3c20cc60bf2ce8dc982dcb3a626c98a62660b335a8da6896608b35aa25981bc64a0b2a09e775896e5fc830580acab61c680028c5868d55ec98a2cf9eda55e8db9441d1063fea101809c8da2338275759dd667228cca71f5d673348cce759601f265827293542c30a195da0bd82420b09f157cbca2a8a99f2e39b5fef2ab8b061c78cd62d15feb2ad9e361a38fd63d35fdb89ea2ea0a483057f3d0aa61b5f8740299927e15fb302b846a0e35fa72cc86f926fca3a28089bd7e5c62683e5f871fe87f624ba0817e0c96a0bd5f3b3218f197ccce967bc87fd3abce023ab5ed34fd962e0c4950d7b3c71a1a35e7310ca521795c0c203282a225c575f249975d78acb9e0fe5e170c78115750c126922598725ea15d239c97a239597f22ca5911ecc7b2955591725fa44d567c99a91b524f0b0a189491c85e83a469f3b0869d488c8ce8ad521b28a959d479c28e893516f260a14940de0be3ae47271de8ba115ec77637da40a301889240d872639f8aee15e51671918ee9438cdd638950ab23688d614e46873278f190dfc6860df96991a1c87a1a150373828c6a3ffca461dd889297da0253fac41a6c94fd32279e292d5cb563f44fe7023a5c53f4cb4a2a94fa3062a30d3cbc8d27e94f2b216968d339cb3e3394f2730188a61f74f1b0738dcf2258cf31dd88292a8cc1e39f4a4335d9fdd239c9fe23948cb0e4a48d20bc7767f6451f2338a461dd88928c1851d1faca467ce46af1ab89151c9ca461dd88928c18cb22ff8be60e047037468e1675c41db076a4fd1b4cfd642046cf1918c8d1a8cd76974457b291a3060e0451f8c0a0c10e0caa67839ed10acc7762249f9503cc6ee418404335d82b1008c11e03c898e00886a258b80425b38d7659b857a7f742b37d79df24368dbd010c0f201080221a883825b88b3e58b924a494882e28b8a4280294560ac966e09f8da67b890da3c78df61b3825e09c924a494898e05a815a045805e17b82da26791e61b296ba225851d) (ReplayFast.packedGroup 6 0x34186fe605c80e08d88c15fad75a5fb8d7e5fa98015fbd75a01995823d08efe94f976608d981660097ee7faa583341a1c57fad8025d697eb01995823cc8bb25fa980d5fbc2460ff97ed605c0665608f423bfa53e5d98f464118f322ec8aba8de980e12f97de02a8b0678d80e613b8b455fdc21e03957ef1e387c64a197f95fad5c60ec97dd571c46e8e3558f089a621560c2460ff9da22b28aba604835a60050a32c595a935fc8ce9604a671c69fe90d8c8d62338d950d6c8d6233a43d091c8ce5f897ee09198126058e4e36442475f8835a107980629988ce7b097fa9748aca5fb83623cc90929349776238824658a97ea197857e5fd435b0d68a6715390aa5fa435b934835a60083c6925435b2b297e20d68f464118eee3cf90a260597ee56093ba39598062338cda2f48bde2988a661e38b4635f86fe1a0a0d25fe5583233958235e8d6a57155835638d6656057ef5fb841a198811556ac8d62348ad256a65d323380767b097f9969c12605f65831bf871a1c797fa97697fd94fc0a608380e594ec8ce0249cb693f86fe5ffa5170898001934c08a809518f11a918d92cc07a23488da04ea601222c93a94f45bf1a385be222649b2c2a36e916dc523165f0b29b8a72329570b21f88865c2497f25f9f09638c99a04a98e1912cdb236b8c01205ca46253881627e643f2b58d9590dc6fe56545af16ba435481c70e4a151ff359a5d1456d20647f832a45644bf04e823620380c612f46cf38086cd7fac06a7fa602b01aa02915eca2e15e6243284a2414a1c0764a1643337fa539232c102232469301d86916bacabe6ba523b28092391a5cace1a5526b1029269091c552091642b2dfa515904c23691663f308ca58101ccac601c611334ea11184fe43e00d4153054a13d78ac15278a62d790c80350abca260ab625f90aa4d178cc9ca78c457b90c857928fcda228f6243260a449486c9964864a432608a413c9ca2e3c961e3049a25d824ca2a969469701d86957d7ccee8b5a41d77ec286043a221766c07a5645bbf01e81428fc52872b3a1e20cc527b0249ec21f5a24256552772b09da149ac45e04ca3b5490c59277e522b15285526ce46af28986ad470dbbe68351bb2b0a3313f6cabe3f6869546cc99a04682a9463c2161408f827988f527688a5a7ec51071589ca12a5d53e54b8d6654e4a8b189a0911fccc9e90442e3282a49900dc2e200da64e49442e300d82de0c3a4b1016c0220c2403701691060a1803629391b2463867a23492524a78da295e9f4e92f92061848976265899a4838c524a192764478e8e40592968129279016d0ce441403744180364338a4e0a1899692f404728a8f2d00de64243391b246380362a58a9e01680522a28a7a01187f23b38d8a99991c20ca91ba0b88d6648a84523148cb6766522b252a669483cc521898e95470d18e46c90ce1fca6662a78a7a3628ece990894a2a58a8a490926a359a46a32d91fe3149d991fcd1b2262918e19e88d26fb87f248a9172490a52a4149df27d7920d1fcc67a2349bee99090ce47087f246c8da2463a476252832a99ae46a45666674709271990d0ce293a641997e65e7976663828a65f25b9ee5994c9fe35da195441d14a99491e13b8cd6636891063b8665b17a98ed995cc3e3a5527b6fb9279249c83e280892624b8a3683690dd8b8c18a8ad53130629f853a2ca021dba2e24c48e8a413892628d62e7280876e375a2e5820cdaa30fa081994c32a474664f0c4928f0c7917146cd1b24a3832a4985bd7417a29d6ebc3264b15aa76f59bae1069aa56a6dbca6e8841a6a6664b0c892c5991cda67b766430a1a4bd814ccda1995b3f07189a945fdbda710840a74d47f30ca917d123c83a1db86ca812848e1fc52832298c0e909448f124847a1239b3d491c85e2638b3e1b29245357cd5e0f544bf12f81f548ec97a81451c30ca91c13cbcdf63cb518f4a0923a0ca918d98fc9962454f2f29382ca3cb5e672db8ac22f49e668cc663b2e2a339318d6ca31195f9317cc5e2988c6198cc95e2548b9e16689f993bca2a7804c03300a4ed98ac222988c71e0004ab32ac871a01c661f1f18175491d2461ca661b64ca61308598dd97acd7a66153970cd8b0a14c539328b87e91fed3be04587fa18793951fed3924eb93967fe938e42b8c4244790168ad818a07293a621587fa1fd892226d89a285562a72158c3e8a9539397a93ba4eb93b20a1914e45493924ea810e983c99657682ca76ba14a7cd53934e493b64ef8a2e0458d7627f914e45488ae7ea938e368898a189a406370825e4359fb6664939e3a5a0769228c3a37493a60b28ffd97ae5ea4ed65f718c9f0597ae5ea4e565f30bd89f279665eb36993ae4ef93a27fe938e18c9f064e9a5e3072a2b5975d11e405a049968c2629685343220934196fccae72765a3285a4054d0c6264d0659f27c87dd965e0de0f2516f35d8da645b53bb4ee8115573cdaa91d53bb4ee832a573659319381c6880657b0a1a469958cdaa3a5627f)) (q (ReplayFast.packedGroup 6 0x4e8241582c8a294155ff583960a5c98c4257f560f5839749582cc5230f960997dcdaa97d66b327b89f217066af27289ee39d4ec732e8ec5896d47244394a57eac32a7ccc31254b562b2a6805d50bd62a523942e514a57a7ea542f50b94520cb94c24f6945213a92c60c793768ad90ce07294ce3b58cae3109c9d50bd3da514942e7cc94ce4339fab0c793757ccc32e36a86164b188ae531898a0c793768ad818a07294a64838c52443a16644694722ce8ffa26681221d886c62539f321da94066fba626532569322b9fa958ad48e0c4969258a5baf2f9a2595a4c32a95e952d58ad62a282832a5a458e31049c955a4d66a57a952e5b496d65a4a6ad5b6c60a8ef5693369898a18c90ae310911a8588ffa20d887a2158dca5a496b62ce98e158adbae0ca952e58a96da5b582862629fd67b996dd6ebc32a57a952e6eba6af43396dd6ebca0a6eb96d659a8da60b28a4e37d8a2e8ad81ca5ada48a5a4899a05aa1e2864894e3a066ab54090ad9a9e1366a866a33149f859a7c8567e15f93803844d5c5c15a7e456a725a8301523d6a6523832a5c562ff048a2fd7e9c15216b55a37e98b3236d4817167859a05489f9053c0ca25389fa205814d1a5d5a21a5568329883d9353ca4e14e90aa353968131dc53a15140f331d80f1457d20a484832a457669b01e82419a5dbe27c582419a4e1f61dda6017e0c1ca228882a41889f27e0668f999a2b19a2cda66266133265829e01f5bab26588ce88c8bb56a6da9a84c840e6ea613384c9af93aaceaa9a1cd3a36d5c1f0508fdd5f4c95e76a57cf1589c1d5ead76e5e985525f357735ea977215497d19a0e52285f8e7199fc46a7b1836599ed27a1d66603009803a06061d702a8b0687565bb64c840e646650f17289f29808011863cdf61725be319ea6016dedbe26de845a6d25be311584666f84c5b2968a5e31661336a684066b05bab6f2840270b5aa39439aa296e9c416a8e1321019ad56a1c67619e882200d46df1b79baa6a184061089aa16a1daca1059a856eac6de86384266ea664f050a64d25fca0e25f66773498b1634b667328a8dee3608e75980c676980803599bcc8600da41599acc0a89863ef013a3ed999c04a00b8181713dc4e67c664f01e8181990c46a6d056732339671988dbb61079bfd985daae6e69ad5980c8a220965db00f802609d5abb265a5396a4da926ae5a0b01e9d9a68265d32628a35952c7768c1653b28a911289fa4ed247ca2a2475e0389f9e016e6c4021029b316aedb9a6ae45ff00b825617f5c4f67b840a6815bdf012802e05c5b9b71384126e65b9300a9b916a4da926c384026f75a931029a9168bcaf27a95a171049a2d67bda16684841e67b4c973258db24594dfb37e8d3a3af61a716ea1a617163bf37d8aa328b8aa18dfc98a7f762ff266a0057bfcda2262a1962699efd855c61e855622f38085cd88acb3e2208ced887c0224de5f1b0fe9e2a0b489f923ccd764429f1a23c620f0928275849ddaa3f75fff81c83054a9c32a0cb92a57fac4b202d880e08e9f8b05281f52cdc0e22cda38d7afca6e8ef58c3985952162cca261fa47332b687322d9581300d8caa8838ca1110caea1109ebd603e29265d49cf27b89ce8bf4dff37e8dfe773a21d601c3460d284c9600c31254e57ff0a1a14a7ff57fb0c496e95fad7ea502831e4d757eb0ca830e54457e34d7832a544556f0c3956d5f7c0ee4de57977c582a955bc32a55b578b14b9b755ddcaea88a41df19081dd5d9c47a142575b5e298c223898b1234c34a23588d22e29f8956acb7e2b88e46309558f2038d0a88b509f33fa30935fc46284942bf118a37d01bc06e5e583ba01b97960ef82bd2accbaa427908a8c78b450afd8025f8975a01b97960af808e10f8d7e854a4d20dda17e44483a260197762aa98125fe97de3368ab22c186d22d1558332ea5493c5d5c611b85250afc9ea27988d6236853a1724073233894e24e875e1d887c6837406f01b95aa5dd406f5fa9802563806e01c97665f895823cc8bb20af83672c19fb101cc072604958e23588ce7fa8d950afc3ae5f7424702182bd01ccf1609183fe01b97ea6008aba15883663d08baa563980e5fe80721c3823e5ff580f563824623488da94e97de0d180ba92b4f1709183fe01b97ea6008aba15883663c597fa60397de94ed7ea6008b0656380863d190463cc8bb223397e27ec97667fa86be1bf87423cf8ce25ff5feb29fa4b1603c3ae5634f3f2ae8b062d14f1715888ce23892c623382460ff806e5fa98022ae83663cf8f1609a832258a57eb0f1958d56ac29e563d7e25d680665608f323d18bb241197ea5ff958e60395c65f783b26008aba1c7a379563d75a5fa97fe01995823d08efe56a958e60055ab5d697ea5ff822601995823d08efe2338b167fa95aa0d180325f780aa03986fe1c49cb65fe5feb5d697ea5ff80665608f423bf8baa6019aea94e97f95fad75a01995823d08efe5fa97665fbc0a608380e15fad75a5fb8d7e60097ea) (ReplayFast.packedGroup 6 0x43e91ee47c95864ba8a16576811e852929e57050fb0c88ee237d88f60b28da20a1860a90290fa13a92122859db680d818a48595da047a5e285280364a7972257f8c52483816a447948e405a0e21db87fe5c386c6266a1e1485c18a1828df60b28e860a18a4e4d192c630288ce2658a2a27e814e774876a25c8d828aa8eaa34888368e1933a314a07a48352130b282864bf921659395da047a5e2852816a591929e590a0e2484963d43ec3223b88df60b2860a902a6ee3a1828643e85da0b592fe48595da047a5e285296464a78c52592a1aa05aa6d2484c99a40b50fb0a1a0360628df60b2860a90288f636895a21998fba40299928ab90fa576811e978a14a00d96464a78a165c850fb18282ca0a188f64bf93464ce8a1615e82c64b1a1ae05d4ee323d8ee257795d65868d6a5c64ee323da6ee0b28da20a1a036062973643e8ee24d396564a49296576811e8528a164a797413b8c28623d8a223758ee2933964a4bf92124859747576811e852929d5cdd00a664a2ae80f9736978934d077c2ca07753530749085315c38e7148c554a7c10e98b529b13684f24bd522305f8a264884ddf7ed826e0f4456b233856a9278971376c32a43383224d4828680d81ba4a78dd901fc07e0aa4ddb23d929a61a8286576965a2859746265810e7cd8dfd24acfc23fe8fbe5d88fba3e68d6a933a6263878dbe3778dda263892a2ab8b06819655f22b8c06348652730fa69d905e41681263af187a6554e5c25e9614f5b4e58f59841e55e09048ef2608d6623b5f971849f4d78bde2e7f74a1728582628eb55a313a9f961899fc528fc61e26386ca2338d563609fde435900a28f973e812827a0628c3a568a10593fe12e1714e8b20f8e89909cb9a90962eb024a61d892cb0a8ba5e3327c9e316a1da86892559b38295993aacb263aa618729ba1853b8cee223d4e8f2608e8d929e6d69294a7b19d8a79207c4b220764bf380a6d9707c4367075d9b019a01556ac2327664cfb33e95a96bac06a6ba46af26586ad926c09293f4c7331c8c6631f80362a9644b20e9de90fcd1ea0fc625f264a25d909e6320fe49630a8a52502cc96202c6387291a38578cc9e278c4b239348b21793c13279363532aea3513e9cfa639c641711e973d83fddaa83f63bf783a416979627f0b38012886839213561731f9849292649b33fe89b1841c4ce7e984d583be04228e60e3314a5d64834f8b380864688b8f8a1705fab3149fa9817cc06229979690949cf83b89ce8458b5a360a41555bcc6a0fb87814a2c8a205a851e059a692004480b202897123dc32a9b8956e9be8e8623d899629382860b295da37fa4be852810e09b805e0ca92895e5c77e421869a229826e85c4eaf31f88a23aba44a349573f1dba05d23dc8f65cf4a9f0a195da5e549cf28a88ae3019f56273a67637ba10529eca7a2a7a0e189ccec289c4dff0a19dad323cdfe32361ab3b5a5bd81ac3f65d44ba32e8872627290d34349e51817c83a81a46af09c86ad5d4c5ba86a85c55d3ca261c98c1a89f5733311a5fd5a9c4a632d41eb19081ea5a988255c6ca229964a3b0b2864228e81dd5c4de76773481f032881e7e25687783a05d074c26e09c81d1594cc52975a311249cc52249a47558ac2865768a4e0b28df6978a14a27e962a1e2561709b8259572c82600d512700da21940bc11e878a1922d8a59523dc32a55b96529b99756585862640b975217682621148a160c89f4e4d2828668e9686978818a36aa6aa5cc974e314920e445911e4499df24058fca19984da572860a5c4867e23d88ea35589228efa6fe1ff5713864816a5c4a04a5c64fff28b8ffd585c32a585a57a55b66ff1db97199bee6e60ca9755972c99a97266f7189862a54266f3187862a54766ef189861e57760e399b867a83880354bbc62618792ed9b4d5d65918c529b462af1898c52483a2ae8c466eb1eb817d540c666540920d9aac62613aa6aa199575f07a9ff540bc5ea2858d7a5d7902523bd02e23b66e7433956d9b8c3224d266df28b9dba1ac87dd8d6cb625804c1b306a359828e0a29b88db278666b777185391fcc64e1fc81ea9b74ebb3aea6b63af66e31929dd59b7c96e0c066db19282ca17366d70ca830e47646fb1eb87ca27e428300f82821be65971d9a5959b4d64658f991659066bf2a1a6bd773cc9e00d9dcd9b3c9d20bd66bf2a48ca9373c1ca37350b307290b1992ca3281c64a3311a445078c2c6078805d5cecc0e34855ff57f96d35b4832a5ce5fab065a4a157fd5fe5b5d6d65cfc32a5cf55ff7ea832a7eaa64a7eaa6be58184ea0c395668ad90ce0728ed632b95fe72766cb3689f959b0c1ba03566bf7eaa6be0caa6c19b1c60a380864677782ce0fc66c395e95659afc30e7ea66b737a8ed95d2c60a5d25fab7ea96de5b3942e262a29e41399929ad95ea42b96699ade57a9ad5fab5b390ce7ea66bb192a2019addfaa5b365072ec9e358a3c1660045f9300896d51e0c7822e8574b7e49dd15c9e28e113560f))) (q (q (ReplayFast.packedGroup 6 0x4f784ea51551e330a8b8a6a851df4ae86824b151db1179bd943fd0fe93351d71bf88b944fe3c24b1513b0d99b7543ec1268648b6288250e3203a0f5431d68a5bb863659b50074b29c42401821e603500771092ca08599e13fdcbb27aa4fbf065944d3e2e13a74a4f1f3c78c3e31093d535cc0225174193086822635c418f06381924f54f234db936a1a093753c7d4ea4fb8c4652e42db115845e11882d93aad37a01694d5376ca1a4384d7360399e12c4dc4e67b84026854a3f0ffa08d288c3fe05f48f726588ef4449e01176c63280e41e323d807e07888ca0a1807e58b96e696896ce04388ed078c1e20ff817e01f85da54c8a2200896e5288c5da0c249cf225877693a87e9176c8f6176807e58b96ce96896e5176c6ae17688ef01f9252492828698345db07889961768a4e0ff8df648845db01f85da232c8ca54c45db23d807e5ba8a2258b85da5b3826223b96e5176c07e5ba962e494924a23d89ce1769df9273c1e223d807e1ab89960a18a4e0ff96ea58b922256489f60c185db18485d926ec24e8ac48f701f96ed11fc47e6e541e301f81e2232d6e6016c2de0164813233a0fd007d902666854e007469f1a78c4230f95e51a7d6be31495f1148de0e93f41e3148807e045953201f96e65bb8da258b81e228596cd078c2ca2938df659c8a2a26588ce01fa17a57b860a0a196ee59b863207896e23b58c4239d9cf274e8cae3aa881225c41e301f96e659ba17a57b86320b28a4e37d967228a860a0a1925249285e2355a01e80d869e5a591925e5826e95581e205485c91a7c28680d8a2a80789960b28da2494924a1bf898e37090d66648e9631496ba15e866f078826e2c445eb3148846065a471148c52201fa57a54c45db0c896e5148c07e5ba95ee58b966e5bb8a2218ca03a445976247d8d6a5b9432335a83210cac7c68d343232889f0d0c3ca4e7ff42db74e978a678407f0ca830e0c88df601f88f654485223688a16559899617682da47891da3a1a6f20c285ea55a8ed619b94fe94e84f67109c566169ad6160869e6ed8e62638466f0818a2a47891da18283de05aa27a99c9bda5548bf22bf83966dd9e4e85099e2073955917ac2da01f852254485da0c8830a047951e9bc88f63688a165598a2a26588ce47891da3a185ea53fa53a802a48655689ba19b88ca3018e465549fba62a8a3e55248cb70686de8fa84aa16b9fa61eb824119bc99617aa53a37d88ca19b49bb921955a28a91e2476a4ee794867e026825e886824220d88ae5548a1e77a8ff640199923c8a1a264948cb28a89963938e622739b9a88c8182050981a6ea466f26585ea94e8df61998fba664a44230e866e1a7985a61497a260b8e56153857e1609a8919bcd563938e628caa5f917ac11e37d8a2a18283de178a66a8248d820daa66e802a21a0e884cd0c8c07e544852255c951e17688f62888d6a63b42db148807e9bd951e3a1865217a88f654291e24768da254485da285a6aa559956a2658a2a0b694fe1368ee2199955a3ee8fbe6648f1e64989ba0c892e24a29c2671595523939fca35c42db28a8df6547950a9aa956a3838e86194a6f647891da47791d60ff860a30285e28249cee7098d5636084e65d492e20fb8aa62d39cea0b6911a3fe95b2263954a1b9a1e10b6d9260b6a44117ac8f6148807e55c8a2217a98ee35a9511148c30e14885da01f9511148c30e232807e55d83224b8852254488f65478da647891da285956637a8646325a4623768a4a19b869d376cd863608e4e81a8aa51a7ca2a26588ce047a4ee794809a09ba21a09087c6849466f28a89961918dea788816a0f79dde18282ce5d48bda29da4ee794809a4318296750a6c5148c07e54288f65478da6544866e13a956a1488a16559466f01f951e01f9512542861623d8da637a8a4a47891da28586665598fc22338a2a3fe852255a9ee2552866e9158bb6047a00a1829c427099dfe44f452328a91e24768ec289c8522932869e15f9da6845a4b63f7492b708854a6b548cb0c88dda0c388f624a807e47691e254492e25478da62859196559894625b896636b9dae043826e3d8a21a3e288ca004492b292807e23d830e47691e254492e255c950a5478a223698a16559892a13a84da55a94fe047a00a05a955243e955a44e954a65f913f584a4ad44ec98e7bb90d6402a41543ec8a298da10524ac61635a91da47791d61999e2e3ef898e5d8954a85195529738929376e3da01fc32a01f45e31828c0a774407f95e807d0b6cde20f5407f37690fa0b2a6ee17888f63688e860a1807e576a5e2456a14a0b68ee248095d628591f13b8c4da54042db23d964649f8a1647b972101fc8f60b2a6ee1788da20a1929a1998fba3ef99923c7a07626e89a60c88ee24bd92fe44f913a568920e28593464ce92c6147899628a82da097919201f50fb43e8dd9456c0360729be284f50fb0b2832223d8da20a190fa456920257592f628595da85291f358191ef047929d43ec8f60b283223688286) (ReplayFast.packedGroup 6 0x84d91da4f3417b0f180f1049c0f2001817a02f40f303ca15200140f365d80f204982be1bf9b0a0d59d2a1d680920b683fe4409aa10b6c2060b69d990d5c2be710800602f8ad20d583fe6a8a3ee999a60273281422e2805e30a809286443571bf9b0a0198b6241f850e74286721a4a3320d58aca74f838a72e834e3508b522fca2651a4c2063d08efe03980aa04b450f08183320b6cf423bf80010afc6fe0019c426c2806608d99e294f8ef23bd8f022ec8f3641182be74a8aba76683668de83fe4019aa10afdb0a9268f3a74283fe0cc41270499d1a65d9c4200180be480946a21ba4ba51e82be34a8c8684d82da4f342bf0499d1a65d920202f946a21b947a92e9c426c280f2081800633d9d3a0af9aa285aa1350afc0064039d0a4e783320afa0c1049c0f2049800504bc3b26dd412708199766c2900e08d9d0a67880a60499d2a84e90620ffa0c1049c0a64039d0a7109b0a3448f3a22d83fe10e87e20cc9bda3cc8132117a3b903cdc4265d800602f817e0ff80f21bf812674681924af883e21b92c24b386e22d8a679049db0a710874e74a8f6676640f3710997600180be03c9d1a06492024ae40f365d874e1dc9d29001c00603c823e74d9c427468cde02f83c634b9496049886251e40f3001807a02f817e05d814203c844d001dc4274d80be65d86920d7808e6f6917e2dc812e1439d1a337800674a8aae1c792922dec3a26dd400774d9c4202f99761a4835e6f6917e023812e1439d1a33782060ea9b7602a84564b8850a1bf8f823de8efa79f80e6001a3b5143c2062dc823667880a649a81321178f6a3c2819e0c7a34104bc0be05d812e04e99e208380a649a845e4af8f6a79f8f0a3de81a206787e220f82de74688be32ea39e143469365d9c4274d9b0a019841e46e8f423bf86920818b7a08192161bf80012dec23667880a6038469365d9d367109b0a10791ba3d190463d08efe2ea806605f844e05081760249d0a6ba9d1a1a49d3a2de9d2a336a13a3cfa53e6dd84be6784b7b341a58223199e21bfa53d1a4d97610791ba3d190463cc8bb22b095c66dd83b274aa13a484433b338a67d05edb0a710807a2e9883608f8692947817a6f69aa204b813a42099e274e845e33fa0c62318c2e8b286fe0ce469308f88362e983fe10e9bda4209d3a33fa1c623199e21bf874211781320cedd0a0ce86924a18f3227fa41e79f90520f68fb62de879d420d1e274a8aba47b86fe1d0a37a74290823cd833947bc4624789d2a33388ba93587e27429dca9198339478cd12956513b65d9d0a84e908b01a8ab694fa1ce8de507f2b49d1a2d88c2a8318b8674ea10e3349299418db0a2ae99760299c420199d0a84ea53e8308ef23c09aa22ec90460d9a37a401db7641c9d393cedb0a7108ad2344a49a30aa0c67428b8a74e8ace6f69aa23cea3350b6c2da6f642bf3cc800e10e9e7e0af9bd93d9caba0198f423d18efe411a53e8de99e24189d391dcdb0a2ae997671080662318cfe74e900e742a13a8de907e420908a2ec8f363bf833294f83fe6a899e298e95c66dd474f6c29c422b48d121d383fe478474f9269d0a2b38d1223186fe20d80662e9a3321a492863cc8f4227fa41e2ec9e7e3bf905294f8fb6678879e418877274e82be5719bda6dd84a284d40f374d9c421d39d1a337807a9719bda45f8b7203c86fe0f09d2a2ab929247b40f31d39d1a03c83c234b474f710807a74d823e9719bda45f8f661bf874e4a59d2a6788cda04c821647d4f6701e823e9719bda7109d3623188ba40199e20f0926a74a8f663d483a644e40f303c88725c252e37a29202742806a8c69ae94a6d5ba20f95bd4a5dd3674a8aae7108cda023813a08d817a10b9bda2dc92926dd84be74e8d1e8de8b0211888be41f87e28f452931158b062d190463db528b5719c52892527f0839765485dc427469202945521332fa37547dd1f61428f823de801a79f83da2978a622d151f711591ef0e99b75418ccfe87150070f0a28903cc0f221b932d384c3fe76640f34cd887a4ca40bf40180be04991ee40180be22c919e46980f22d8a19234a9ec22b9809249e8b7e1b986ea2a99e0e004a67230c843a92b853617240f347b90068d680bf47b919e52491a64019476384823e08c807a746a4aa03c91f65659d0a1c39d2a2b48cf678390626a180be999843a300853694351f77469d3634b879247d4e1351d91ee65d92027468e123449d2a84e900f2b9a0ad384d9767109d3638492124eb917e107835e6c24e1374d949240191ee51d99764809d1a22894aa1db9d2a347a13a1c68c3a82ba122812a2ca74f900e5368e1293e5213401947647b920274682366789c423419d3a11e93de0efa261480c71e1c49d2a47de4f674251ef40191f647b9d1a049920147bd1ee710520347d94d2710919e52491a64018cde33888423349d3674a94aa74e8ad22c5a30a8318bf2058a6722669f1147dd4d2710949240194762199d1a47bc23647b9ff64de91f300894d547bd4d2)) (q (ReplayFast.packedGroup 6 0x20ecdf67c642bf111813a82540bf5a5883a5ae401b00683a26c29d36710841e323801a02f82be14b80a202e99e265d820e3d040bf001807e6c29d36710841e0458ac23239d3a33180be5b883de57c847a67883260dc931a019823265d40bf74d9c4274e8cc66c2841e2b0800601f801a34783b665d806602f4d5b3e09e628cd4c8f00683a274d9bda001807e6c2841211381151c1cd3a93645070c49535084cb2e129906907bc1ee0849931009c026906401b00683ba006850674a9d367108cda001807e6dd9b0a10781161138d5a67882323da8d2e7fa8d1d006c50674a9d367108cda2ab800601f9b7665d83ca02a808e1c1842e401835e9a082061e3a67e67897f23479d3a4968bd65bd846e2db874e0069fd2913470774d9c42336800601f9bda45f845632345077109d361418cba3318cde74e9d1a0efa49a7428b16710800601f9b7674d9b0a1078076045844e438918e67845070ef9d366dd9c4214199e2001807e6c2841e045844e1c183c665d47072b0841e001807e01987060dc9d3a08984b27468d063d1450714183be6c2450711a800601f841e2b085063e08f7e7988f5241ba3320cc9fb265d9d0a8c7878e1d244931248b6e1d3507b11b90637b195c5411caae7fb8b7281f503f1a69e45401c14210b9e691b4c6d29864fe301f831226a9535084c21270b46d31b4820a6714f6b3c08bd60cb83265164f671bf88c53d1cb162039e193d0c0668f291b93cfd2f201f92a93ced3e201f95f13c0d2ce01f93191c1ccc61c14d5b11a9eb60d94acb2999d09120caca1204c8f7ad9e3505cc3fe05c4c570969f152f7c9d29674bd75b8807e5344bd357b807e4f74bcf0319f892eac7768cb4b7b2de9cfa1c799612dec70e1c499692ddc4ae323421308499c52d1dcaa6be854a6954b43293a4c12c3c42e8af4acb2b299c211599bd2b2c45e99041ef07b996608698dd2accb962cb96a524dd35a06392a91dcce0e2f4474f2c28c551c5c1f21c59ead002c21e002471703081f11c1d5c611b9eb51b4c21e98446931079d1d19cc22a744461b11ba36515ccf363df8216142450f2c08b0a6db446752b884a53443a71bf86b90e1c71a42243371c78aba766a2068de42db1bf871293d9cfd07bc22608399d5064c20607b417f2c2a45a8e3417b0d29e0d03cc20e14240bf0878371006c33632f8b022dba3669138f4e41b903e3568bcd001c17e00680f274680be71080066c2817a74a8ce206483fe6a890725fc87d684d9b766789d0a114870e8d4401b03c9d1a02f801a00182da0ee83fe74e9c421e398a262a9b0a6a887d674280762b3838674a870e1a386d28de43871f687ba16ba1360ed95aa13542db03c9d1a7109d3a33480be006800606482da74a83866f68b761f59d0a0e9870e2ad92926dd438703c9d3a06482da34a80be7469c4233484324ec42db0f08019064c0f274680be001878e6c2817a74a87d64819d0903cc0f202fc0be05fc3ba00640bf6c29c4205e80be34b9d367468cde107801a001878e0649b7605f99e208c82d90d5cb72115a11e3db42db08a92cd0afcb2e129839d064c3ae006417f337821a11aa322142907a8c7417b0f1801902fdd367109b0a1078ac200680061e387c674280760f19d2a33692761a58f462378eee411a31e2f78b423838d663649d3d006dc42001997600680be03c9d1a04dc2261f59d0a01a87120ef9d2a3388ab68758b79049c4ba60440f31f3800502fdd36006997602f83fe45f812674680f28af90721149b760ef9d2a78da34a7fb40f374e911203c412765d80061e387c674280f274ea2be41c84526dd8a660ef9d2903cdd0a2af9976001878e0ef9d2a84e9ece1b4921102fdd3671080f27468cde04980be4ec4127710997603c9d1a0899d36337800605a92ce02fc0be34b40f374d801a65d9c42001878e1f19d0a2af83be74a8cda84e8ab27b340bf0ef801b65d80060069c426c280661e387ce1f59d1a74282262b387124a1868e0ff9aa23f88f0294f80e667880aa98e9b75006c0061e39c4274d9b0a2b0841e65d806649d8f463bba18a74e8f363df8f422ea98a262a801a7468cde0899aea2f5850a7428b7211487d21ed9bda8af85ae05a9cf24b3846604b8d2d006c0061e39c4274d9b0a2b0841e65d806649d8f463bba18a74e8f363df8f422ea8f323c19e7e2ec989e62988361f19d0a1a39ece1bf87161c19d2a00680be60599e208380a649a9bda41ca2be6dd845212b9fb20e1850273c8b0e15c861a24d819e06a901604d87ed02fc0061e39c4274d9b0a2b0841e01992763d18eee8629d3a3d08baa1f19d0a7b39d2a2c5801a3bf844e43897ee678401b32e8d062f58b6e74e4007049817a00680f2001844696980bd049c0f20068006111823e05f401b710812674681926c280f2001a292678817a74a8aba33880be1bfa5a60ff843a6f6845e04c850a3e08f7a0069e7e5a08b4502fdc427469d2a33880f28a499e200180be9359d0a1c3946a51ea4ba34a8c86) (ReplayFast.packedGroup 6 0x1f819e7d382d61849f9d30adf4e1848c294dddeea58c52839789325488c8628bd46ab01f95ea01f966a50ba5f65ad467b26692aa2299e3e19e86aa4a09221377d3764b1410f0a1810e26595da377a1e14ddc07e4be8a164c0536b21b885648ca1465a8534f01f96262859665006c886006534721696bd1d9c3b21d9a2561d7809a809533b01783d29b05337072a5f14cbe41e77d99854caccbe71d52ff0faa1a54a8c8ce62c515b2629fd544dd15a44d488f192a65e223a451284c4ee4a846af32e8a1119ec67a1ab52ab8b592a9479c07e7c8467719d91e54bdc67689442bf08d82bd484caae4844e0b382956d2f3c4a22f3500f1f5900d4baca825d352e3601a27d3cbcf2e58a4ba329c8ba14b7ca6e9b745ff01285fd4b3c07e88746af1ab97954aac6ae8174283236828123cc98223c501b3829019053c95a0534a7b29e96914a8c196981529b2919f3a26b88a258281ce25389ca27ba69a2ed529721ea68949ecda643852773ce95fa57aa2a6579526b95e93dd494d1a601f9251496d66e01f9431485d38a01f9541481c31e4d544331f48e81067cdd67d3861210c8c2a0c99116517819e51452034d9805a517443310c931d47dc4c234851ef54c807e4de51e35c1807e53d517b01f831e4e2420308091c944fc312517513b0d3834a92f50ff2158c467d750e321e8b3e62650630c4953d40dd45e3e9d4d60c793813dad7de5154f53907885652c4e430739035285cda62854e13191a269376d4ee01f96fd35fd4b601f96c5356d6f601f94e5318d53e01f938530ae03e80e96752ddc4da7f14b67886a1052cbd22601f91792c2d52e01f93752b2d2de01f92a1298d52201f9369297d30601f92b9296ca7288d4a131a78c61052c14a128a33d231c2ce173419f5d8819d223d7f2880483b01f862a18793611eacbba3764527191a22d117cdd636890fe7bb443344f93210e3c62a4d6419f284a5b1061d3e653c8c5252c413703b935504bca1235989827ca4127019871e8f19d99006c86e4c24007710997608781267109976001807e006812e746819e74a8ce204d91e204d812e7469c420679d2a3389976001807e0e89b0a6a88f5104dc01a067812e7469c4274a8ce2001807e65d871e5a6875a2b981266dd83ca47d9d3a04d811606184326f6419f0ec801a2b4812e74681267109976001807e6dd91f674e8136045818610e9bd9061c0aa001807e0068456140838e3e08a5a798a3361119b0904bc126710800601f801a04b95a674e818674a8cce5b8931a0c4953607181ca0a1869e7b996f9061c12604b819e1288185067c12e0ea812600695a674e9c4265d800601f9bda6a8846235f850208d87ce0038f823be88c504bc12671099760069b7602a812e74a83ca2c1819e052a2de10c999e1e387c21148ac9067c00601f9bda115838e0ff813a08d9e6904bd9766dd80aa00697760499c42001807e04b9d3a2c2846e0e383fe0678b8a1f38c29067c3be6a8412f2df8b162038caa32890e208d9131049dc4265d800601f801a04b9d2a0499d1a338871e5b8969a1d687d649e96ae1b8a4e1049c12e74a9c4265d99e208380a6001807e006812674e8cce11e913a5b885122b987c23e08f7a7988f063849bda04c831206741271499976678801a4968b2e0068b7e710820e0299bda297845e2ba92161f88ca20498ca9149c12e74a9c4265d99e208380a6001807e0069b765dd846a99f833a2c18cce746838e74e83fe47ba0c504bd9e27109976001807e0068ad204b9d3a11e85260ea8a5e2e287aa7468cd21f995f25af83de33c8c291eac01a2978b8a2b487ce10e8c29149dc426789d3a11e801a2b4997608380a6001807e62a98a26dda36e4188b0a3d59d1a0e38efe3c283fe3da85262e29e2630a8a2e1ea8f4220e45270069bda04c87ce149412f223812d297db0a710820e001807e6f69aa2117a3421408a5e356488f2c5801a2df8ad27109976678820e02998aa6288b6619d8a620d2926a2a9a42a3908fa637b8a2e76f9f1a2238b763284a630069c42001807e6f6920611a838e298a3412d9dc422c5801a2b499764808b6549ac43a006525b129a135384ce1200651e398e91e20ff8f526c24e132e2a2de30a8e126c25217710800601f801a6f681320688f063de8502481e1526a8452706887e222d438f149838d480c6fe11a820e001807e006873e3da9d0a3bc8ef63bf806a2ec8fd63e19fb21408a5a0ff868e1e38e4147dc22611b906104ddc4200683fe5fca0c604d9aa1231c8c61bf873e742806a5fd51ef1e387c22b2506333490613dac6fe1cfa53e01a9d0931dc02e0228c752decb7a3da51e310ca639476c07e51e519f136a0c102fc0be218883e5a341272cb834632781253d1cf4646750e332784c2604508b5bc807e538508308ca15d2ddcc9e00d834a2dd507f5b9807e5354f6b74399661c69cf53d4caba01983713d1c07e492467719d867a572483b2e288393d0c5ae1354c8f3018c0a4404ac30509f01))))) (q (q (ReplayFast.packedGroup 5 0x28aa456011899a147868e19b810e09b92f24c79e527768da2355930e20fa195067ce8601f819e499920a456925d006c32601588ce07f82ca3a182862938a0a01f87661148a8e37d8a2a59c869e1e38ed61df931a4c7801a310898a368943218483020c39d7620188bd1dfca2a91588ce048a00a3cb469f01f8e8644d8ed61a7930a48990251a7c2ca2938df659c8e8601f908678f92a21de877e91ea18232b869e04583fa6cd9c061009c9d2a3c766114805607f8e8601f819e4998ed22a38a9a44c9256329a5e24da86ae75d923222aa2e6489476701581fe2668e86282807e147927228aa456011866e1e3868e09b9fb679493024c7931a3558daa006a1951a3c51e0b282865ff81de4bc466f011851e40992f24c293527fd451f95e91f9015c32607f8e8601f868e00c805644c82767ed41ff0c98e860a1807e07f87665d7a5e244d913249c868e80d807e97882ca44c851e28a89960a1a01e19b47670a18a0a01f80361d98df6377803201592324878a3a212a2fa8ad91fa413818a9a84ddf1d98df600d82ca3a18a4e282807e1a39672409931e1da93064c38da28bea48a41392f24028fa27fd47673a1807e0679232487926621286ca7d3a2b695e8dd6184818a81391f907fc07e07fa5e24c1931a4be93011aaced675d41ff3a18286282807e00d837e1d98df607f80320159232487925628ea2fa8ad86ae4c4904d07fc6aa1d9807e0df8e8637d899623380360a18a4e3b5902607f93064c688c24c7a58a959476701f837e3a18286282819e48c921e49592668be957e41346ab3a1807e1a3923248f92568b8a2a51a3d2721aaa5e21a346ab01f8dde4c7468f443899a1bf8a0a01f9f4e95e9fb604886121aa825e25e876640b8ed61a78cae66c80023bd8fd649d8daa8588e964459df223a99862b1806a76ca4e21a3527701f9676968961d1d9ca4e0a181220b2a14a95e9fb626687668ad818a01f816a43e8ed61a78cae49d9b8a6339bee78a9c061159c9d443ca0a01fa2b67d3a57a06286121aa93764d3910e5888a1659754330068c42858537759d96c25a7a30e57d52fb01f8a0a7b6904e402999282090ae4c3975e3cf52730c9819f01f819e4be92724c8d0264c952fb95e819e01f9136409931e4c8898a7f592f9409c2ca0a19745067e57a01f819e30ad7025b7967e2859639067c07e067807e1aa8c2a3769636285967930ac07e30a911677c9762375807e25e90264dd419f978932201fa5e24c792c6) (ReplayFast.packedGroup 2 0x1f80560c982867b99281015c32600d8056006828601f9ee649b9321015d0ce006807e30a40470c98ed6006807e5be93264a0a2b695e96ca32b86ae215823675d401b0c9801a01581fe282807e06780460c3878e1df851e972930d147e5f64c0430f0c3877e4c2430f4aaa27644c4047)) (ReplayFast.packedGroup 0 0xc3e1361f741ff2189899067c87a50f405728b86d9006c01a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35452362761),(1,17624447651900),(2,7329706382746129),(4,13353362459780),(5,8882986581084332),(6,41730589),(7,8599298715445768),(8,38072863),(9,45162631),(13,105667),(16,8329037638173),(17,17487001076253),(21,1197068967218921337354402),(22,61983),(27,55399466),(28,15971291318920),(31,33309),(44,8811237387873924),(47,14183077026368),(58,22343495977988),(59,16808968735),(60,5480321169996389897),(67,8494097942265489),(68,31182103173),(69,45121580),(73,1894364806262034950),(75,8744182524476),(77,3104044280612935708),(82,14179207298191),(83,4511353887800238223),(84,27702433451),(92,19363596333),(94,17279518606507),(95,2021525393109437961),(97,8951010108169756),(99,7259942007349775),(100,6132957650160657),(102,20080730589705),(103,3887010409665836401225),(116,3843904698398354063),(117,3735817413582200452),(118,3735818307338051204),(119,3500961729890296964),(120,34116499485),(122,14321487273631),(123,7331287750703121),(126,14179607584911),(127,2183901135422659145),(128,21918958144),(132,17487022085799),(145,16315023723145),(148,64317079),(150,23931201683),(159,572477843670759477362193),(160,4439649723681968275),(171,3844293032158504074),(172,17555867409094),(175,16314610818692),(176,8493684685880977),(177,27824827531),(182,1116631217201213914511369),(184,2292092596138565149),(186,2183725488440119856),(189,21381065870),(190,25543128214),(191,25543128206),(192,25543126158),(193,13078081645710),(194,81040),(195,3970500136136694955),(198,21237891614),(200,2292234980609255965),(202,16797136167629),(204,39209687077),(205,2003298166487665161),(206,1894366182268215311),(207,21043474359829),(213,529912234625731878999591),(214,64344787),(215,53565093),(216,64342227),(217,20217631886863),(219,1967268544432590345),(220,1034821363151666421764),(221,30646815364),(223,8458432382542400),(224,1107159247668909791855770),(225,3912690120793609),(226,32936921749),(227,3140073207554137116),(231,30915776134),(233,15695472822345),(244,7085755747341444),(245,1145755686969908156450),(246,10492233332577802),(252,2309344500498018405508),(254,16103756617354),(268,4511425016630696090),(272,31859231381),(279,2292234984643134005),(281,8458420567183900),(285,6561611423455139883),(287,3392692600430419495),(288,6626366581143599),(290,8812409389685402),(291,6022801863478645295),(292,2273762504370560518),(303,32132910735),(321,8455122036490269),(323,8175715895529020),(328,1144938178544641066222746),(329,17547403285658),(330,9058839049895598),(331,62738063),(332,7335878509758284834),(334,63530642),(337,8597929985124405),(346,1163919770885736698555527),(348,10316724192172047),(350,8918235369273498),(363,7826077127376555),(366,25550742698),(367,529828845200978394488836),(374,26267918560815),(376,17418840029357),(378,2291985805800398353),(383,4511953607512119443),(390,20218437193222),(412,4258729331405120017),(413,3754289208930147460),(414,4349295636204831888),(417,17551303466641),(418,72387552950988692995958288946182),(420,2180901762968771123749),(421,5782654703653),(424,11971012995617333),(426,8953355183381584),(427,8951010106334784),(429,14595962014340),(430,15695473642116),(431,15696547383940),(432,151333),(435,9024753373896354),(436,12938356226065),(437,4476743353395732),(439,16243074091053),(446,8811376986659482),(448,4620003849157274192),(449,33887742629),(453,1163753641891088125992586),(456,572496741619840273648708),(457,8812479994763946),(458,5912387943879447048),(460,2273281190502578358934),(461,31325523604),(466,31326309001),(467,2273762503969754630),(470,15970888681608),(476,6566150414828881964),(480,8812479994764970),(482,16108059989642),(488,3510866560342452902468),(489,66185959),(490,13378805574179388),(492,17349582624453),(506,8811239547181722),(507,11759150178276422),(508,34279874207),(509,11759150178276366),(510,4581719879298603036),(511,11759150042745870),(514,2272956331818946997391),(516,4511425705306069136),(517,4006951489757084331),(519,16450709168271),(520,16383207118022),(521,14321487285390),(522,16383207117966),(523,16593392081550),(524,16383071587470),(526,21239726655),(546,17209454072986),(547,34274891935),(561,17205417301139),(562,41467968),(564,16317849118379),(569,23380216818244),(570,11969020535539732),(571,15147331836069),(572,4265429347363348),(573,29583825061),(579,32935873173),(580,17350254514888),(581,15147331848340),(582,34021157524),(583,17418832677012),(585,4475091667943983),(586,9019453347225621),(589,3717099050713495567),(600,8636141513575573),(607,23380213668425),(618,41759886),(619,16589228957329),(620,28963816403544),(622,55666325),(623,2201175560589974042),(627,1182624552886484941218436),(644,5444329621082100753),(645,8326479637021),(648,53551149),(653,24202299093072),(654,4510437442844173444),(655,20036260909),(656,25854785908277),(661,26737793322511),(662,32273978056),(663,26881331216),(664,26885001246),(665,3699591022661129),(666,17626478009534),(670,8493544696790673),(674,13449174318350895),(677,8881051532558366),(679,3897947000168064145),(680,8918858810620077),(684,17486879217319),(688,14041903603849),(690,21244165136),(706,28495620126),(707,32123737765),(708,8315216174537236),(711,8213862748890262),(712,16316365896341),(715,53560908),(716,8142874722520726),(717,2001219397878025220),(720,1163698193149439382459524),(721,1921854364693687203893),(725,4367979984651125922),(729,1921962346151999513220),(733,13480089613262381),(734,4186672297880359484),(742,17271987721866),(744,1182846419240939062399146),(746,14321488055943),(748,199463),(749,4511425704498387076),(755,14179207291023),(756,45662254),(757,62972000),(758,64317074),(759,16245767637147),(764,4566173758381447842),(768,4367980190405057186),(773,4566454682265155757),(774,4367838968524921506),(776,8882986311865036),(779,17349582624940),(781,23130361487),(789,1792546448555494413449),(790,12885191690591278),(791,12886153900104750),(792,33864349726),(796,8988677405264034),(797,8601642179037749),(802,4602202692574348450),(803,17418436302468),(805,66965167),(811,17487022103726),(812,8495681052187332),(825,6633563740605292617),(828,16383207119502),(830,17693851638444),(849,146062607159184021505996707411094),(851,15145443868306),(852,17212950832818),(854,33885845616),(855,300386090746824129934284834),(860,19478363676),(863,33876932686),(868,66185940),(870,6020790444393520654),(879,50497644648),(881,4265431901956637),(883,16383072353937),(886,66123896),(894,17556413734078),(895,29032786065),(897,32122948239),(898,16593130987181),(900,34426691247),(902,34426708655),(903,26130208839740),(906,4530145099213014178),(912,9024750554275473),(924,17626207213756),(928,4511425704496552090),(930,4476813820862029),(931,8744182524478),(932,26267917802558),(933,26267916753982),(938,41467932),(939,2365785406739429278865),(940,17626477227198),(941,17557486934716),(942,17556547165374),(943,17557085609150),(945,34560669809),(951,8882779749193841),(952,1173496731745173659181),(953,8670640303840903),(954,34290130110),(955,208749),(958,203529),(959,207625),(960,32250060816),(961,199439),(962,207631),(963,217873),(964,201493),(965,2001853407536357385),(966,16383072362129),(967,4584115650305515036),(968,3826243861036153884),(969,8918235100058308),(970,3718009644050841617),(973,201509),(974,32257925166),(975,23391656976),(976,1125974782085452413095054),(977,83552),(978,10384339718376452),(980,6348324517517240860),(982,5318266220830557223),(983,33887193749),(984,63530645),(985,16520779472969),(986,10874486308892),(987,7317582353863300647),(988,211759),(989,217903),(994,4619862287038059068),(995,3736558744915471),(996,4511425704489986704),(997,213813),(998,211767),(999,215863),(1001,21237891612),(1002,23130349700),(1004,199487),(1005,213837),(1007,7252385012392463),(1010,222017),(1011,4566174034208326818),(1012,17551302418065),(1013,201541),(1014,1145719587595170646532),(1015,27425581706),(1016,8454851189064221),(1017,27425327760),(1018,4619015648569483821),(1019,620166903853462719644654242),(1020,217929),(1021,10387092936349712),(1022,215929),(1023,4566455509313231514),(1024,7659925611664938052),(1025,44911248),(1026,211791),(1027,62230725),(1029,217935),(1030,4241209726852490394),(1032,196437),(1033,14663329332881),(1036,3842318019612175),(1037,41480220),(1038,7588219999861902358),(1039,8460291865418437),(1040,199535),(1041,529912288000423666404873),(1042,208751),(1047,220001),(1048,8877336112168989),(1050,8953355323399339),(1051,201581),(1052,32123213479),(1053,2291988142534986814),(1054,2021522502997254153),(1055,61536),(1056,27694538377),(1057,28642218644),(1058,62976112),(1059,1792762621681473227908),(1060,199475),(1061,1016519721563463126084),(1062,8599498025885717),(1063,8882917590803148),(1064,16455825729186),(1065,8670640303837831),(1066,108211),(1067,26267915415087),(1068,14252498304657),(1072,217969),(1073,34116501023),(1075,130719),(1076,4403550420481710280),(1079,11759150178277958),(1080,4265433113081929),(1084,8139017555611783),(1085,1118121352194846396996),(1086,16588416830609),(1087,2039292883487186991),(1088,27425592964),(1089,9023973933206037),(1090,25854794574389),(1092,51730597),(1097,3717134510257938052),(1102,66930335),(1103,16131588127),(1111,83508),(1113,34290130095),(1115,4263986234944020),(1118,17475986571841),(1119,9023442328778797),(1123,1154648567740374532),(1124,52767892),(1125,34291707055),(1127,340647972100329569260038),(1132,27017160837),(1134,20080728492553),(1136,4620282295089391124),(1141,14390073040969),(1142,16519547359297),(1143,3826099264385464336),(1144,34157427836),(1145,23110648381),(1146,49903779),(1147,41467934),(1148,19486752284),(1149,4349789523484171919),(1151,11971292707461705),(1152,41451548),(1153,6062582712784924),(1155,13449173369913903),(1156,24753938420296),(1157,34132786206),(1158,4620604877240113352),(1160,24206058494537),(1162,9023988832691733),(1166,7984500742729),(1168,4313724856513952435),(1169,1740917384944139152167441),(1171,41756302),(1172,99936),(1174,49206),(1178,21365808156),(1182,4265087366894135),(1183,5480325431006600713),(1185,5232362018853),(1186,2021525393110224393),(1187,26197900828),(1188,529884618552541965211175),(1189,2183725213562212919),(1190,16589222926481),(1191,1968078747356604469382),(1193,11839102812716),(1201,28491950096),(1203,10877170663489),(1207,1196994908828661816312965),(1208,4294265693671334532),(1209,2183901960995908164),(1210,158760206584344900805058055719586),(1211,6131993410829840),(1213,3754291133480246404),(1215,6697973218616459),(1226,4294752974609358896),(1227,7984500744212),(1229,14251951205521),(1230,249295796524263914777451499652),(1232,2292093694842789393),(1233,4330711332547756049),(1252,8918854247750298),(1253,5250802366068821),(1254,11583989342064728),(1262,33868019756),(1291,28479629388),(1293,62971958),(1295,3887010409665836392521),(1296,34123083292),(1315,28507678796),(1342,999324969070500556299608143),(1374,2183901962205182025),(1376,17349171300977),(1378,195425),(1379,17693038444175),(1380,23123271300),(1382,16386972555951),(1383,52766855),(1386,45162121),(1387,8530729728574626),(1388,25855600683096),(1389,1211282129203047132136610),(1393,20218437193225),(1395,2291246933987323439),(1398,21380014731),(1407,32267872285),(1408,9023792384938641),(1410,16589230005905),(1411,27955369608),(1413,28635116691),(1428,2292126543291644975),(1436,8918855859934362),(1441,586208347920316431466054810),(1460,16521157978141),(1461,28485658653),(1462,34021153453),(1476,4602273061310914210),(1477,7226149638316678),(1481,4258588602668228740),(1482,1755652461492973095444),(1483,11971017158466116),(1484,6633281642983350319),(1486,8495820102015661),(1487,22962928652814),(1490,4565961481497959082),(1494,4403831274281687125),(1495,54353567),(1496,213885),(1500,4403371605406804516),(1501,31869717640),(1514,4402949392941738532),(1516,15349720893485),(1517,7860433902936109),(1523,4401779703401171477),(1524,17213078742155),(1528,21223467038),(1529,1173569882257803485246),(1530,41452084),(1532,32123213455),(1534,17333967928861),(1536,10873808912413),(1560,8600336512665653),(1561,4403832096503683125),(1566,17622165964845),(1584,13765127213120),(1585,4258729339739217965),(1592,9023423505520165),(1595,2292234641039718455),(1605,3876132708717076),(1613,12963875762264144),(1620,27421125264),(1630,16039743163012),(1632,6633563740602405424),(1633,23380216818196),(1635,17626206411452),(1636,211839),(1637,16040145816196),(1639,16309915047562),(1641,4295746318271565832),(1661,7261737451814929),(1662,21380013195),(1666,11841130012809),(1675,64313509),(1678,17480428366990),(1682,31328409797),(1686,8460567284127789),(1697,4294759441364491396),(1698,8315766739854381),(1699,4186667133836746769),(1700,8316591373581357),(1702,7331291516149805),(1703,8174478674655789),(1704,17617463625773),(1705,4294053211561024042),(1706,8601227446249517),(1710,34013010085),(1718,5840189130777301508),(1743,23529862289),(1758,9020278815875631),(1764,55650955),(1766,9023439075826219),(1771,4367980190407951522),(1774,2180469070110274905133),(1775,28096681609),(1781,29495847596109),(1783,45164176),(1787,17414267180191),(1790,8601227433630245),(1799,27430049429),(1837,16040144767620),(1838,9020142450190389),(1868,4403829689430366253),(1872,13836142322311),(1880,4295746327935242320),(1881,17623379141231),(1894,20080191621641),(1895,27419549834),(1896,20079520532996),(1898,17209723298955),(1899,29030426769),(1901,49888918),(1902,4566173758384342178),(1904,11761417921008710),(1905,25543124622),(1907,8988677133917858),(1908,17418838718652),(1909,34426707134),(1912,16383070510219),(1913,7226353900347412),(1914,11687544483519044),(1915,4439367835581750919),(1916,213845),(1918,7507628377325201),(1919,34558828735),(1921,6838846670838916),(1922,1135576492943257451977882),(1923,17279518606498),(1924,2125489690048142591130),(1925,23110899743),(1926,8460704180427947),(1927,16524806543015),(1928,17557470404269),(1930,27291900075),(1931,1118120787386374843952),(1932,8986198528588988),(1933,20217631100425),(1934,2180902467831573027401),(1935,32805067465),(1936,32943220915),(1937,16524007542981),(1938,16868546826952),(1939,3591766132924431),(1940,16797136956052),(1941,8670639482543751),(1942,14252096437905),(1943,34290130079),(1944,203557),(1945,2237733707352918537),(1946,23128776842),(1947,31193141958),(1948,31854512772),(1949,34289608370),(1950,8989294401258658),(1952,28506688165),(1953,34556993215),(1954,27432946341),(1955,201515),(1956,17693852422845),(1957,9023992086743093),(1958,4439367835572841607),(1959,15696548432516),(1960,23932512403),(1961,59857061),(1964,1034856863976946147334),(1966,8354875116201114),(1967,16524544678060),(1968,62236869),(1970,59853357),(1971,22279223282185),(1972,41451572),(1973,14252499091089),(1974,24204447889481),(1975,13237654829449801),(1977,66928278),(1980,13483184410630726),(1981,8989020060222626),(1982,7444104398663094806),(1983,4476745910108752),(1985,2291987043023354927),(1986,17487022115502),(1989,6836920374334601),(1990,2310066204542032763051),(1991,32805067412),(1993,29712021682),(1995,620167088555655035264271522),(1996,7469957601329181),(1999,4265429349732917),(2000,6857161245828874797),(2001,8918858820065980),(2002,9024618898758332),(2003,97439),(2004,9024618900871373),(2005,9024618900873933),(2006,17557486927023),(2008,1173551973891829162031),(2009,23123268745),(2010,8953355324478158),(2011,52242568),(2012,34560660169),(2013,14321084356753),(2014,34291966639),(2015,8458418553920064),(2016,16593392058001),(2017,14539887831195150),(2019,25871438360631),(2020,14588012691487),(2021,81471),(2022,9024618894555245),(2024,25854790905911),(2026,11760318273576465),(2027,6677217972756),(2029,27019520145),(2030,16588827089041),(2031,17418838702235),(2032,8918925657080994),(2035,67216946),(2036,4477021460677180),(2037,4477021453314589),(2038,4602480793038438042),(2039,25854794051639),(2040,4263986241497620),(2041,3500504125148569220),(2044,4477021453319221),(2045,45956750),(2046,45956753),(2048,5984586550283639364),(2049,8177645567419016),(2050,55912072),(2051,32939009701),(2052,49888922),(2053,20080191621636),(2054,11758256690334734),(2055,29583813765),(2056,11759150178275854),(2057,55388804),(2058,7225763700745),(2059,16863704746628),(2060,6633704478085505041),(2061,41757838),(2063,26267918594622),(2064,6836922120737924),(2065,4263986241247817),(2066,22967089928777),(2068,5768590861613169724),(2069,27425578628),(2070,8986266978311822),(2072,14595962014345),(2075,17626456741535),(2076,2310156276534588028047),(2077,26267917808190),(2081,8319690472528580),(2082,4406377430949941),(2083,23124582538),(2084,8918858414271164),(2086,612804715951486085588665498),(2087,34426711230),(2088,4620674553679009439),(2089,7516410210944065613),(2090,14041896525444),(2091,30655221957),(2092,4406374607908405),(2093,8206289616549968),(2094,4566244398649936060),(2095,25869827763288),(2098,31452649643),(2099,28507685469),(2100,28507738309),(2101,11759152459979334),(2102,181071),(2103,28507736741),(2104,2291985805803291183),(2105,3500820990655270020),(2106,2292093695651249166),(2107,2309343970943583196292),(2108,64825480),(2109,8460704180426383),(2110,13449173378825263),(2112,9023586195264049),(2113,3753832568408580750),(2114,56699015),(2115,16383207118025),(2116,33887742697),(2117,9024617691323025),(2118,17418428455620),(2121,4511425704498387093),(2122,28476211231),(2123,4367592538999445154),(2124,15146926837897),(2125,62217387),(2129,14664815953041),(2130,21381063303),(2131,14246312750225),(2132,121509),(2133,1173569424516829970999),(2134,9024614865926309),(2136,1173497824663765557310),(2137,2292093078384443951),(2138,14321480180360),(2139,9023792378650287),(2140,3948291784199695),(2141,8918232810738852),(2143,32928516740),(2144,32928516757),(2145,64343764),(2147,17411307295898),(2148,32399263889),(2149,4265433515735120),(2150,4620285322802012213),(2151,16731107334316),(2156,17411578356890),(2157,13081980264109),(2158,8989433314506925),(2159,11759150178277902),(2160,27418236041),(2161,8460701361315983),(2162,8811378326978195),(2164,12706508276239364),(2165,1034912703361480397316),(2166,9024618890623149),(2167,1155105406568379756604),(2168,16590437715089),(2169,10915891057026070),(2170,49888915),(2171,4476745906694676),(2172,64345812),(2173,14321487258247),(2174,15971560821393),(2175,15969947823752),(2176,49888910),(2179,28494867076),(2180,4295746193206367394),(2181,14179603914374),(2184,6838846670840452),(2185,13080233319559),(2186,6633563740596101137),(2188,29584632453),(2190,4620179769151018634),(2191,16799419706004),(2192,8606205913668),(2193,16314218419850),(2194,6597218146253824551),(2195,7226151118906502),(2197,4006810747964042374),(2198,513559201978573884751362062),(2199,1206430130156523468956296),(2200,16243075406500),(2201,17350254516940),(2203,17624593178799),(2208,4620002472362014765),(2209,60901000),(2211,7226149640675974),(2212,53550729),(2213,27432132751),(2214,24202298038857),(2215,24204447887437),(2216,24202298040397),(2217,4476193597595150),(2220,55650962),(2221,81550),(2222,4265433519931981),(2223,32123738283),(2224,8175716446294061),(2225,27419025546),(2227,16524007557193),(2228,17416687291012),(2230,26267918565943),(2232,81423),(2234,28103221386),(2235,8495820645179025),(2236,24206058500176),(2237,24206058496073),(2238,24202299088457),(2239,31192879761),(2240,16592185695949),(2241,16592452820682),(2244,13449173906783279),(2245,1182384384254850135297156),(2248,2021204812185214991),(2249,2021310365301481487),(2252,20079520533001),(2254,16103487917711),(2257,7258857692533897),(2259,32806906564),(2261,156425),(2262,17624594485905),(2263,8882917590800497),(2264,34124365855),(2266,32140284639),(2267,39489129999),(2268,27416659985),(2271,25854794056247),(2272,67494111),(2273,2309813579994122501775),(2274,21223455761),(2276,16122920477),(2277,15350128272557),(2278,37782047),(2280,25855600667189),(2281,16520780027977),(2282,27421122692),(2283,6885976769963000375),(2284,11978412153885),(2287,2236405611060827610786),(2291,29979927719),(2293,11828485701148),(2295,17623919970349),(2296,17622161246253),(2297,16593399685287),(2298,16247776430125),(2299,53565603),(2300,23395376777),(2301,58534024),(2302,6978551751970951),(2303,15347968708743),(2304,8318859116306477),(2305,4476742682307092),(2307,31868156078),(2308,54889103),(2311,47270111824),(2312,2365785796453772675276),(2313,4457310005081757322),(2315,4476744296085584),(2316,8988608013636778),(2317,16313948112969),(2318,4265295674120759),(2319,32946901716),(2320,26267917540414),(2321,11759152459977801),(2322,11687544348774980),(2324,34274890911),(2327,34290362002),(2330,45956758),(2331,16451657373322),(2333,2291987043023356463),(2334,34426165933),(2335,2292234982623837237),(2336,4402422312391178288),(2338,2291987044768715311),(2339,13628773830791),(2340,4258307126458343469),(2341,55388296),(2342,61186757),(2344,6020791612624900655),(2345,42810433),(2347,6837678436328070),(2348,28362481289),(2351,34272269471),(2353,6849877810357762101),(2356,108181),(2359,1173624206928308641854),(2361,4620003849169051693),(2363,17418833472196),(2364,32399237701),(2365,31326310597),(2368,8388202044415633),(2369,26745981390345),(2370,16383071558791),(2372,8353980148448957),(2374,16934842764437),(2375,14041903603844),(2376,31854774916),(2377,14539888238304782),(2378,24202298039885),(2379,8177645701632135),(2380,11971292036370964),(2381,17349986081484),(2383,9293628614382084),(2384,27419549839),(2385,32939022533),(2386,16592452820685),(2387,8390129952855210),(2388,66185963),(2389,64317077),(2391,8918239537109649),(2392,26267914632247),(2393,4619863102673166409),(2394,16378768204423),(2395,4620000814746067501),(2396,34157489909),(2397,11978433175174),(2398,89759),(2399,9022547631876149),(2402,2217814681019461767318),(2403,7297069754424454),(2404,34271477393),(2406,1569562788739218667510346),(2410,596053197844499685464101),(2411,15966449766535),(2413,16524545215688),(2414,3392697615340816904),(2415,4620639369306889264),(2416,4618383303241661493),(2418,63282889),(2420,24205521631312),(2422,55650951),(2423,1607748180564536662731284),(2424,54345361),(2426,11971289486223892),(2427,1182643179879890703420548),(2429,4475091667938863),(2432,53565575),(2434,8882986310260899),(2437,9023439911279140),(2440,9023439880082469),(2441,13237930103434805),(2442,35461046793),(2446,16309646347919),(2447,29583837332),(2449,13237654154154551),(2450,1192346509959135426065551),(2451,27425592969),(2452,4265430962446389),(2455,66968735),(2456,67239583),(2457,53565587),(2460,17626206939836),(2461,17624594501328),(2465,34156178150),(2466,4264468891607095),(2467,28507723925),(2469,4348799542368738442),(2473,9023511049357357),(2474,4476189296061999),(2475,17626207196860),(2476,27296102578),(2477,16655661743758),(2478,66928270),(2479,16731107859630),(2482,13449173781479983),(2483,29703875726),(2490,28104808592)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31802,get4 s31802 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31802 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e48a2676a55bb187a1e556dd5ba56d95360068bd556ec07e56dd5b653a90ce4df54d301f94d156dce863b554af36a807e483a5e252b55af67e805d534c32e53455a701b95a610184025eb55a7609840e5e7436f6d8995e7399cea0db9ced568d5a65689c81569c4061089bf5568c4166e9559705994fd561dd126be841e70b403700d9fe548fc03648f527300d927155fc03683b4fef00d8fed4c8c0364c8452300d8521076c036076557700da24d015c03601541d700d81d54cec0364ce502700d90252d9c0362d9417b00d8179273c0362734b4300d8b414a7c0364a7557300d968555bc03684152eb00d92e94b8c0364b84a9f00d8a9d3abc0363ab556b00da3bd4b7c0364b741d300d81d128ec03628e4c1b00d8c19559c0368a3556300d9bad077c036077555700d9df9300c03630042c300d82c13f3c0363f3551f00da04102cc03602c46cf00d86cd0fcc0360fc551700d9f2d544c03656d4b5700d8b550e0c0360e042af00d82ad542c03692b4e2b00d8e29540c036826401300d801153fc03688854ef00d9e0552dc03656b4c8b00d8c89528c0367f0549700d9f1550cc0367bd540f00d9e794efc0367834d4700d8d45423c03642353bb00d9e114edc03676e4bf300d8bf12a9c0362a9405f00d805d44ed71e44e94a14ecd17253553af29fa60940bc03640b46934eb9afe1a49c314ebd3ae106842672053af6ca84226b153ab10198f54e9c0365c553a31059b9d4e7c4161089ba14e3db066cb84226b44c5700d829e31553773958ed117cc5f217594614d5d7fa3184bcb3188bca46fd52601f936d0dfc37e5a596ba21396e146bc31e2c2516b87a853a92f509b60c909a5de51637029a1a2389be9457d69601f9475455e1ea15f9ea1451c09627482ce23b827544ec01a0c49555302cc0a0454b772dd82033d1820244ac01a45a42032dd82023d1445f281898a1174b772dd915e3d1807e0d2834e46d912a4d591bd44ac5de281807e45898ee35a91ad2ddd37601f8f460d2834e46b91460cb912a978918644e91be36882ca95e9f4e863915618485d2182920e2dd81154ddc31e3d1536b01f91454d7c34a0d3935792fa4a54c7c07e46b522b85d8115470c07e46f46df48a91c1113c44e1b752f35b681154a3d26259351fb36a91f9498d40e00695160c4940d494c0360d2a0e547fc07e47f962d123d3c201f95d1044c03645791a649493f24f094124fd831e2628da64d78286576929e50189fe498a68a28d904e4029992044928e503a5e222c88ae50093fa12393fd4a3d3f6504831e4d7a6ca4339225044c0362ce83ca4fd915e090811285481ca888940248392264a3940e13a92f27a19c7d4a3cec234b526320d82420729402215884a20f940e4fe93fe05a90f9494c07e47fc01a7b451d3474807e7b451d34c7935d469d1a658b46df1b78115469c07e502517317b81e1408d02247f514b189a03d00dd14a01f9262452807e00d91d1452c036452928e469512f189a07500dd25200d801a45c832e978912d474c05a47453532c49a8a1549aa94a9d9461c69c61481c9868a6517f1099ad5454dab26b4855267c514f4d4917e6ed8416725510310b843e16e47fb10e910104dc2e6793411704d807e045413704d93568f5811504ddf964eb93b6045813648181364ee8df61fe9e164d5937619282ca4ec9f5a3b0938e7f69c5681b9b7904dc11645393be4338135453c1164a99152453831e4d5a57a409938e50c93694ddd2a6215886e21e93a64e89ed64e747fb04587fa4ef831e43393551fec7fa045520752592a51fed2064dd87fa4ea94891fece861fe92a5525c7fa481548b281a4dd50cc6263a353ab26293b54a9d3ae4a981154ddcda24ed536b045807e4ea52a34a892a94d4d17e10184226ff534f2f58bc24cc534b8a0934a6cc84166ab534b10384266ff53335aa807e524525701f9489305ca2a30551ab495807e46a532b21788525a653230d2a12d4c7c31e4fd531354e93078e4945d4c0dd667279d8a3389d754bfc43683252fb4bc9c6e7208cc272152f34bc8cd63329c8d4bcd32a71c52ab7588cd23379d7d4a8ccce3389d694a0c01a078463b4f2946618e936535ec9361344d673598d7a504527722b8d2e2d69ea549cc8ce289816697b4fab3ea86dd449c8ae5ce43eb18e93dd0c8c5f60c842d30b483ea8634ce7289a34d24dc1ce449419721e8ce5063c93606381964dc4fef28a8fed48fc9e62768b1e7f05227506801a596521f4af801a4cc520b4b4801a4d251fb18c85e93a2ce8a558515b3359c310c3e6b20c385b91b6c10a94b45231b69e0e004805e1708536148513735ea53144cc87e8bd510f17481e140bce0200485c53e8ca028654f2f653821663a4ddf27fa195352ca069a24c2b28aa1312a3c82620a86ee41a48132658a2a204477f4f78c42534476750594123a394191b6c2d201292fd1a7cd4a3d8468f2629ff1147c5f60784053014803a00a804a147466f6bc854a729451f47aa315) (ReplayFast.packedGroup 6 0x14e55bf094859215f82f9441dad64419a35557c2624e0555b031a255553c12e5539fcd554dad6728854e708554f5f5854e634554b219969553ec07e50b96cd53dd7da1a598b54d1d8725f6854e635492b24a9a351b7c6de6bb934673854d35349b121549add534c5621529cbd4f7da3e67f854e69853777529b161589a654c6d31a6c89ae21549a014c6d31a733854a69a534f6c99a6e1529cd14d1c562693531b153856269053074c1931621d8bd54c1c87221b93194bed2264d193194aad44e1359371459d43245950b332e886e215925642c522748996ba2179315489c886215930d47cc37e01f96e942cdf7e21596a13f8d53254a885654d4ee30df84d63b88bd6553884a5574ee33f88ee221395493f8c87a21595453b8d55a13596b93a4d55213596a9373d51a4d98a1654e4c4313580224c14c3f4d393e22f091aa2a3a09e1618fe24df8b8f13594592a3d08a01695b52a2dbc21539c091bbcd0e4dd460709b805d180db8e6a0854e6d744d70c7807e47ca399123c4ce16084d504bd1a604b848e180801a4fd448f0b791d104bc12e01f941104bd1d201f848e5058b7617490ce489832e04b92ae4099405123c6060a1807e0cb92ae1bb922636885d297894021829db695e86123b8848d1bbd0ce181c31e180d7e25434307181807e18041eb2ba8c25011d01a59a40170a380160118896072877642ca1f625a86ee07a8ca62e3a6ce53440470a3801695e8cad005d2aa0a391aa005807e01196ee0c1910e3109d3a17e81690c1cc3a30f8dce5ae40170a391aa0058c3a3739ffa3c7423b1879259005dffa0a391aa4aa80164fb94de51984ea08e88961dd9e5a521887a71f423b46a93ee13aa5bd005cc420a391aa4aa970a08e94560a1801632b944e215830675d898622a9445005d45646a88960728cf21dd8a8e7969f0a511816a21e860e005a4e50c1ca06375885628d94fa413423b310828e4aa83420b2828646a93de2818306407904e7b6a14a0bd95da06281ca32b94f62a296c651c9d7608e929d2a2c8aa85192fa75d430737599923a48a8a184830606281ca94993d54f7d4564f7a14e32b53df46a970e4f754f78a9946e7ed825e97a9401310dffa4aa970a0a395be51894f646a93ea13a8c4205a9c9e7c29ec95c3c4ea727570b5c2816911dcabe11d570b4aa8df659ea1527d457070b2864286c56eb5b194aa21394755b1c87a215946d4bec85652952ab0a38ed54a8d2fa4a88cda4aa4b932a0877a540428f0d0828e22b815a2e455df3b38d252e4d24e9a5428f0a387da2e455bf01f801a5ba428f05a8b9227488ae7b28a722b7828e34854eb2e58cb52e4e1522e4927722b83be3484b938548b9253a89f205a828f07281c606e834249d93a67b2828e29b82fa3a98cb553ac8ae05a94e344487dd2e4c1ba2e48b8e534ca4e87283424e94ab72ad871a87554c368d9c221549ca14f8d3e246f54af85b95dd50dd1be4cc93e30c4831e51250635ba801a41853af8c088a21dda1f68c18a464ef9271498c5d217596c546ad1aa5168bd6011850546ac07e5348bd60c7937e538926253a8f0246a943695e93e252b911a3fe8a4240994c10ffc3fe56f488f0ff888d005c3fe00551470ff9145440c3fe4eb411744081150b4c2d20454c1730581153fbcfee04553234c88115449d12604552770ff927523bc3fe23b4fab0ff8fa9148c522045570386d811555dd57604556ff5c98115014c05204544330ff84315bec3fe82a529b0ff92995bdc3fe7d94b672d981155bcc3fe99340270ff80252b0c3fe2b056e30ffa6e943ec3fe43e48f70ff88f55b7c3fe6ae4e0b3828115178c5e2045556f55b81153abceae0454c1b30681155b6c3fe66756d35d281155b1e1da0454bb70ff8bb55adc3fe81556a70ffa68d5a4c3fe999568b0ffa3ed5a1c3fe98056830ff9ebd59fc3fe8494f930ff8f9159ec3fe68b56770ff9e6959ac3fe7c655ab0ff95a9597c3fe6f745ff0ff85fd596c3fe6824cfb0ff8cf9595c3fe6ef564f0ffa425300cc02045564b0ffa6393a0c3fe3a051130ff9111591e59a045564391e811558fc3fe81b563b0ff9e2958cc3fe85f562b8988115588de2204551e70ff91e5587e1ba045561b0ffa521584c3fe86756070ffa51d542d50a04555fb8e5811557dc3fe8af55f30ffa33957ac3fe5fc55930ff9591577c3fe88e55d70ffa181574c3fe7ee55cb0ff9f7530dc3fe30d4fdf0ff8fdd41cc3fe41c4b9b0ff8b992fccbf20454bf72fd8115111c446045436b0da81150ddc3fe0dd444b112811510fc43e045460b182811510bc42e045443710d811510ec43a045416f05b811510ac42a04543e70f981150fbc3ee04543e30f88115057c15e0454beb2fa8115303cc0e0454c2f0ff8c2d30cc3fe30c41830ff81810fec3fe0fe4c270ff8c25183c3fe18343df0f78115055c156045416305881152a8caa20454c1f30781151dac76a27b9f9a1e755c35b494c105ac16a04554eb5be807e53a55bf823a4d2)) (q (ReplayFast.packedGroup 6 0x178a3e2a9839206f90f10f4c8ce95e830a24d824215a929e5f483d115acd9a8ff968616186f90f4c30a233929e4e99daa30f98c9077cd921e997162dd829609b827207787161838eda0c2816a055950a2d989120f488b62918e129a185690f4cb760f48961244dd42244471736488ce1e9860e112843e0f787163208a3a9a1a57a355860e465844a10f8ece1c58d2e30e8c8620d830a05a8c4250d91ee4858c627bf8dd63a24a3b31e808a2dd8d062b58d924ef826e0a58a3a2d983091c5c08a2dda55632c871624d82360928d261498ecd32cc4d21918ece5eb8d1d1c5e556022813a95087163478ece149971e0b383451c5d59a1e397162dd8ad68448d923d79166237890a32c8ece0ec94f613286421c5448f38f8e6239397a63478d2612397ae08d95155ebc3b213355172dd8d1e2d383b254584ce1c9a541123ce4e39897a63478d2638fa4d26e4a5da8ac824a5eb9d9e3ff86fa29381f212357af08d848f0ec848d5e9ce4e3988e3e2dd8c7a31b95160a7860a8ac824a6e489ba5a98a3e17388ae1308241011c582163859a01156bf13e84f64fc568f0d0834a11355871f38c2d4cad5865fb84221069b1d476c37e47c87124764eb34ca96be220968d2dfddd63ac8b7e50c4fcf39f8e763f38ed5076c1da942805d3f1c32e3f1578302396f95dfd9b675680ea763576f0d283f6459575b56691654b5c6f69234fc74b58fc64b65757272a54d4d2ce0216d8ece4d24ddf3688ddd3cad9f621f8f295bddcde1549a794c9dbc268685527024e973a59325573ce964b654e37478a6673f541b0508181504d412506977e15597a5506c54214f976d505dc2a64c9c322999b4d499cb962df844d46dd1b601f9265504d85e5eb854a5e040b702d805d3f1c07e3f181113a5d3f201f941204b8e964b58fc711792d13a5d4120c78aca0a1a46a01f92b21878daa1828df6504831e2b282ca1748e863cf84da9aa866646a8fba3f199924178e964838c3a4b08ffe4af92069728a5d504ce8644392c9041caae2c1835501cc3be504911250488ce83780720d088da0419575504c94e24e83ba0ef875d426d75a1029099502c4e22ad40979258096809495727a89560c282f6596a49604e8a3d501d4f20069755500d7d65f689f94ffd3fe51a887e4af53ff21c88624ae53ab5a7841a4ea53fb5f5841a61553f715186214ead3aa63e53f34ad8309332d61a538440f3388cca6a99c3a1039acd4f0ce322ed537b39487da30b43eb443937a0fa94dd4abe1ea07594ed03ac71a7b3806a03a528f0728a921e241e71bc81e6209494b250894a03551ff66e820a63e50ff04493f511fc47e70950cb05096f53ddc7ce288462304491fe4fd449b20fa001125deca6a8437b054a24611342c72e29a59044d7ea0b2807e4fc90ce506861e36a82c650290ca6cfa5e28ada14a4f094020628c5291d920e4ff911e05a8f76136849612683ce0de811e0448ecd0b1c07e0b1a66250642c701f82c64a3862204b998e4ff82ca4fc9412369940a4329b3e97893c291d9401188c62243f8d91188c07e505812e43f94063599d3e19690ce18850ff4328b7640950cb01f97f542dcdaa8eb42c701f940a01f82c64339419225c97a27fa41e43f90522ce9df2977484f42d90ca402905e92889a27b642c701f88964aba57a4f082864fc8b7642b911e448901641782c650095ce21593fe80da41e0629406213a1464fe42c70a1807e4cd940a0b193f9225c07e22557f74ab88970cb94090b1c2c62dd807e0cb92064ab93fe07288961dd924e87d81660174b9329c8b915f7c07e8ec516b1929169063c206063463b0e3863931dc08e31d4ab701a8ab5366c1be88945f317b85f1213c84e366403329d80310d1c3465f74e0b2fa8e090b4c60a0b442bf02382bd0d3c34e3508aa54bac08e11187d606052df2a692e90d5c40a0d545ff23685fd3c7cf1e46a403300c92dd5fcc09205c546f5a3807e51b569f96e98f93efcfbe4f2563701f85fa17b963551fd69e01f947d5e7d7f25e797c210897ad5fcd7f2106842661157f3621841e609550f65d99b638599ad408d36654e8b0a010950d1d9d02280f46231d994050e3c07e188838e4fb4623188862648557ef5fb9c715f8d7f25fd97e263e57f7107842263f57f36519906106996d5fbc4266b057e310999315f7c13a031805d3d2c0aa3d295c55f3c01217257a351797975b9974a60053d301f93d15e2d83e61089f95d9c9aa0c2575331097434858b0a20e8dcd59bd74259f43ff0ff8a214c5d66e006941d4add31600692b55d3c80291b574b5b9801a51757475d19c1d141c01a1415747166859e1224e6f39b9f525d0ca2a5a9573b5ce8cd23379d915cedd723319d75434c99643457377269bb21219b595c9db4611b9c015c8c2960a88b315c7c29e0f2571b614854e608571723f8d91551c86220f9545454d152534d4d2687854e68c54d315297cd4f7d4d24f7570b04b8e6239586dd5badaae686856270256c715fa1ea) (ReplayFast.packedGroup 6 0x41783ea2988862212936e4dc93ae0ac91ae250896a44d825e76b43eb2dd807e0fa936e85191ae93c88e50fac122262807e94a87925cb937246ba00a89743d332e8ed9096cb3e2638721067ceda3968e4e8d3867e246825e265801e174807e1358b8e4e0936247b8da6262819e298a2fe87e825a4aa91be280a29e41490663ed8fca8148499067c4d601f85d206790e23f08a02199936e13d81690d6c27218142e32f585065164283047a1c106cd72611884566e140436af9b1a1029a95007c01e15f804234383be007858e16582823408d1a0d68b5e2dd812e2ce90aa0ec83c62d89f4e13281b23b38e5a1829a9218e83ea0e383d2246899688c90d227382e209043d30c4974106cc0420f1801e34081b23ba42830108d0e340801e2d78b760c28a4e0a083d23808ebe42a8592163a20236b8db250ca45e5d5813a55ca2c50f4c2820c28042340801e3b38e36182858e164a2020098a223ffa2160ec84c90a0c57e00741b31a7a0f102fd5ce01f8e95010ceda1828eda3968ed6380a3820078b5e2dd858e164857e2d990aa02f8b1649080420ec8aa629a8d9a14d93a681c40bf2dd8eea36b8db291795725a4404300785923b58e023b68e5a8e090aa27e8b662c59e0a0f1881a2008241007c0420078b663b5401f010830a2938d0e3408d1a01081b20d683be2d785d24338ece4a08e5a38d95ce2dd812e0f18b4e2a9801e45480be9349da9007c22a087801d02fc12e45483fe49e404302fa3822d780420a882960a0a4d2962428302f8eda01083b20a5829e396835a2ce83d20a086d68d39e3e1cf95ca18242830978b760a0848e14943d30978ed601f84d62e390ce0964283576a01e09b9339096c31a47b93624e09e3e1e0936e280a689010c0be3b6835a2468ed60ef812e2ce9152096804245b923a27f8b8e7ed86d613584ea4d893824d6a68a3f488564aa425b57f95c252f945213a91ae96493d902fc1b20d683be2d78b7604b8d1a3408d0e0968a4a3808ec21838b622d390ce2a98ba25d58e0a1c985ce05890d20a0931a02f807e135936e55191ed02fd20238480be0c48e910a0c2a20a0425b2d783be0d681b23468d023438ece3968e360968b762ce860a1bb825e0a7808a934960e090818227382e201f84d60f493824aa921647b826e262893685993590b8cb761b5826e78f89364c4802248591ee4d9952a54882e254146ef182812e2ce915224686ee2dd812e2ce807e13584da4e0921647b8b0a4d68da235d89fe2d88b4e55a8f224b946ef408805a5e846d731090210f4c07e13586d5096cb762d38aa62938b7604b860a7d385826a29aaa8848726154967e2c441b30d683be2dd812e1748b3a2358a9279d86ee3b38ed63968e363468d023548d9e0ec83c62d8896e18281b27d390268ada57a978928218485820629aaa09693b235d94bd096c5d24a0812e0968d7627f947e50194b292293e5096d19689694cd06cc60a25b8966257894620e81b2097966e1e3825a93b8e8216685866a4425b44383d106ccb7604b93de161858219489fa09684ce06c89ae06f93a61e2483b83c8242022883a13590c6008913d20ecb7604b92165d0883a09b9366546893618c97dd37ecc423a28b0925bc95e25b894618283fe0aa435b7a4835a3938d923508d3a3b68ece3468d022928dfa797858658589960c2860e2dd950a0a28972032956d1b5c6d64e05297092a2b13a8d7125db45cf3a8943217389f290c414f05382f549ec4361c99d9d2e8d3221639e751e0d1ee21b91bd0a0cba21e0828209d510f010942e44350f301f97953f6cb6e3f646d704b938a47b86d62c24043237812e01f80425d290f1465d6d65314b5f2b68ad62ce8b5a2d78ed63b68e5a8d3919645bced648e89fe45b8b8e43392792e3cb8e56d527b49e84d64d88a624a5938149ed41e517927a511523b04b90ce47b84d651580425b9519757f94be51490ce46b516f04b807e010848e43ce3924084e8b04b830a31083d201f8dcd38fc07e4fa84ea5394e132a59526548952e48e953135cd6b201f949933eccfa69085566b84cfb150853e68045f358d85f243f4cb313d9225321dea255f4c3f27e9402158978d2d9d0ce0c249634a891a9244cae210e8cfa45946cf1b389622444a6b13384c77a184c528ec4aa12c8eb9258ce462dd81de575844e0508fde2588d863609dce5d64963077808a2dda5da26e8646004a1b11b3c1de24486ce24289611b3cdea2dd8e7a2b886cd258ca2e5a9491395596211c5d4d615ac32e482452704b941e5d2945645b9451123c12e01f95fe5d28a164c543d30c684d635c431b04b91ee2c2938245b9361077c3d26e4a57a0a781de18295d604b8d56097a4d202289ba5a98a3e883848e15a852631091ee4858b0a87b831a373456b3938e621828e3e160a3de1be824257a8a6a46a973a7259c9e3309c7d123c1de393848e84588ae12c82410f4c1de3938e623998b76361827209b8d820a5829e1828e3e15a848e0f4456b05083f6))) (q (q (ReplayFast.packedGroup 6 0x53f9591173ca4620240972dc9291010d2fa4898bd5007c5d2025801e0a19ee64a0401f0108ece0c2801e31091ed007c30a010860e112801e173868631fa2ed1a1c0423b645cf025831201f8042318860e04b953a35a8597262952a0c2816a50da52a138d0563fe84b77f79519025c4b601084e23b380960c2458720f816a50d44e301084d70a19ee63b344b712d90ce48044b70108ecd123c05a47b40430108609118cc420c2432b3bb8f6d067d5ea348414b21b9549025c12e01f84d64d880ee4e040472c284d684a4043052804202385862dd858253f96de0478096011414b0109112161819e3958e5a393812e05288da233a4d201b909a102977a6138552607857e1bb8595052c0427b28a76023858638d8e5a0528a4e45a80162ed414b01085865b780473108b0a011825e3a2404701096de1618c422c291ee2dd8e5a0238e3602c812e12389ce4648dce138807e4d892aa4e0884a03b8d763779215010c586118819e3958e363968e4e00780429348046052859216382b21a18e81052c042022a4d22dd832a1669c1e273814a0a783ca09090721be88ae5f28a4a5ef8cbe46a414b56a814a0f2432b2dd804202280b2934868659b829e0f2832a17382420d184b623145cf934808a1be87c61b3432b0a8829e556a256090832a97640470078e4e3968e36395819e1188586010808a9348b762939ffa53f9daa192951e68e82a2173404304b80422939ffa45586ee4d497aa01146ef2dd857e353853a8809596051928d010c91a1bb95aa08da3f6925a0f21c88592163857e3a08b126aa804223885951c8c12e45493524c6858257a8cde3ba8d2246a46ef2dd812e1bb93525ea9772050859a0118e823158afa0908ea21be94362058bc24a691a91bbcb76164858e15f86862c49aaa1bb80f6048859623880423a0a0d223693a5165cb0a13585951bbda922c48242925a0f21be9daa3a089fa010974e2388eea134838e16546d70088a61161ce3609685862558a22009830a190939288589a91a1d79a102a401181c57e096454f1608259118ce4e395819e1188e5a38d841e104835204b8606163806e9009aaa3e4854d181c41e0d4812e1a1814228f9151153c5622c44463067841e104812e0d48e5638d8e5a393846204b8e56393854e181819e107812e3968e4e007814216095f65938eea3b5a55e3f794d1181c19e10784123958e363968e4e00786061a1859a05083522dd812e534971a315a4d270783ca1be84a2090468704b854f0d49a8a1539aa9181c12e0d48463164858e01ba4026aa8e8215882b268443eb5f79359096df4e0c2419f0678e5638d8e5a393825a118812e6cb9a065f097c60fa85923a0857e2479b1a6c388e2165865e6b245975b394527d39f31118ce4e395819e04b825a0fa8462158858e2c444633938e5604b825a06783ea1639bf90fac3ea1189cda1529a75118c5621539a450fadb2e68185526b9425b0678e5638d8e5a3938b76007812e93483ea6199daa59f8f921e38206118859a3a08c560969b2a1819b19118c19e0078e4e3968e3639583ea934812e6198f92081967e1e39daa0228b7616586ce1be8686315825b118854e735825a7314463760846275446cf8d3a20d1a1db1a6ca82062dd878e1f789f2315860780a9905165ce5a9348e3604b8e560678e4e00783ea6198f920228b7659f89ce76a8e821f185860b282ce004a20e03d899685185966419b2a6c7871e13845970a2812e395819e39398662dd801e1658ee29a58d9a173d55a5c745976ee854e75b44e33108a610fae4d20ac858e1648e8260297c610098490ace34e26e40e702a871a01a8ab603984e29418ef1067ce36396819e25596760c28a4e76a419f3939112395819e0fa891e38d8e5a0ac848f023811e925a3f62ed42b3081808e4448b7604b878e05682b204783a2310848e2c28e8a35d955d0fac08e2dd825e0fa8fde28f82b25b78df90acd51e0ac448f7549c9266a9b825028a65118e02a66a43eb5b79b910acdee6005425b80a9959067d1123958e363968e4e00798be76098ba7538ac67b29daa29d967606798be62e966e08183ba0e899a26df80aa4449d4e01a878e62e98be0a880e24518ef61be8fd66b69d5d067dd4e760812e2479a722388552735857e5b19c82751865e7e4952d03bcda601f80ee3b092ce262831e4df819e298887a7b790e243590ee2678a0227f8fca4db8b0a26582b24d686864dc86ca7be825a09e867e76b86ce93b42b313a86160fa8665067c07e03b8ec24b3831e4df898a3698e022dd812226682b24d684ea18584622c28a2a851819e1e091be280a29e8aea68a4148d562ce8fb693b8e7e801867e2e9849a4dc44630c7898a369807e35da2ba78b936e0fac5d605a42b33698fd24dc88560aca6522c242b3215899a2628da62dda14646f8a028a7a2ba1db90523558fb693b867e1e640ef01f80ee008938503bcda62dd807e1778d6a03b83d24df91ee822898a281a37e87790da43a9df2) (ReplayFast.packedGroup 6 0xee80161148242067875a2de95ea57c84aa4a8836e197969906cc0162b5817a0d385c1053c0161138016288814228f81724fd8092168814e2f7a0120c2414f00581425e7a3ea28f93f628887ca77485b2005934a1be412f005844d02fc34a2089a861bc9251011d0a6090404300593ba16e82ca1944037265a23202c401f06c9735005c1de02f80460558b76058951e005825e0a682aa53f899600d401709c826601081de0b280be6cf81de011812e0b2860a11280be2dd801e4099f4e978a2b6364857e162801630e8f1e34783be55440170778a4e02f801e04b98565549c9e005a649010c272099831a10d81de09c804604b82660c682ca1828a4e02f80422dd801e01b82960a89b3e4099f4e8ad955a0538526364857e1629b4a13a846e2a291aa7019aae0a3a64910dc1de011812e0b2860a29380be2dd801e0a582a26cf90267d3a2b68ac8d9215f88da556814e115843e180414f04b814e2f4431b09c81de02f801e37f899668d85261979a6600dc0be07780462dd801e04b860a8ad915615f8d9200d836a1b7427307785d24a0826743381df011860a077804610d903604b84623aa80be0a68b763189362369a08a802899620d826609c858658382424aa81c201742672dda10a54241df011843640d812e1188eaa11280be081829a0078b0a35d81de3188d9266d9d960c693620998da6822a2421619ca21e487122af8cde16f443701f97a201f804602f8b76007812e174843601691ee0778c6235a9fd24858eae165443710d8b3a01180be05a802201f91ee54d8a0a1e0a68a546443701f804602f812e174816a10d860a0168c6247b91be54d898a267a4c510dc0be011816a112801e34ba35a34788a20088c3a54a91ee46f9522104e04a0ace0da48141df18280470ac841210d967a01181de007812e530847210288e5077c4360779eca154ca765a48539011c412183843659e911224781de02396b67b28a76007804204b9326458857e9ad804510dc2b210d44130ac81de5a1860e37d80422dd801e934808a59b96a600489c2275981a63288f610494010acc1de010801e85482b28f88b210acc2b2183a1525c28e6239aa23e077969202f812e1bb8c420118d7643c93810acc60e8548e62010812e00796ea6ce840244141df1838df6007812e28b855285487ba39882b25c28592077848a30f98d10acc5521f5860e398a15202f816628b8df6007812e93482b21b3934612245531838df60079f5259e84350ffd51e80d425b3398275053d3ee4f993ca11793e902fc5520078582163830a0968a4e0a1a66295e82ca16280be166a4d20ff860a364a5722658a26053459b162857e0a68042007812e92582aa94486fa265934e3648222182992e642841266b458f160829a288860a36489960c282860b289aa95082a9160c58e1608606154801e04b86de654a5425d9458f1628259160c552007812e0c28a4e0a19db699882ca15f80be55386fa866822a5544553007843e59ea1521838a2237d9f5111cc0420079c0a765840a7284437010801e9858436988429b047829902dc07a04e80b50a6c2a611c829e842830a0a6807a2dd95be7a8965a55da3aa8a489a9153e1ea8d144730a7801e0ee812e1b7811e1814437010801e9859b9a63840430108435110ca667629d863319c8910ac4720b9865e54141df007812e63594021589791010c42a010844287c81de4bf404359e858e26b8442160801e59e854e1838e6287c92fe8f78e66166858e050859e04b89fa15487ea1eb878a970892a4d3865e0108c423f8478b16381421678b76007812e58f8c8646a816624a8cb24d34553007812e288878a39091aa24a84f65e8812e7fe80223738045153c60e3998e6259e801e16388162b58d2e26b8552153481759e8442398858e160a1f24bf9f7a29a8e66050859e2dd801e04b8362153855252b88160598c865d4a5c129ac01e95f812d154d65622b88a28fd8815110c60e110967a0078e62399a3de233859e1668e8298f4443233967a167801e183858e2428e62160859a8f7901a077966910ac59e0078a6a10a8aa215484427d4860d154caa229a842a444859e16385822dd801e04b8ce67d38ac67d49f562ba8b7e15494c246a974231096bd2b1ca6a18384292a8c35e29a46a3512945e1a8945129ac01e5538436163801e04b93461b7859e18397460078e6d299e1027258cbe3369c9d26bc01e04b986e5f5854a5e3414f05389711eac7aa267d58a8a7496f2a18a765288aa1259c7c60249605257cae2257404b012963a2e682ce27e495f2e28c25255d5fe2c294be0c79451239c01e5bd812d154c01e04b9d4a73085526994637519941e18d9365069c2e654d400f069800e06a48e33608d862a9419f067824114acb9614a48c76e8841670b483b1019929206c80a56884221058cd66e8480b2028cde456480b7438cda70b480370d9d1e3339d2d1e6c0c695d47233358ce270d45b716d8489109dd324e384261079c3d1a1c08e)) (q (ReplayFast.packedGroup 6 0x38801603982322c599de70d846a02b800e0818ef23c18fb20ef844e49995f612b9cee19782e618f81aa3a187e2328413300582d9049cad60d340e700582326779c3611a80ae74783663d58f0a081833a6f4813206887e22c1844e0238efe3d39e8e003813673b812608f996e74d8ea6039816a0f68b6a0008ca229b8371039c01608f996e70d9d1e08180e6118443f0059c361448509049c01670d8232677800e08181250cec01670d82326779d1e0038206140996e08f8127744843e0ce8ce20498bd5145cea674d450300580da2e59c3608c99de0d98f4e3cd824205085021979cee12b83fa2c39d9a6c04503005814208c99de0d98bb23de846a08185020399cfe1f1857d08cc23608c450702a846e2cd4233005823210f9d1270d800e2a38cd21c89d2e7478b16791801608c9d12003843e2a387227478ada70d8cd274b8b165a39886623874614187b63b58eda3a7950277b9565141c01608c9d12003843e2a39c363349d2e3b58e9a3b680160038a8e1c89d1e2b680928b48e7e005968e392838a951899200d9dad08cc01674482321c89d1e70d8cd274b8b1610f968e00398863b58eda7a18e9a73b865e5e8802214181ca53fa0f6058868611345073f887822f7939108cc43e0038a8d049c31e56d40ef01f85062f5400f0058126747853e047824200385162d88b5a82b9cfe744996e1c4844e6c09c3608180ee01f865e0ec9cee6dc84aa02a919e4f34127005851670d800e32e82062ce82326778126160a3260eb9b71160c0165bc844d049c0162ce82326778516113814270d800e65b83ca049907274b838673f857f0248181049c0162ce823267780a61459b020199c3632e820680581263cd9d123df927e74d8d0a74b4233145823208d83ca14b8d2114fc0163469d35145c01670d8cba081851610b9bd20ee996e00583be0e89d1e6dc8b0602a84567ac4517005831a00583be32e82060a885130059d1e2ad84634449cfd0dcc0161bf871a1ae9cfd03bc01670d8cba0819b021189d1e2ae80ee0dc8066047996d03bc0161189d1e113814270d800e5bc818203b996e0f28092677907273f838674b4463005844e6c09c360038cba0818b5a2d8a0ae73f8ace01d83725bc996e03b99de10f8d023469d2e744847a1c485128d5a53d03bc01670d800e32e820603b85163e09e621189b020cca29273f996e7669d1e2d8a4f5118c01603b9c3632e82061458f823be8462003835d118c016003844e8a4823665b9d120efa62a74740ef005800e03b844e02396b503bc01657a9d2e70d8cba081811e65b907a02fcc366dc400f0058206621988e22b9d3674484626c0816a047996e14f8166113857e3408b6200397a200891ee29887122129cfe54a87d21ed80be3c68049003c01608188ae744846205a811e65b9b02019853e70d844e74d857e3408b62003807e136865e73b84aa18893c64f980ee194400f0059d2e32e988662399de20b80a61f9847a038946e3bc8efe1c48f064108f8673f800e31785121f487b618a85ae73b453f00584620479d36621853d15fc0160199d1232e9d1e348871e2aea1d641c9b7114fc01605a88ae1138242071963a6fb888e3b344736dc846e3fd95c5118c16a005878e08191120479cfe65ba02a015443f0059d3510dc016223404700595d62b8808a10d804638e8e5e1189682696843e2e297b22ed44630118e3a575846211c8a3d149dac214f9c1111cc016050813e5ec95a612244630118e3a39195d6005844a84d834a05687ce11888da092987a122446302289365258241112c0166a84047005843657580463b69aa110dc44a00595d610d9aa1112c08a323804510fc01623595a60d28b8a2a944370058e4657580465ec95a610f87a610d443f3918ae22a48b822f9967e2428d8910dcb760058e462b88c321f687ba575804656997b2345808a2a98d3e34e9daa3e489fa092805e5c590a694680ca09040472b8834a2e2895e84d8c321f387ba01189123b340470d287a655a817a3648d3a23595d623f801661e814228f834a49c81be01143770058a2a59c888a23b97b10dbc0163458cfe344823e7429c426789d2a74e838665d429b0058cfa2d1427357a8241099c0163b39aa1077c0163b49aa1015c0160ef9c3201581de005a1520ef9d1e70c840a4019bcd015c0160efa1527479c321029bce4018016023837629c83be8549d1e1029bce05083fa1148aaa29d8a6e59e9d264448342081823608f9ffa67682662ef8bc233184f674884ae41c836e0b9953e5498df60154267005911273e996a0298452747840a6f3866a0e89b6e0998f82144865e73a85a212b9cae7488d362db8f5a8db42670059cfa65a806a3be80e1077c016023837629c91120efa1520999d1e10281de6f34267005a15208182660a682720c6c3ba65b4273005911209c80e60a8c3a26dc429b005a1524448272081840a0ee991e03983a26d042730059cfe1029bc5099c08e0dd8a7244483be85481df05083fa) (ReplayFast.packedGroup 6 0x6514337105842264643332ef800d0c6c42245f42e700594a24ed9f490b6c0166a642a35a5801a511425b01f801a5ae423300582ca19085c5069c1a604b8c0608c424b00587ce113423308c8ed5069c0166a881a508cc01637a8eb62dd81a628b844e5698bee304943208c844a391862200581661f58a4a1228b7609293a609689ce15185a614e8ebe366a6bd092c01617f824a151423301d8309086d1d24694213005821219b9a51084c21267f85426b74213155972906ac01a4cb9451069cc1e04b40e74c7925d018c0160399d19011c0166a881aa0188d1201183ca04dc23e2b04047005806206a9aa20508b8a18880463f785a20d2a6a65928396154834e4dd80161888e1a30c8aa699c8a227b0836e7fe85ee1758635018c0166a8806241c81a5018c0169a9a26e18880466a88b8a06a82120d380166a8a6a6188804606a82122e28c320508fde1688cba441a6ae28881825bc960a08190fa01883ca33d813665d9d3a1419b75084d6f25dd4047005804506ac0163039aa261e8132068804618841a70ec8d29068c5b216d4137106990a6c59b366c99a821958f2a41e413300593fa62840e73fa9c7d011de960119cb902edc7e1019bf102dd4a25038ecd02bd51e7b94077005a451019c01611f9b4d009c0ae124400f0059d360099d2e01d80b673b800e13084ba12b9c366779b721139e863428d027449d1e0d98f563bfa62a0c6400f003806601d807e4b2800e0198f3e005807600380660099d2e74d80b673b8ea61949c363b5828680d852e6dc8d0a7448a523409d1e01f988262284566f4881e1689cb24b6920a4ac9442910856e446903a1c29e6e29740b7005865e70d4077019800e4fc40670059c3601d80160099d2e02e9d36342800e203a1c6230878e1bf80b66c0844e57a87c601940b7005802674b8e0600580ba003802674b9d36342a1c61f184be6dc813a70d958e73b9bd2116880e1e3968e03994e265b854e02d40e70059c360f0821e65b40bb005867270d407708599dd019d28673f4027005806665b9c36087802630e83be0e89d1e2009b7211b95c62ad8bb273f8f7a4448509019c3ba009c0161139c365a3806602e800e621988e009813201d9b72031879a03980b655d834665b8092022821e73f92b60a182aa01f921e46c899647740e72f388061e6a1ea16885ae7a887ca95040770058026039807665b40e70059c360199b0257186c20394077005802604c80ba5a39c3601d9cee04e844e019800e621988e420880616b87ca87040770058612197807665b80b687aa3f104cc016009962901dc21e3c5402700580ba1139c36003802612884aa6dc9cee19795aa65b821e5af9079009c0166c0800e02e806602f9cfe01d813a1139c36621988e2e6802695d82ca1be8c362b09b7265b821e14140bf1f180925be40670059d12019996e30e9c3633483c6348800e08a8f01019c01670d801604c80ba11380be005813202e9b027448226019800e3d2871273f809256441330059b027448cd2089833674783b211c40bb0059b026779c36113847a02e996e019813674487e6334813249f8f823de9e624108c5a8cc41330059c367448cd2677820e0508c3a621988e0689b723d2a1721c787122da9d1e73f83fa04c87d21ed8f41068c01670d9d1233499de1f9820e30e800e0688cf228841a38f9933d04dc0166779c3602e996e0839b0201980a614180e26dc8ef63cd80e60059c3667780ba65b800e113896673f83860ec9d1d039c0167668332747a49a73f40bb0059b0270d81a202e9b72028861a3d38f36039807a11381420038135068c01603981a232e807a11381426779c3611e968e6c0800e017a2ea73f965e06a40e7005844e70d99de30e800e744821a1f981a633c80e5069c142003a1c1068c016113814270d99de30e800e0689d1208687e6334933e33ca1c1068c01670d8c3a06883b620081a506ac5720cc41a700599de00382163c041a3005807a113814270d99de6c0800e6dc80ae1868f4e3cd813704d83328ba9cfd04dc0160038fa9039d30e01f92c1036c6fe243400f003813604781a60f2400f00581a203982326779c360369d2e11e800e3ce41a300580da0ec8801039c01604d9b0203680e62009d2e70d8cd2744823e65b806606840e704d80e6069c0166c0811e65b806670d80da74b81a308183b21419b71039c01604d811e65b844e05080da74b9c365a38232677800e74783ca96b83861279cfe73b8092017924e039413700583a26dc801603681360ef880104dc01608c99de0369d2e8db8bb23de83ba0ef801665b82326779c360369d2e11e820610f40e719781a5036c01603980da0a840e700580da6dc844e41c81421298162003821270d968e08c99de0ff842a1459ced036c01670d823267780e603681366c0844e05a81a2463806601d996e1d29cfd068c0161979d3673b84ae14a41370ef80e5036c01603980da0f1996d036c016039823267780ae08180da090a49a73f806a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c597a201f93e61aa908a01d94062498d7222a85691aac8d626840771c58cba3b6a0a201d40e741f97a201f93821f88716039908a21590ce19eccae1aa410f19282ca37a885629387e21e3895e59c9196907904e402a2e286f40e75e8807e4e090ce5e8807e4e089a21c593e650180e64838daa50e40e7448905e66497a241f871601f93e6501892635c8a4e269885a4b4907e29397a2039867a0a1919625e810d269c0e6907919619ee14619e49a341f87165e8807e4f9827a433884a261940618989a691189b626897e5269d00a405904e447a2fa269a311254d4b201f96c1235d74a41f88b215a484f84382791c5d0f21c5945d200c5d6044471795e8fa5123c07e12346d72df8d162de461f4028ff2430924515dcb3e13a884e5cc42df096944d0a8c88295941d701f871500cc64a0b28e024e487769ae895223688d63ae81d6322880e00c427b09e8a5e0a8832e457427b51f86d60a8827a01f90ce521427b09e82a345782a2630427b01f915e0cb92ba457831e01f8a6209e9176409a2b69789472062a2a651b427b01f947a457831e29890ce01f915e09e832e4ae427b51f827a97889fd09ed15e51f898a01f946e27f82de2008cf2368948233d946a249a52a4f3904e2d78f9a91a9422146827a187857533dcdf601f8afa3559422368915e262807e7f790d6664a57a48393cd33cc07e52149ff0168a61200ca6201f942201f90ce521947645d8e0e1878e8e3f1902651c410f4138cf2422807e535901e039831e4e09fb64cd810e09794b2465998694a89fe3558d6652688ea376867e2004cf301f94d6039a29e526831e4e0a1464cd8f524654ce73438d121704ce314484be1c48685333d5ee00693c932cceda0014c8f3808df63b3896d321d44e2179459260cd1656149230b6882e1c78c3e2de479b0d387990ebe2920eb84cd164c5921588371156c55a15745c31b383861c48429156c55a1559a7d157db3a170855e683466712f8206154800e348860222c82367a2843e1a180a601a871a8749211136d44a0069331123c31e53544670a29e990dfc37e47c807e11994790a4c48e08e82927fe84d908ec23a51542935158e860a48bd63b589821df8cae5c38bd1136c9223a18da2515829252a8bd2483911a3fe862613681123688dc23559ff244294da52f8a2a17842933a184da0728f4680d924e0a49509136d4de515925a1878da201691ee49a84521368fba664a4424838c3a1df9f8252a44db51594de18784da4798665136d45601684da49a91ed260d4563b58bd63d181c6190830287a9c560a484f654249235358da23d18922260898e52f94765558286043a1464cd86122f5949241d94a931dc3420d281a52e8cba20c6496f01183190cee1864b583590c6c96e0c6833a170431b0c6a56d25bc3660c69c95005c01625b4b7b0058b79206c016206480b0058809231c01623144270058425317c0165a3440f005840d316c0165044c57005969d30fc0164ea4c37005979d30cc0165054c270058fcd305c0164994bbf005950d0dec0160de41ef00581ed2ecc0165f84ba3005a6a52e6c0165f3449700584952e5c0167d24b8f00595a51dac0161da4b7f0058f892dac0164ca4b5f00597052d6c0165874b4700592291a4c0161a44b37005902d2c8c0164534b130058c152c3c0163fb4afb0059f45148c016148430f005830d2b3c0165c04ac700596fd014c0160144ac30058c75001c01600146d300586d12aec016920450f005850d2aac0167ef4aa3005a18d2a2c01699c4483005848129ac01659143f300583f1151c0161514a670059cb9289c016774457b00585791c0c0161c049af0058eb5267c01647a495f0059e3124ac016824491f005a491244c0165ed490b00597b123dc01663148ef0059879239c016903488f00595f9222c0168fa483b005a3cd20bc0168b0481f0059e95205c0166184807005a159200c01682e47e70059f251e6c0164ee4793005987d1e2c0166db474b0059afd1d1c01639d47230059ce91c2c01674146ef00599d11b7c01673946cf0059d091b0c01665846bb0059bc51a1c01670a46730059cf919bc0166d946570059cf518fc01639f46370058e7118ac01639e460f0059d01182c01662446070059d15180c01670e45ff0059971174c01674845cb0059d39171c01662545c30059b0916fc0166bd45bb00598fd16dc01668845a70059825167c01660a459b0059875165c01662a45930059a5d163c016627458b00585c5161c01617045830059c0d15fc01665745730059d0d15bc01665a45530059c31153c016749453f0059c3d14ec0166c1452b0059b4d145c0166ad45130059c2d142c0166da45070059965140c01664444bf0059931124c016676447f00585c911cc01616e446b0059bc9118c0166f3445b0059b95115c016647444f00598dd10fc016671442b0059d190f6c01674a43b70059b750e1c01665d43730059d3d0dbc01667843670059c410cec41e00343370cd883a) (ReplayFast.packedGroup 6 0xf3840a0d58a521428abe19c409712f850215b84562ab840a025457309e9e8a22e890e17f87e22db850e15c84be115846e892904a1028f6d15cc17e4a28486116450b2db8aae02a9e361d38f4e3a1906e1dc8ecd07bc0aa07b85522ad868507bc46e3fd8619041c1061f481ee089c0b605a41ef09083ca1f49e8a83789921d8896a1b6a28604e929d041c7d204481ee0f2a2961f481ee04e92ea0038cba1e380b610b8a52041855214a85124118459041c22614285720418469294c4be140856e04184550b1cd0e2b482c5181c6063378cc21804607181851127fc9f62188bd127dd3d257846073318605277c2861cd49bf2f483ea5f7831e4f2495f2ec86921c685bd08ac22a25749b3547873526bd41a04b422312f868608885122298d1a09e871a15449a71c68685268c7fa060937a30b890a2e38e3276a45633918ed909ac53e1a1806a16d8aba1588269257c51208884bd08ac22a0878505254c512154870e1a146d733986d524ad90e1c69b51248ccc632f855117fc5fe183871a174490f140866e1c68789235c6864e89c611f4c75a2de82791eac8b209e47472d38aa51cdd24e56b471731093651c0d44e21594551b8c71209e410b04282791acc6e209e449b02d8c0d044cb664fc807e4b28fc64fc807e4b2831e2b28b664fc81121268ed60b8807e4b6807636892ca2628df695e92b23cf92ee9aaa0fa49891226f592bd126d3f201f92ca126831e95e8ac9126cb664fc807e01d81123cf86b24b092da3688df64b2831e2b282ca15ea5ca4af827a4ff9f3e3e892c63558a2a12646b32d993f201f92da36892ca2628df6249920e4af911a26c8af91aac836219884d1a2d3065aa930a22196ad17dcab24498bcd163d52a01f937115ac6ba11a87121c3845611883c2343812d138c05a4d944270b890ce10989ae01680a5109c4264189461109d0ce262802254680a610990563fea6261884427262a2f220d802228182e24729366546842609ea2fa54a878e4eb94fa123ca161884427008951a3699366472878e2668122851816a2a594fa02d875a1d593961cd440301680750b8c2e201f84024df90ce46a44030c78bd50aed4ba01f96c9067cc5630f85ba100845505ec70275e40fb09b957502dc7d602d82ba444813e1f1817a03e89f6274812e02480b2047819e0908b6257a9cb6577929e2658a26243a1090aec0b604f97f103ec0fa05ec7d631740fb26b80fa29c8a922f982ba43381790aec0fa3198be649d8b6505ec076363830a109802231891ee35a91d103ec0b627d89de27a89d205e8bfe2bd8aee2b686b204b814e004966a03ea5ad05ec0b605e87d6444812d05ec9f627789ea274966a320916502dc2ba02d8af632340b71f582ba1f1848e3178b4e05e80b512dcc5e34f84b634b8e2a34944b738b8ecd02dcb4e02d8b21123cd2e3488e9a37d8ecd0aec7d60ae8c360b5c8ce01c9e810aec7d61ed87d227e9112222426344a8f45029c1e20c291ee4d99ed202982ba0b5827a26192064158ffa098952e28a951a12380ee01d9fde3558df6126c92a434448f28a899609e9206415886250f8075098c2627eb42d70c2811e4d981e202982ba7b4899a54682d603b8782373952e28a936647b8a0a01d8ed62628da637aa29e8aea68a4148d562ce8fb693b863e801867e2e9849a54a42d7266811e47288b28788dce58386ea7db835a54b42bb4188eda47b807626281e20ae827a48890567b48ffa35a84b50aed1ee078a5ca54a951a20fa0b27b442b7519801a5bb41e35aa84da4f840a71888b7602981e20b585ee0ad82ba7fe90ce9789f4e33396ee5ae8612314925a36aa2b6062a5e25ae8076409a0ea5b38dc62f599162ce8c0a58082790aec8ca0adc62207885ee0b580a6006831237d82b60ae80ee21b848e54b8a2a1d18d5601da43a546448f7f880750aecc0a8d642b709e898637d878e4819fae415952e3fe82b5078ca1e078801a0c482ba09e807648190523ed886210a811e001838654688a254aa68a1c6a4490aec12200188b210a883e97295290add21a5468d567f78075078c1e243388c9075c12209e40a7188906217d80a6078814b01d805a43391ed029c14a188906217d8b760068312029954201d898a35a837295487a6075a52a481952a09e95122b5a2fd075cd6a13840a70c485f607580a609e88b210a8a527f58075029c5f60e18dd600691ce471858e2878862261920610a904e41488a24028fb65d8952a3898e2226fa04a5cfa44a2eb8bc635882ba0ad8c4a0298689075c12209e8862123414b188906217d814a03b81e200192820c481224858c6209e89861ea414b03b86220758006048814a123c23e10a41d717d90ce4d54187248810f1d68279039c12a09e407701d89525e8807e41f832e0c792d2978938101dd7a212387165e8807e01d93821f890ce06140775e8807e4e080e601d86aa422407701d89a241f87165e8807e4f981d622a8d72249810e53c41d707597a101dc9a241f87e2)) (q (ReplayFast.packedGroup 6 0x8c824229c8a822a6802e077812e1068a923008bf2306808a099839383ca421099ca9a2a4812e2a08bf23008ed9077c02e08c8a922a68a8204b81de04e841a08d826655881820248e1a3438185099c1de08c82360b68c1600b82e2103882e0ec864613241df00b8c16076c646134402f08c812e2e18c162a48a9a2a0802e07682660b8a56a542a50204b81de0b693b60a44267099812d076c12e07682672fa8be209941db04b8b822a48a9a2a081da2fc844a04b8bf2391937a30941db08c8c1604b87ce00b808a2e18a9a561950a0588156076959e22d402f022812e2e08b862a48a9a2a0803e00b88da0e4845a00484627ae8eca5e494021658556188446304b8a9a2a08a920e4823211a823e04b87da118446b04b87da08c8c1611a83ae090446b04b87da2a68a822a4839210684638028a31116ca922a68a822fa95625a443932fc93b65a4408b04b8b822a6808a0e4803e0938b990e4c08a08c8c162a68d7a191808a04b8a922a68a820e48be22fc93b610fc9a21124393305808a2a6823224d84ce0998392542423304b8b8208c8309107d9ea0859c7d106e29256a8bf5105d36201f9519102c2ca0c243ab6fb83090e7c31202943773178d1a2d586e22da43572478422247841a6c6433f1c688d610184226f942c71c7870e662841664842bf109807509acc6217e9365086dc861c69c65083d2a6720419f716871a71b40bf4f5807e57940ab3c7807e1ab400302a800202487d62b99ec2288968a06087fa04f814605380be583414f30b9682528837502fc0aa000900e1f588b202f41071d78279000c0aa85480aa05380060838e3239180021f483ca1f396865a09612268810606741a32b08621067c39e08c819d041c14e00180aa00087d21f389a2584810608d820e391a1367fd819f2b08219000c14e00180aa0838e4638c937a04182e2000834a0b187ce068819e8da859e2448cd217141a3169859a4288cd2182419f1ee81662e2a1360d28ad2068848a16b89ce3a89f6a4b8400302a814e001820e3918e324de81060b8819e2e3890a069968259fa5b608186fe00080763bd80223c4826a7ed80a509ac07e13d826a145429342c933221082735ae807e52a420f0538cb1066c08e5838181053c10602a86d60834107044822a3dd80a902fcd1602f40ab02a81121b4810602380aa564410702a81122ec821e04180aa04b896614581422ec800e09c827a1868a2228f87ca16d814e98f829290f819a34c8d423cc8582424833d0a4cad6145854a790858109cc10602a8c3628896e2229830a0d99bee3b642232758cc9041c0aa08a811102ac00e01580aa0b8880a1818272041417f00385122da840a0d7846902ac05602a80b605f85c2083e19209e417f01580aa02d87d2864822102ad5d202a405701588ae22c80ab05f80aa25b835e2c8417f0249e8a26b41070ef812d015c2360038c5e01588aa26696865a482e201d8bc200891be277808a2a74057003800609e817e015820e1f182e2186810641c8355083c00605f827a00382e20af835e7a28356186417f0ef8c36222812e0b881420a481661f287ae05f89fa3b68a5a08383fa79285ae4b842bf04b800e1a48106336907201583650a4c2360038bc20508a5a01d83fa7fd802246f422302a827a0038ce2088850633782e1088c00e09e8ce2107845905fce0237d8ec902accba09e800e08888ae1f48ce2340841e01d80aa0ef85b902ac00e107827a10f827a081865618385be2db83aa19b80aa11b907a05f874e01f884a0a4422309e800e0888d1a338841e102856a0af845b10f83be16f443f1c483be2da42bf107835e16e422309e800e1f4861a342841e088895d083ca2e18f41ef2b48d1222a9a5905dca2e28940e3229827902fc1120d9838625b820e5e0836d019c05602f83ca023842e111800e04180e2154852a1168b062dc8f8e10f958e019813a90481761e38c31038c05602f83ca111800e0448cda087856d02fc3ca04486d2023811213e82be5be80be003878e0418c3256395ea019405702582360f280e207b80560b8445737a863d0d5c40a3368461015c08e5868056336800d07bc0960b885a6167809608d83ca038808e07b800e26087ce4de93c107bc55212f809608d83ca03882062f0810607b87c680a868507bc3ca08d835e12084c627d40e3081842e111816a00382e2038855214a845a40c843d038ccda15b878a118849202a8a563bc800203886fe01a9e8a19c4107248860233685d1025ccba0418d0a025820608d88ae22c827a0f29e8a24385fe143835607b84be8c8844d0d5cd0a22c88ae0f29e8a09e8d16088c35e0038666102850211540970f2811208880960d5821e4018455025c2220418112345800e3428cba3f985721bf821e025422304181121b4808e345800e3428cba12f855214a86020888fe65be845a142c48614242231f18221186c4be2698551140c4621c686b90d5c1061f188a609e890e34285fe11b850e1e38d160038cba) (ReplayFast.packedGroup 6 0xad807618c8cba3b5807e0ad801a188832245c96420a340a710080a505fc02228b8c1e11540a7029830a047817705a802201f826a00040a701f80a5059c07e49693160c48415056c0225288bf218f4147202800d04cc54270440ab02a91a9021cd22258406f011809e8379e8a01b89920d08022567a00a0aa805e0a181560c240732928db225c406f0278af68b4838a00884462894047011812a7a24047021804604aa02d011c046091829e2464047021802201181222b1404730aa061008c04600890ca011817e051404b0f0894e01c806e92c882609e804a13c84063ac8599012c9ea279983260d870e5e240470568022011831a04c8a221ee83a9011c15a0128022011816639181762888c760698c121eea1363b58a4a3258ea216c838105dc0222fb8a21059cdf605680220118c3604b888a0598b9e10289f9059c15a04b888a30d80462898df6012802259a816604b830a0f282ca19095f20bf41672228c3604b966a3b58c96191840a06c415b854967a0b1414f27882d61f7404b008815a2889006056814e00080460cd804a59e863d056c14e000862217585ee30d80220448a220c2945602da11a6fb82de5b8885a2da404b3178dee37c804a56889ee4448f260cf8279053cc06051c022288413f1d6827a04f8146067993d051c70e1c7993904fc75a09e9c6e6508712717404b2b78745008c13e051804604f814237d863e01296f20608fde0008092200a63e87c80760fe80227fe80a5012c11e04f8166053817658c888a30d8c5e01293a60118df605682420d181be0f2963a59a87de2a0a1f2089903d056c002200816604f815a31782360ff862217b8715053c13e051c04604b967a289404b236803e059813e3178df605d9632222804a00486f9012c16601188da04f817658c888a0128df618a8b6a04780022eca16a09084a212a83f60b383ca161843206c824e14d8356861837642191d904fc046053813e08f807a0518c0637da15206188da0b389ce1228912048837d061c15a053949505fc3ba069414704f807a06087fa0ee80462428b8e76a8e32112413f011813e09e814605096da7fe817e3f7835e061929a01d896e0088e4647b858e46fa23e8118b09061c14e051817e0d781423f78df65b68b8a0119a5a5a096122b48ae20f2849e129a0f23ba8c2505fc14e051814237d96da00087ce30182e2059824224d88da0b3848a79c817e244414f31d9689051c13e40381460538c06060808e25b8d0e3458185053c14e85481a5053c2e2051813e00081825a0808e09e807696d8b3e6a7414700a815a051a15210f41475838bfa345849504fc1a21f59ec20248ae65a281821fe814604f960e22c814d068c4222b481a20508b8a5b68df607b824257a81be5dba1522e2834a2b4a1922d49f7269688d223b956612241a310881a237c8dee38c844a0d094b5068c4220ef80462428b8e11281a62ed8e46343961206844231d687ce22c968287fa286108842a38c94a22ba844910ac7ce85480462428b8e2ed967e46c44231d687ce87f81421fe8fde46c441b76199ae1c69d550b1c046289419b49596a105fca46200870217b9626215962d018ceba3b540575128872515404728b8062011805628aa0de05f83ba20d80021d6827a0d782c6568417f05f8a2e01180560f08836066417f28b8a2102ec87e21a9331018e152011c05620d8a2e27280460c68c5e04b8a225a496865bc814201780020908bb2024835601887122a395d209e4047015883628b8e520118ba21128a225bc82e285a8291018c29257a81ca1aa9435015ca2e015817e04d805605f8a2e394842a01880b905fca2e28889d208d89a9018c35e018413705f8b6a0d7845a10888f5015ca2e288805601d8022029405728b8a2210682e213d805639488020d9405701f8a2e1188b6a04b8136015446310682e213d807e28b835e116823e015c05643f445b23188f5106ca2e116896e106835e3978b21116c07e28a8a2e394845a5bc800217590fd116c12e837845a23d939e05f445b08f88b234680020cd827a56886621c688d5106c96e85486350e7c07e0e742db4e687290a3c28e01f90610a3d4da518831e0cb8c62044828e52782da4fa90ce97891e22498d7d0b6d4620c7a57a318428f518831e318a57a518831e318832e044828e9788d7d0a3d4620a393ea35682da09e857601d42db0a38d5a215946238f93ea0cb81120c78c6246d81227eda14622a825e22594c90a3d4620cb81120c78c6246d82c235f841a22b828e29e816a0b6884a09e812210342db0b6a1362da441b518831e31891b60cb81120b08d7e52790ce478892695e93e9103c5f2000402f0f9802d015c5d6015421747f821e08598d9082c40e087820a672440f639821665243af157855a1644393087820a67342678d8921508cc2060c241df2668279022dc7e198842900bc12e29c8a822a68a9208c808a00b81de3008c1a2fc826608f8eda0e442673058a822a68a9204b81de30683ae))) (q (q (ReplayFast.packedGroup 6 0xf0897624e855a035dbee035832e09c925a09f91ed035c00251594523779465032caf2861a2ce3468805031c99603187c693b40c728b88ce01f81a60088b762bc8d8205787c6245835a040828a09d80ca0318d1a8b3a3822c740cb0e881a5031c00203188ce0698af236080222dd807e28b815e1f189160d6810209d8e2e0a280761568d5620d80d60ce86f2238816630e8d0a0b88b3e50f8dbe40490be439a22a3fc84fe491944d031c8ce0698af236080222dd85d601f8a2e88c815e1f189160d6810209d828a15680ca03180de3b98b4217385ee22384ca07e40df0008a2e0698b7601f90fe008815e1f189160d6810203188ce2bc8d8209d8e2e028825e01d898e1568d560d48d9e37090d643690e64028f963c3856603788e236d8e9e05940df36788de20d837e0088e0e1e38afe36c8b260b382e222480de07480ea087820e086892a1429b9d074c002062822e0168662519944e4d99faa0748ccd037c00226380de0b69942198944d037c0de087820e7178fda72142cf2cf99a6087820e7179c866e99b5611d8b6e121832909dc28a0df8b760fe82e6276923e2cc833a1108b263b9407f06980e209d82620b7a4ee2bc8d8201f82e60ee82cd01fced68e082620b7a4ee38b81a628b850223380222dd80e609b82ce23881663a7807e55d42cf093829e041427707781a61758b760b48aa20b3808e09da10a01746030df85fb05f8ed618d45d7101840a38b85d603885fa8e090aa1be45d710285d617ec2562f645d737d87c6175840a28b85fa955891517ec9ba17e800243f82e20fe840a8e0807687ca1868038b3e04986fa5e1879215597b917ed0aa00084c601d86fa293805a17ce38a4d945d71028d42175899636545ef342880e0d745d7102840638b893e24e8af206985b21be45271918acd141c606003446b210876e1e590963ed86c642e993609e445719184690e7d51e771908e04285050c9c1a204440a727289ee18f407f0a28525006c40247b4003000807e01d805a95e91ed000c01a0e7832605a85d6068800101fc0a601f8cce11545e31b18105175c02258d45d3214887e09c45c728a863e360932116dc7c20e944431108d1e0b845a705883a5167c1ca044459b34b82e1165c2b60b84593050a371128c4a20b845874a88d220b8449b0388d22126810d011c3360118279160e44201d44db1dd84d915dddaa8dc4573133810d15ac4ce0b8455f3688a029019f3e097851d156c02205a454b30382e114dc1ae1cd452b2bb8355149c25a25c451f07781d60aa451706882a9143c1d60444507547805e096a3f9140c2620b7891513dc27a6658321136c6b2209420708191d5134c2063d9435f081835d05cc20605c424308188bd07cc20607c41f708181f507ec20607e411309081110b1c2c604442c30b08111133c7aa04440ff03f8111075c1d6044416b05a8111131c8ae04444a3228811108dc236044423f08f8111073c1ce04441c7071811106ec1ba04441bf06f8111070c1c204441cb072811106bc1ae04441570558111058c16204440f703d811106dc1b6044449f286a0a5125c526144448f2e98819088c9c208842e731d82e5122ca9a2e444830088bc911ac99e2cd44630088b0d053c9c605340170088015115c0a65f7443f00885e110cc02258841eb00881e910ac0222d144270088bf1103c022103442300885f1102c0224bc440700896410fec37e2e543f70088c2d0f0c0222d643ab00891010b4c0220b443830088b110dfc02230743770088c090d7c6fe23043571bf86bd0cfc6fe1ad427b1d882790cdc75209e43231d582790c6c6a609e431322682790c3c73e09e430b1d082790b7c69a09e42c722a82790b0c89e09e42bf1cb82790adcb6209e429f2d4827909acb4a09e42671ce827903fc0fe09e411b0468279098c99209e425b1ba8279093c6e609e4247598807e5094227599807e50a41ef471807e45041b348b807e460419f4da91c9061d23201f9185060d1c249b417748d807e46241672a492dd052c0225b4412b1f9830d048c5e6000411f0f7847d03bc2b609940a7059807e03b80a603b801a0c240a701d8426100818636980ee282801a02981824859f0692291be09e812205d40ef10091ee0a1807e492818603b8112047a036576807606e929e12396cd03bc0a6100818601f814a5bb8632067911e40591ee03b91fa7ea84da09e88a604a8b621d6869a5b386222858075067cc5295840ef05980ed061c07e4c58415029c0a6061807e06788c9068c11e044419f029819e061816601f82be0c2419f061807e5bb831248540a706781663a191aa02981a201f82620b082ca15e807637d93160068a461888a1620496cd068ce86029801a0a3851e188419f09c825a0c4858d061c07e43382b5060c63218b9215059c0a6433807e029818205982b642b911a3fe91163ed863232e807e1368a1e3b582b601d801a0988a4e18883228e882ca0a396ce37d902628a96721a28769060c166029807e) (ReplayFast.packedGroup 6 0x39806e0a3862208c80760e883be05f85de32c84ce025844634b406f002806d07ec3120b841d300e8535069c8862178271064c14205c418f0b88eda4c0417f0168041015c57e1c686dd000c002015417b0008c85059c0021a8415b0008fbd053c00208e414b000877d04cc0023da412b000944d049c002529411f00094bd045c00251540eb000941d038c00251440d700094dd031c00246840b3000919901cc0024f240430009365005de763b5401300287a600080120b8800a0108b1601c90fe0a3803204b850605a85de00583de03140730ef804300080120b890fe00280420a340670a382e2010c0763b68d6a05e9d8e3359d9500cc28e1088331005c002002828e43f80121e9807635a9c7a14f85de01c40132a18a6e0028b7699d8b4e1618c723b3400b019800a004a54a28b837e00580321f782de8618a2500cc012019800a9528016093826a0df80a61eda1860988335005c00a01980120df802205b816a29b8a2e0f08b76174840a861836212d80b226580162d38585005cc7a2c98b2a0108971004c40a004800a28b83c2019837e008816a005858600c8a721de8c6a31b83621749bee000863a07e818e19499e5010c00229381fa063976900cc37e0198016161802205b801228b800a0f08b76238852a00ca11a32d403334b8e2e16180222dd83de052847e11c8b9a4a591f612e8102252a109005c02205b801200280660df8b762b594a20fe8d02005803204988e20d58bde04740330df80220f98725005c00a2dd8ad652883fa340837e00880160fb8725005c0160028b762b58012008816e28b83c2019812623883561948129005cb762b594a20d8802205b815e05a801228b8622019837e293951e0b29db60ff848a1fa879a16881f6171842e97685d20a6401300282b600280660df8b76004858631b88e20df8066161801606984a603983c9005c02205b800a0df806634b8e2e28b8b7605380e607780b2043827a1ed895a27e92960aa4013002837e01980161618a2e0f0801232d40170198a2e0df80e287c40130df80661618012008842e2bc800a28b83c22dd8e0a0d38041004c00228b800a0f086222dd81a630594ea238857a16c85aa4a582ca18e8211002c0660df80222dd82e201d855a00280ca00485866a3860203580160699e1a41a815e13680328fc81922ea83c9035c37e01980121618b2a0b88076156800a0329a8e28ba1860b7850223f8335005c37e0198012161800a2dd80d628b801605f9f0a05640d701982e201d855a004800a0329a8e28b837e2dd80d623880e30b7a085035cb762bc94a20fe837e0198012161800a008a1f28038ca63a98115004c3be000837e0b8855a00280ca43f806628b80122208a2660d849660e85126b08ad63508252155a2ce3658b1e23f9a25032c00213f80c713b93c9004c00a0088a2e0df8a262b5836235581a60f3816e2ce855a0198b760a794a20fea382004a1f2365834e34e80c602c8731031c0760b887de04a877618480c9004ca2e0df88e240fa085002c37e17e80221568076019800a031837e28b87de1dd8d560b8858630e8012039810d004c0022cf9a8e36f84fe43590e6187944d002c37e008816e15680760b880662dd8aee035858600283563609dce3b582a1002c0020df802205b801201985862bb855a01d8b760b7a18652883fa04c81a603a83ba0388c86002413300080220f884b212b839e13840eb0008b762bb82de86194a20fea38287c834e0df806616182e2051836215690fe28b87b627e92960388c8604c9de5038cc9e3b540130df806616182e22bb8362156807628b80222dd84fe37d84060f7a3821ed89fa00481e66a382de861814a149a1f232840d700880c70ef83de069407300082e22219455019ca2e1f180d698f80d617580c6008807205b80ea1018d1a1028e2e1f1889213180662dd800223f88de008815e05b8a2e0f0878e02c835a04083ca96b85f60e680d29a1821680d9a3a25c869618e98ad035c5d6031802201c816e03a840a1eb889228b83c213180e2355883603540eb00090fe8098c5901cc07210140cb36f90d63dc80ca0cb82722848bd1037e00a0ab40738e080723b5800203187ae008816a01d90fe01985d62dd80de016894225181de0d780ea28ea05903ac0023168a2e16b9bee08484164d9861626f40df000816a842805a55d9ea217c407328b840a008816e05787ae8e08e2e0198b7680989fa4a58d8236188fe0d680363b580224c886f601c40cb000944e28493c9031c066008842d01fc1de2658355019c40a01d81a62bc80c68618d9634e8362019855a355807e20d87ae032889203740d70358075037ca2e0f080d726380d5032c022069836a2dd8a2e52880b20fe855a01f85d68e0835e25c86f22e6406728b81a601f80c60328af23558b7686194a200080c601f83fa24f893a15681a617586fa43f80764a580de0b88b3e0a983a201980ea15099560879c1503ad8f20879a29037c0761eb88362248a2e)) (q (ReplayFast.packedGroup 6 0x57816e083899e5479db5002c04a002803e036808e01381a671f80ca130841d013c036012820e057816e00f80da1dd804e13f80ca08084c207989b1023cea63b1404f0028036028803e036878e1928ec67229c7e335888272584461f59ad64a19c69012c03e028858600d854a002818d00dc04e00f804a02d80a2043810a036811a00d823256a89dd013c04a02d80a200f80da10889520208211012c0da13e804e220803e0128b6a0238192116404f0368172024819205c803e028804a05180da13e800a116804e040828d013c09200f80da01384d905cc03e028804a03684fa05e848e05c9c9505ec03e03684fa028813e01e8191012c03e03684fa02887d604f807a064804a112817300283d1012c03e03684fa02887d604f807a1ee87da0ab81ea088804a2e09daa05c41031798179037c00a3b390ce08340a30f1800a0a38b3a00f80da188807635a8dbe43a905e028859644c81161778229028c076002828e2ce82d208385de4c5811635280da2218115013c13a05c403f013800a1f2816e057830e036803e028823200d83d201d825e0a388361888d6a0408d9203785de0dc4103547a34e09b8209037c1aa04540a30368232293803e01387ce1eb87ca05b815e0368c5e02880e604082e601792ae2368311028c7ce00f800a1f2830e036828e98f8d920f4821a0878bbd00fc04e00287ce1eb87ca05b815e0c380da1e3829a317831a08c951e80d81f20378d9200fa46a07d403f188828e01d8d6a00f80a235385460ef84d65df41f3013816e1f38c5e05780da002831a08c951e1f2830e07ca00a8d3820b0d6a026293a0360d19e5684487065c741f3036804e057800a0a6831a0a586220a3807635aa5da364820a07da46a07c431b013815e1f38c5e05b810201788da1eb87ca0368232293a1ea0c4c5ae0ee812d0c3c04e005421b32e8219063ccba063430b32e84d10b9ccba0d742e332ea3a5012ccba01240ab32e80a90b7c5720b8409702582e10b6c6d60b840b702d82e105eccba05e42d732e86790b4ccba32c42cf10f82e107accba07a42c732e83f50afc3760b842b710a82e10abccba0ea414b32e8149001ccba00142a732e8c210a8ccba1ec429f32ea2650a6c8920b8428b32e8cad09fcec20b8427734682e109acd060b8426734082e1094cc7e0b8424f32e8ca9092ccba328424334382e108eccba3b5422f1778621086c0067258e1672842174338231030dee69ae80c207d420f08c80d9020e57a08c404f103820e020804d084c4de13c8071083d656092404f036817256a804d05fc3de115864688940572df8ea6015416b71a994e1c69c89015c0561c840db05a80da08f840d04cc40201040fb008828e0758121036c32605a95aa10340d30719ff5033c1de0758321027c6f20708825019e00a01740632b98ada161403b01c8c4604a401700580fa7b0809a0c680621f08066005830e0c280120f2a4128dc803a1e1a58d018c016026830a1f082423458061019c3de005809a0c3830a00487c601980d20908a46326a28604b80da2b9809e02488ce8b480cd036dec204b40d333f812d019c0121f1801602682be0c2812e024a4128dc9de20908d1601940cf5288575027cae64274063904806500dc2020cb8f45005c09a0b082c6133830e0c280128a183ca0058aee0e280927a78902018812e78784423b68e2e00d851d018c09a0c280120c383ca0b180160e284ce024843a1588aee7a788ce8a182661888a662f68062095802e0e58799018c8e60948bda00fa255005c09a0c280120c383ca8a184ce0b082c60af826619f8622024a412055837a018a026005812e78784423b68aaa8e08eda3b58dea01d825e9468d9e77f88f253b96722554017024a026188809e20788165c88eda0058425027dec2024a0263d8869e94da51a8e08a89018c3ae151806204b9ec27948e523b6406378785a283c8061026c7c602480ce034809a004809e03e833e233997a0d2823e0f289968fda0f2802846601740cf0048092027812d013c04e00a803a03340d300a80d9033c9de08c409b03480ce02680db055809e03e40d302687be241833d033c09a02780fa02687c60e98a7665e809e20d8012904823e0f280ce3d88839033c0120f2809a0e98a7e0ff833e23e88ce0368a260a3835a03480ce25c8d9e01d8132822862103ec0121f1807d027cae616d407f04b809216440670e48f2d004c17e1f1817e01b828e1888af6027807e0b58342083844601d8d6a00483560849f1e03e81020ef8d2e1618ece2928e9e3b9820a05a401301b828e188807635a844608380120ad82e23b69d7a7658cde7284013039817e111801208386222bd809e01f806e0d0827a096806634b849a3b38ea614842130b8828e01d8eda35a837275e85de21e8115083c06e3d78d9205f83ba0d0815e037417f2bd809e0e980e601b828e188807e05f82860aa83a20ef838a01d8d6a08385de7b99f4e04580ee184868d083ccb2025837105fcaf602783a6) (ReplayFast.packedGroup 6 0x1c803603b86b2012a2a2413999200f828e014c5da03a404b0048102045403f00281de00481e20458a0200d80ee01180762cea42d004c00a006805e02e804a01684e600d801271f82420998ece71c813671d8e0e0ef9ac20ad9e66050828264f40130028622004804a006805e02e82320a1805a014803603586261398452712a29268e4013002801a01780ba012805a139803e144813e17780120a382be01f405f002804a0149332006805e21182721ac81de16580e609e405f002805201782721ac804a006805a139803671f8ece0778596011405f002805a014803603586264cc805e006404b002805a014803603586264cc801a20d804a07e8272017cc5217a892e024404b01d800a0068206016805200d80d6189898e017811e233804a80f912e0a38dd228a831647b82867d3a38680d404b0028836016805200d80d61899332445911a3ed97623fe804a005899656c8d5693b828e91f8621017c05e002805200d80d64cc805a18987660a380221a08a0e20d80c602c801a139912e16089b63798de2313806225f90f640a83d64004063008801635b8d7614c8fae0c18685017c05200d80d64468ffa8e88621016c0560148bd1015c082006404b0089f420a3403700d804a00940530cb8019012c01a997825210d864a3808052030403700682320b2828619382f9009c232006c1a200680a24d780a200f802615a8162044813a00680ae009856a01d81120628036002805a47b9436163898a037a52900dc02615a806604440270028026028803e012805601780621b786ce0b68276099811201e83be0ec812e00d84aa27f405f0028ada1694057002804a2ce80260158ada01783a5015c0a2198865a0069c4671a8ea6023404b009801a0288056198804a0279c69012c0a200f801201283c9015c026028803e015868615484be026871e1444057028803e0158b7e0f68386026871e0224057028865e009803e006809601286c21f482da015800e0e885fe16f91ba08d8f361bb8f7e49f404b026804a14b8111009c0a200f801a3a1867e018802602d87d218680562df82da17f800e2db8abe033856e01a8236124847a03c80963e083a27989da21d240cf19f87d22df861a2c0871a02582360e8844e16e847a96a40b7009867e00680a2198816a027c27e08b828d009c0a20068b3a0278026198994e1c4808a09a808f0238075009c09e19f801a3a185c20b6826a00385ca08d836e0ec80260ed409f006826601d8b3a023c00a016a65e10591be47b8da628081fd018c0a2196865e0d98ce209d8619012c00a01885a5006c08e012801901edc5a1988655017c40e058404b002808e3d19332035804a06280a207281ae07181ba09c8bd21898c52160911e405973e03e8162017a1ea00280a2023804a07180d62f48626072827231485824468f9e062933244790165cf876e1ff86c624c82f206e81ae3d1805e23687f620d96b60bba29201e809e07784f5027c00a29382622d0832209e8b1a2b68012241837a351407b7a8851a56e9259012c08e035808e0349ff60028f46012827205393322f480da0a38dd659480b5012c4a2012807a19d80ce0bd89f202740db00280a23d19332008807636880f683880da09c40f715a811201e815603f89b1036c04a01e81560ff40d30238019024def2160408f002808e50da2b6002808e024819a44e8b2e028818a03481ae07181ba27d86263148582445911e4489df2405905e0a180da0d6851e212a021036c00a0a1a0ce523a2fa25e81d6147825e23a867e16582dd034c00a02393e1024c00a02380920729435024c4a2023811201e8091033c6761cd40930028b2e50d80f6277408f02384a20c980d2028917a02880d202381ce0e384a226fa4a601992064139992036406700281c206d86b207581de033827a024806669240db1608c3a4158ffa01d80a22628da2452828e0afa0be161408f034808e028831e16340d303480da12881ca012807a046920641399920a189aa03d830227c89de184882a0608c3a160411b07280b5036c08e06182ba03680b604e81ba0a1851e0d68126188855e01d40db02380be0aea2b60029206413999221880a2189813a08d8226036a2da27289f2054a2460de828e0b38aa204d8012955a63e80340db36a81b205d8a4e28088622619206855a162522905241589b63748de20b2828e3ed8ffa59c802204980761a09fa20f58795023c83e28080da062808e15a80de042ca36040c98a01d40df023883e280904e414900a3eda01a77a86c619f80cd036c83e1db8a0202d898648186ca4139052415900a3ed8ffa1fb9dea1e7866a037a2b603640df0c780a1036c00a02881ee485848218880761178da23728d5e56c40b715a850d028c00a07880ea04580a204a840201080b603ba5f6034807102dc4024338041028c1320a181ca80d408f0ac973d013c00a90d404b128859d00fc022048828d00dc60e19b846e1a1400b00f80a200d800a15280de166400b0028036))))) (q (q (ReplayFast.packedGroup 6 0x10c8046095801a06f836a0fc401b003806e0138c3a0ef85e200e400300ca5d241399920008415001c00a0a1a03691a90ce07280aa0288052075801a001801e727405305280aa0578141009c2c2009404f00883de0764023008800d000c12e00040134818011011ca6a004403b835801100dc76e0044033280801100bc0360004027000803a0c9840207281ce067806600980122ce807626391ee48190563fe802b7e88415009c00200480860fa80360279c6d007c662000400b00e80030038012000811601f8a0203a802201d898a369a5d24158ffa0028d5636e80f22ce802d002c01203a8116002807601f8a0297490563fe802603b8dea18f8a2a00c400b01d80122e9800a04a876e045807e280a5d24148fb61e7400b004811601f8a0204c802603b82021fc800a00a8c3a01d801e974828e416802243080460138ba6016812203282c205892f5013c01203a8076045898a007828e01f8a0297490563fe9f8e011800a04c8aaa0bf4047004811601f8a0201da5d24158ffa00980ee007828e37a80ea00a8c920808ea6011803300c80e1011c382118402b000800a20c89f226a8131002c002045813200980ee00287f207280ca30e880e00a81de004807e2808076007a5d20a3905a01190c22ce803d00ac01228080ba41690c20448075002c13200980ee1fc81ca032800204580ea00a800a208801228080760078da6037828e03c8ba635580a500ac00204580ea003802200a802d000c13203a80021ac80120458a0202e90563fe813601d4003004804e1b1811601f812a000876e770404f004811601f8a02402904e0424003004812a1b1896a045807e00980ee08083020bd864e27480024378412402825a4138736907a01e038404338083de191858900bc1de039801500ac01201f8a0201d8b3a9a240270098132004811601f8a0201c802a448905e042401709e8016041402b03f9315004c0ae053811a0a1802a00b81ba00489960d68515004c14e00b81ca052815a004808e90790563fe807600cca42188402f8ad814d00ac02a0a181d1007ce0e003c00e2ce828e01d801e0108116286807e9a280e9007c00e0a383c608b813d003c01e0a3803200380420258076014802e765400f0a3801e00c807618885de35a800e14f809a153401f007828e01d802f35a8621007c05e0a3804e286801e414806220d808601e814a075808200b810d018c28e18885de0428115017c0320148371013c01e41480ce049828e00c80ae01a8012058853a281804e02e92861c2402f00790da2ce8dbe01d401f033812610e97623ed8ba60a38032387805e01a849e022806220d808619f81d604380f6305802e2e1815602f83b2007406b0a3822e010404f01080ce049801601380822b9806a02480c200b815200d804a726406328687a1017c0ae01e8096127403300c83c63558b3a01d8dbe43686220a3813e1778042045809601f849d00cc0c60a380760348d92188803205880b208f82360058062017805211040630a382c201480b5017c0d200ca5521e9806205f805d02cc5860518c3a17780420258a1a02c81d6043826219f827a05986b204a40c7355828e01d80ae00e807a0258a1a1279052974811502dcb7e10685de025804102bc03a010409f0158075020cae603680c2213403b0cb801201e809e01d8216035801a36882320a180822f4811e04080fa189911e07780b617a90c22ce8272031805a03986b20a38ba60aa810602b8635000c03a000416711a8001002c00a0c28001057c00200282e100cc03200040ab02a8001011c00a01141470518001032c0ca000415b0028245055c6aa000415300289f5053c00a50d414b000800a0a441430b5800104fc2d2000413b000800a1e04137991800104bd0b6000412700282c600041230658001047c14a00040070018001046c00a2cb41136608001040e6ca00040ff42b800103ed34200040f700282a600040f355e8001037c2ea00040db0a88001034c002002829d033c0020029581031e03200040c3000800a8d740bb7b6800102ddf6200040b378e800102bc00a0e240a30a28001027c4fe000409b3368001025cbba00040930028ede000408f002948d022c8420004087219800101fc86e000407b21d800101ac00a06640630938001017c24a000405b33a8001015cb3e00040530f48001012cc46000404300281e100fccee000403713a8001006c23a00040130029331000c00a00d801203b81e2006800204a80ea47e8072009c40295e8041000c00a000803e07e8012078811648190563fe905277c904e664898600d80ee009807201d80ea176828e00880160128166188404b2659f8e93b40275d78025000c00a0048002006403f002803600480ee078801a015807200f812a0568c527e1904e045810294a403f0028012045803e26181e2280805601c803603b8076368804a0a382be03a86328588c3a82d8085012c00a03b811607892064139992014807100fc00a00481e20458056) (ReplayFast.packedGroup 2 0x40200191ee000801226190563fe80760158029000c00647b813a00281de07580220028026163803201da5d24139052416900a3ed90c2000921600383ea00b804a00f803a2ce86c6005400f003802200d803237d83de0108646)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  intro h16 h64 h70 h76 h78 h84 h88 h92 h93 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u92 (R u84 (R u76 (zu 27 1 [26,19,11] (by decide)) 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 (zu 27 1 [25,19,11] (by decide)) 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 (zu 27 1 [31,19,11] (by decide)) 76) 84) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31802 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1096,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1096,Z1096⟩,⟨Z2025,(zp false [20,51] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2773,(zp false [20,54,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(m.conC 7 (by decide)),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1222 u20 20),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2198,(zp false [3,17,39] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨Z2871,(zp false [29,33,54] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨Z352,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),Z352,Z352⟩,⟨(R Z1541 u29 29),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨bk45.2.2.1.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u91 91) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1838,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u124 124),Z1838,Z1838⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1139,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),Z1139,Z1139⟩,⟨Z2052,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2052,Z2052⟩,⟨Z2796,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [13,14] [16] 0 0 (by decide)) u78 78),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1313,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1313,Z1313⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1612 93),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1876,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1876,Z1876⟩,⟨(R Z2650 u20 20),(zp false [18,20,29] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1160,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2068,(zp false [29,53] [40] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2822,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u93 Z1494 93),(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2978,(zp false [51,53,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1742,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u91 91) u112 112),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z954,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z954,Z954⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 55 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1194,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨(R Z2100 u112 112),(zp false [53,57] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2843,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨Z333,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z333,Z333⟩,⟨(R u93 Z1515 93),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1782,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z1782,Z1782⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1981,(zp false [17,53] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2750,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z2750,Z2750⟩,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1102,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90) u124 124),Z1102,Z1102⟩,⟨Z2034,(zp false [20,57] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2777,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u84 Z179 84),(m.conC 6 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1226 u20 20),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2202,(zp false [3,18,29] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2878,(zp false [29,39,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z360,(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),Z360,Z360⟩,⟨Z1572,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 61 0 [57,53,45] (by decide))⟩,⟨⟨(R u16 Z781 16),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1850,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1850,Z1850⟩,⟨bk49.2.1.1.1.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1148,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1148,Z1148⟩,⟨Z2056,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2056,Z2056⟩,⟨Z2807,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1317,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1317,Z1317⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2942,(zp false [33,53,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1623 u91 91) u96 96),(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112) u124 124),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u16 Z2453 16),(zp false [9,29,30] [] 0 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨Z883,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1884,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1884,Z1884⟩,⟨(R u84 Z2664 84),(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 53 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1167,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1167,Z1167⟩,⟨Z2078,(zp false [29,54] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2830,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z309,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z309,Z309⟩,⟨(R u93 Z1498 93),(R (R (zp true [21,26,31] [] 0 0 (by decide)) u91 91) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z2995 u90 90) u124 124),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1755,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u84 Z968 84),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u90 90),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1955,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2850,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z2850,Z2850⟩⟩,⟨⟨Z340,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z340,Z340⟩,⟨Z1519,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1519,Z1519⟩,⟨bk109.1.2.2.1.2,(zp false [6,29,33] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112)⟩,⟨⟨(R Z1063 u29 29),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u70 Z1987 70),(zp false [17,57] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2756,(zp false [20,29,53] [] 0 0 (by decide)),Z2756,Z2756⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u78 78) u91 91),Z1110,Z1110⟩,⟨Z2043,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2043,Z2043⟩,⟨Z2781,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z185 76),(zb 62 4 (by decide)),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1258,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1258,Z1258⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,20,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2889 u88 88),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1580,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1580,Z1580⟩,⟨bk45.2.2.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z791 16),(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1858,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z35,(m.conC 10 (by decide)),Z35,Z35⟩,⟨Z1152,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96),Z1152,Z1152⟩,⟨Z2060,(zp false [24,29] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2812,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u70 Z285 70),(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1327,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1327,Z1327⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2953,(zp false [39,51,54] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z478,(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),Z478,Z478⟩,⟨(R u16 Z1639 16),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R Z907 u20 20),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1888,(zp false [3,39] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u84 Z2673 84),(zp false [18,29,30] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 53 5 (by decide)),Z88,Z88⟩,⟨Z1186,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2085,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z2085,Z2085⟩,⟨Z2834,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z323,(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),Z323,Z323⟩,⟨(R u93 Z1503 93),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.1.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1771,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1771,Z1771⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R Z1968 u6 6),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2731,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z2731,Z2731⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(m.conC 8 (by decide)),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1205,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1205,Z1205⟩,⟨Z2175,(zp false [3,6,39] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2859,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z2859,Z2859⟩⟩,⟨⟨Z344,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z344,Z344⟩,⟨Z1533,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1533,Z1533⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R u16 Z729 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1071,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨Z1996,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1996,Z1996⟩,⟨Z2762,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2762,Z2762⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1128,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91) u112 112),Z1128,Z1128⟩,⟨Z2048,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2048,Z2048⟩,⟨Z2785,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2785,Z2785⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1280 u29 29),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2893,(zp false [29,53,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1590,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96) u124 124),Z1590,Z1590⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1866,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1866,Z1866⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1156,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z2064,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2064,Z2064⟩,⟨Z2818,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1377,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1377,Z1377⟩,⟨(R u107 Z2241 107),(zp false [3,29,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2961,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z500 76),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u91 91) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u84 Z925 84),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨bk45.1.1.2.2.2.1,(zp false [9,17] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 54 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1190,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1190,Z1190⟩,⟨Z2094,(zp false [33,53] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨Z2838,(zp false [24,29,53] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z329,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),Z329,Z329⟩,⟨(R u93 Z1509 93),(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1776,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1776,Z1776⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1975,(zp false [17,29] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2744,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2744,Z2744⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(m.conC 0 (by decide)),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1215,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z1215,Z1215⟩,⟨Z2179,(zp false [3,9,51] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z348,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z348,Z348⟩,⟨Z1537,(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),Z1537,Z1537⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk109.2.2.2.1.1⟩,⟨⟨Z767,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z767,Z767⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u93 Z1082 93),(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90) u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2018,(zp false [20,29] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2769,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩,(zb 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 37 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1097,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z1097,Z1097⟩,⟨Z2026,(zp false [20,53] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2774,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z176 76),(zb 61 2 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1223 u20 20),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2199,(zp false [3,17,53] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨Z2872,(zp false [29,33,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z353,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z353,Z353⟩,⟨(R Z1544 u29 29),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z776,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨Z1841,(R (zp true [31,61,62] [] 0 0 (by decide)) u96 96),Z1841,Z1841⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 44 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2053,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2053,Z2053⟩,⟨Z2797,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1314,(zp true [14,35,38] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk113.2.2.2.2.2.1,(zp false [30,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u93 Z1613 93),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,24,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1877,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1877,Z1877⟩,⟨(R Z2651 u20 20),(zp false [18,20,57] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1161,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2069,(zp false [29,53] [40] 1 0 (by decide)),Z2069,Z2069⟩,⟨Z2823,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2823,Z2823⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u93 Z1495 93),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2989,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1743,(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u91 91) u112 112) u124 124),Z1743,Z1743⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z957 u20 20),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,54,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 9 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2101 u112 112),(zp false [53,57] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,(zp false [24,33,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z334,(R (zp true [14,31] [16] 0 0 (by decide)) u96 96),Z334,Z334⟩,⟨(R u93 Z1516 93),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1784,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u91 91),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u70 Z1982 70),(zp false [17,53] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2751,(zp false [20,29,33] [] 0 0 (by decide)),Z2751,Z2751⟩,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 38 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1104,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u90 90),Z1104,Z1104⟩,⟨Z2035,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z2035,Z2035⟩,⟨Z2778,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(zb 62 1 (by decide)),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1227 u20 20),(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2203,(zp false [3,18,39] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2880,(zp false [29,39,54] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1577,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1852,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1852,Z1852⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 47 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1149,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),Z1149,Z1149⟩,⟨Z2057,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),Z2057,Z2057⟩,⟨Z2809,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u70 Z276 70),(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1324,(zp true [14,37,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2946,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1627,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112),Z1627,Z1627⟩,⟨(R Z2456 u64 64),(zp false [9,29,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R Z904 u20 20),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1885,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1885,Z1885⟩,⟨Z2666,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2666,Z2666⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1172,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2079,(zp false [29,54] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2831,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z310,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z310,Z310⟩,⟨(R u93 Z1499 93),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),(zp false [3,39,54] [] 0 0 (by decide)),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1756,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u84 Z969 84),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u91 91),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1964,(zp false [17,20] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 0 (by decide)),Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2852,(zp false [24,51,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z341,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),Z341,Z341⟩,⟨Z1530,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1530,Z1530⟩,⟨bk109.2.1.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) u124 124)⟩,⟨⟨(R Z1064 u29 29),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u70 Z1988 70),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2757,(zp false [20,29,54] [] 0 0 (by decide)),Z2757,Z2757⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1113,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u91 91),Z1113,Z1113⟩,⟨Z2044,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2044,Z2044⟩,⟨Z2782,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u84 Z186 84),(zb 62 5 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1275 u29 29),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2890 u88 88),(zp false [29,51,57] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z372,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z372,Z372⟩,⟨Z1581,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1581,Z1581⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z792 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1859,(zp true [38,41,55] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1153,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1153,Z1153⟩,⟨Z2061,(zp false [24,53] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2815,(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u70 Z286 70),(R (R (zp true [13,31] [16] 0 0 (by decide)) u78 78) u96 96),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1333 u28 28),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2958,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z2958,Z2958⟩⟩,⟨⟨Z479,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),Z479,Z479⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u91 91) u96 96),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z908,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z908,Z908⟩,⟨Z1889,(zp false [6,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2675 u124 124),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1187,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z2087,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z2087,Z2087⟩,⟨Z2835,(zp false [24,29,30] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z324,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z324,Z324⟩,⟨(R u93 Z1504 93),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk45.2.1.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1772,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(zp false [17,20,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u84 Z1018 84),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1969 u6 6),(zp false [17,24] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2734,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 59 3 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1209,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z2176,(zp false [3,6,57] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z2861 u64 64),(zp false [29,30,33] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z345,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),Z345,Z345⟩,⟨Z1534,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1534,Z1534⟩,⟨bk109.1.2.2.1.1,(zp false [6,30,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1072,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1072,Z1072⟩,⟨Z2006,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2006,Z2006⟩,⟨Z2763,(zp false [20,33,53] [] 0 0 (by decide)),Z2763,Z2763⟩,(zb 34 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u70 Z1129 70),(R (R (zp true [13,26,55] [] 0 0 (by decide)) u78 78) u91 91),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2049,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z2049,Z2049⟩,⟨Z2786,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2786,Z2786⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u93 Z1299 93),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2225 43),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1591,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,37,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1873,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1157,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1157,Z1157⟩,⟨Z2065,(zp false [29,39] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2819,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1383 u28 28),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2242,Z2242⟩,⟨Z2962,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2962,Z2962⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [26,31,59] [] 0 0 (by decide)) u91 91) u96 96) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z934 u90 90),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨bk109.1.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1191,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨(R Z2096 u112 112),(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,(zp false [24,29,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z330,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z330,Z330⟩,⟨(R u93 Z1510 93),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u91 91) u124 124)⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1779,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u84 Z1025 84),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u70 Z1976 70),(zp false [17,39] [46] 0 1 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2746,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2746,Z2746⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R u76 Z172 76),(m.conC 1 (by decide)),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1216,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1216,Z1216⟩,⟨Z2180,(zp false [3,17,20] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z2867,(zp false [29,33,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z349,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z349,Z349⟩,⟨Z1538,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1538,Z1538⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨bk107.1.2.1.1.1,(R (zp true [31,55,61] [] 0 0 (by decide)) u96 96),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u93 Z1083 93),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2020,(zp false [20,30] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2770,(zp false [20,51,53] [] 0 0 (by decide)),Z2770,Z2770⟩,(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 38 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1099,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90) u112 112),Z1099,Z1099⟩,⟨Z2029,(zp false [20,53] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2775,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u84 Z177 84),(zb 61 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1224 u20 20),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2200,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2200,Z2200⟩,⟨Z2874,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1554 93),(zp true [22,41,55] [] 0 0 (by decide)),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1843,(zp true [35,37,55] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u70 Z1141 70),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2054,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2054,Z2054⟩,⟨Z2804,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1315,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u93 Z1614 93),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1879,(zp true [41,55,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2660,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z2660,Z2660⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 51 4 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1163,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2072,(zp false [29,53] [46] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2827,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),Z300,Z300⟩,⟨(R u93 Z1496 93),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z2993 u124 124),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1744,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u91 91) u112 112),Z1744,Z1744⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R Z958 u20 20),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1939,(zp false [9,53] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 55 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1196 u88 88),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2846,(zp false [24,39,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z335,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z335,Z335⟩,⟨(R u93 Z1517 93),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u124 124)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u70 Z1984 70),(zp false [17,54] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2754,(zp false [20,29,39] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 39 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1106,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z1106,Z1106⟩,⟨Z2038,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2038,Z2038⟩,⟨Z2779,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z182 76),(zb 62 2 (by decide)),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1254,Z1254⟩,⟨Z2204,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2204,Z2204⟩,⟨Z2883,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z2883,Z2883⟩⟩,⟨⟨Z363,(R (R (zp true [26,31] [16] 1 0 (by decide)) u91 91) u96 96),Z363,Z363⟩,⟨Z1578,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1578,Z1578⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1853,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1150,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u78 78) u96 96),Z1150,Z1150⟩,⟨Z2058,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z2058,Z2058⟩,⟨Z2810,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u70 Z277 70),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1325,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1325,Z1325⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,24,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2947,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z2947,Z2947⟩⟩,⟨⟨Z455,(R (zp true [31,55] [32] 0 0 (by decide)) u96 96),Z455,Z455⟩,⟨(R u16 Z1628 16),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R Z905 u20 20),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1886,(zp false [3,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u84 Z2667 84),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1173,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1173,Z1173⟩,⟨Z2081,(zp false [29,57] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2832,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z2832,Z2832⟩⟩,⟨⟨Z320,(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),Z320,Z320⟩,⟨(R u93 Z1500 93),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(zp false [3,39,57] [] 0 0 (by decide)),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R (R Z2998 u90 90) u124 124),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1768,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u84 Z972 84),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1965 u6 6),(zp false [17,20] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 59 1 (by decide)),Z141,Z141⟩,⟨Z1203,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,6,17] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2853,(zp false [24,53,57] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z342,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z342,Z342⟩,⟨Z1531,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z1531,Z1531⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R Z696 u6 6),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) u124 124)⟩,⟨⟨Z1065,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨(R u70 Z1989 70),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2759,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2759,Z2759⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1126,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u78 78) u91 91),Z1126,Z1126⟩,⟨Z2046,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2046,Z2046⟩,⟨Z2783,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1276 u29 29),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2891 u88 88),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1582,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1582,Z1582⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z793 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1862,(zp true [38,41,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1154,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z2062,(zp false [24,57] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨Z2816,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u70 Z289 70),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1371,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2959,(zp false [39,53,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z485 u12 12),(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [26,31,41] [] 0 0 (by decide)) u91 91) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u49 Z2505 49),(zp false [9,39,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨(R u84 Z921 84),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1890,(zp false [6,39] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2681,(zp false [18,29,39] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1188,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1188,Z1188⟩,⟨Z2088,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2088,Z2088⟩,⟨Z2836,(zp false [24,29,39] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z325,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),Z325,Z325⟩,⟨(R u93 Z1506 93),(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk45.1.2.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1774,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1774,Z1774⟩,⟨Z2522,(zp false [17,20,57] [] 0 0 (by decide)),Z2522,Z2522⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u84 Z1019 84),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1972,(zp false [17,24] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨Z2736,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2736,Z2736⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(zb 59 4 (by decide)),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1210,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1210,Z1210⟩,⟨Z2177,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z2177,Z2177⟩,⟨(R Z2864 u64 64),(zp false [29,30,51] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z346,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z346,Z346⟩,⟨Z1535,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1535,Z1535⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z750,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z750,Z750⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u93 Z1076 93),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2015,(zp false [20,24] [40] 1 0 (by decide)),Z2015,Z2015⟩,⟨Z2764,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z2764,Z2764⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u70 Z1131 70),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u91 91) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2050,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2050,Z2050⟩,⟨Z2787,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z386,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z386,Z386⟩,⟨Z1592,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1874,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1874,Z1874⟩,⟨Z2628,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 48 5 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1158,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2066,(zp false [29,39] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2820,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u70 Z296 70),(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1385 u28 28),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2965,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2965,Z2965⟩⟩,⟨⟨Z512,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z512,Z512⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u91 91) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z936,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z936,Z936⟩,⟨bk109.1.1.2.2.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.2.2.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 55 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1192,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨(R Z2097 u112 112),(zp false [51,53] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2840,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨Z331,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z331,Z331⟩,⟨(R u93 Z1513 93),(zp true [21,37,55] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1780,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1780,Z1780⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u70 Z1979 70),(zp false [17,51] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2748,(zp false [20,24,39] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 61 0 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1217,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1217,Z1217⟩,⟨Z2196,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2196,Z2196⟩,⟨Z2868,(zp false [29,33,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z350,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),Z350,Z350⟩,⟨Z1539,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1539,Z1539⟩,⟨(R u109 Z2328 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1833,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨Z2574,(zp false [17,29,39] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 3 2 (by decide))⟩,⟨⟨Z1091,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),Z1091,Z1091⟩,⟨Z2021,(zp false [20,33] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2771,(zp false [20,53,57] [] 0 0 (by decide)),Z2771,Z2771⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1100,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u78 78) u90 90),Z1100,Z1100⟩,⟨Z2032,(zp false [20,54] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2776,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z178 76),(zb 62 0 (by decide)),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1225,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1225,Z1225⟩,⟨Z2201,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2201,Z2201⟩,⟨Z2877,(zp false [29,39,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z359,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),Z359,Z359⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(zp true [22,41,62] [] 0 0 (by decide)),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z780 16),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1849,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2055,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2055,Z2055⟩,⟨Z2805,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2805,Z2805⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1316,(zp true [14,35,55] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [33,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1618,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1618,Z1618⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1882,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z1882,Z1882⟩,⟨(R u84 Z2661 84),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 51 5 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1164,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2076,(zp false [29,53] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2828,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z308,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z308,Z308⟩,⟨(R u93 Z1497 93),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z2994 u90 90) u124 124),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1754,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨bk113.1.1.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z959 u20 20),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1943,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1943,Z1943⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 57 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1197 u88 88),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2847,(zp false [24,39,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z336,(R (zp true [14,31] [32] 0 0 (by decide)) u96 96),Z336,Z336⟩,⟨(R u93 Z1518 93),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124)⟩,⟨⟨Z1042,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R u70 Z1985 70),(zp false [17,57] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2755,(zp false [20,29,51] [] 0 0 (by decide)),Z2755,Z2755⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 41 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1108,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2041,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z2041,Z2041⟩,⟨Z2780,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(zb 62 3 (by decide)),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1257,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u91 91) u112 112),Z1257,Z1257⟩,⟨Z2206,(zp false [3,20,29] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R Z2888 u88 88),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1579,(R (R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u91 91) u96 96),Z1579,Z1579⟩,⟨bk45.2.1.2.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1856,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96) u124 124),Z1151,Z1151⟩,⟨Z2059,(zp false [24,29] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨Z2811,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2811,Z2811⟩⟩,⟨⟨(R u70 Z283 70),(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1326,(zp true [14,38,55] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2950,(zp false [39,51,53] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z459,(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),Z459,Z459⟩,⟨(R u16 Z1633 16),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u91 91) u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R Z906 u20 20),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1887,(zp false [3,39] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u84 Z2670 84),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1185,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z2082,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z2082,Z2082⟩,⟨Z2833,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z321,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),Z321,Z321⟩,⟨(R u93 Z1501 93),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1769,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R Z988 u91 91),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1967 u6 6),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 59 2 (by decide)),Z154,Z154⟩,⟨Z1204,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1204,Z1204⟩,⟨Z2155,(zp false [3,6,29] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2856,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z2856,Z2856⟩⟩,⟨⟨Z343,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),Z343,Z343⟩,⟨Z1532,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u91 91) u112 112),Z1532,Z1532⟩,⟨bk109.2.1.1.1.2,(zp false [6,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk45.2.2.2.1.2.1⟩,⟨⟨Z724,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨Z1807,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1807,Z1807⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u93 Z1070 93),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1990,(zp false [18,20] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2760,(zp false [20,30,53] [] 0 0 (by decide)),Z2760,Z2760⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u70 Z1127 70),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u78 78) u91 91),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2047,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2047,Z2047⟩,⟨Z2784,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z194,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨(R Z1279 u29 29),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2892 u88 88),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z376 u6 6),(R (zp true [31,38] [16] 0 0 (by decide)) u96 96),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1589,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1589,Z1589⟩,⟨bk109.2.1.2.1.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u16 Z797 16),(zp true [7,35,55] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1864,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1864,Z1864⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1155,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2063,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z2063,Z2063⟩,⟨Z2817,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u70 Z292 70),(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1374,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1374,Z1374⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2960,(zp false [39,53,57] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R u76 Z489 76),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u91 91) u96 96) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u84 Z922 84),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨bk45.1.1.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1189,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2091,(zp false [30,33] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨Z2837,(zp false [24,29,51] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z328,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z328,Z328⟩,⟨(R u93 Z1507 93),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z618,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z618,Z618⟩,⟨Z1775,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1775,Z1775⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u70 Z1973 70),(zp false [17,29] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2742,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z2742,Z2742⟩,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(zb 59 5 (by decide)),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1211,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124),Z1211,Z1211⟩,⟨Z2178,(zp false [3,9,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2865 u64 64),(zp false [29,30,53] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z347,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z347,Z347⟩,⟨Z1536,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1536,Z1536⟩,⟨bk109.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z764,(R (zp true [7,22,26] [] 0 0 (by decide)) u91 91),Z764,Z764⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u93 Z1077 93),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2017,(zp false [20,29] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2768,(zp false [20,39,53] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u70 Z1138 70),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u91 91),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2051,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2051,Z2051⟩,⟨Z2795,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1312,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Z1312,Z1312⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u70 Z392 70),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1596 u29 29),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,24,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,38,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1875,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1875,Z1875⟩,⟨Z2645,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2645,Z2645⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1159,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1159,Z1159⟩,⟨Z2067,(zp false [29,51] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨Z2821,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u93 Z1493 93),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,30,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2971,(zp false [51,53,54] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1731,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u91 91) u96 96),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z953,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨bk109.1.1.2.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 55 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1193,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1193,Z1193⟩,⟨(R Z2099 u112 112),(zp false [51,53] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2841,(zp false [24,30,57] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z332,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z332,Z332⟩,⟨(R u93 Z1514 93),(zp true [21,38,55] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2312 45),(zp false [6,18,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1781,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1980,(zp false [17,51] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2749,(zp false [20,24,53] [] 0 0 (by decide)),Z2749,Z2749⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 61 1 (by decide)),Z174,Z174⟩,⟨Z1221,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1221,Z1221⟩,⟨Z2197,(zp false [3,17,29] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z2869,(zp false [29,33,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z351,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z351,Z351⟩,⟨(R Z1540 u29 29),(zp true [22,38,41] [] 0 0 (by decide)),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1837,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u124 124),Z1837,Z1837⟩,⟨Z2575,(zp false [17,29,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1095,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90),Z1095,Z1095⟩,⟨Z2022,(zp false [20,39] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2772,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2772,Z2772⟩,(zb 37 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
