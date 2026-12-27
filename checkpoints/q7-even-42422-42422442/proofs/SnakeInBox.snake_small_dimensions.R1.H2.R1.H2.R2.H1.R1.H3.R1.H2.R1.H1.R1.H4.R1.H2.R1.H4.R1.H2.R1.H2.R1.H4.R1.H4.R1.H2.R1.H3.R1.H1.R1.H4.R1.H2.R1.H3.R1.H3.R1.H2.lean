import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s29912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 1144014370574942262) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 8265060189303468556360) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 936839992696242214) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111941) (lf 774708756306296856) (lf 110512261111941) (lf 110512261111941)) (node (lf 1974417) (lf 8264979098121896673304) (lf 1974417) (lf 1974417)) (node (lf 114912858317001) (lf 116009885728810) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175177961) (lf 855774093315112996) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268876947) (lf 1008913530458210348) (lf 10268876947) (lf 10268876947)) (node (lf 4362543159) (lf 8855355976573503766558) (lf 4362543159) (lf 4362543159)) (node (lf 1826967) (lf 7010591485112017682440) (lf 1826967) (lf 1826967)) (node (lf 17249034485) (lf 828760191998033970) (lf 17249034485) (lf 17249034485))) (node (node (lf 10551960982613777367054) (lf 1008922877850550356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 9371954890327439704108) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 130849266171916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 918844284810657864) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443753096) (lf 9371900864724097204300) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177963) (lf 114359947362364) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 8265069170114444247064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353737) (lf 129756532932668) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662549) (lf 9002947946860493013028) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546503) (lf 1144014371850010678) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9371720700947792756776) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 8707800026287440527368) (lf 15101272265) (lf 15101272265)) (node (lf 141304358985967) (lf 1044936275599523896) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10805780625) (lf 900803498022076440) (lf 10805780625) (lf 10805780625)) (node (lf 106115691389089) (lf 7822338321638029361206) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315726437) (lf 6789140487533087719438) (lf 7315726437) (lf 7315726437)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 1080980468466057300) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 116009885581324) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538450182222) (lf 6567788577942053109796) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825508373) (lf 7084324430306089467934) (lf 3825508373) (lf 3825508373)) (node (lf 64327135043605) (lf 140746615259144) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 1044926379994873894) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715631349909) (lf 900827140743299136) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 9371954888128416448552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 747687700647411724) (lf 1728715) (lf 1728715)) (node (lf 17248952545) (lf 1098982770468175932) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 1008893187614048286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 8855337977568157040698) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 738671706776043540) (lf 15906676901) (lf 15906676901)) (lf 3375425))) (node (node (node (lf 1122313) (lf 105564056191040) (lf 1122313) (lf 1122313)) (node (lf 1564815) (lf 9371702677753190219800) (lf 1564815) (lf 1564815)) (node (lf 8191291231262545068174) (lf 950352990869733412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 6789203550022498926628) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940559) (lf 878307491728326696) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091763) (lf 8264979101420431556638) (lf 105015777091763) (lf 105015777091763)) (node (lf 679959) (lf 6567788562548890320904) (lf 679959) (lf 679959)) (node (lf 1153056760913526968) (lf 882798990016872490) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1269899) (lf 1008916278633300040) (lf 1269899) (lf 1269899)) (node (lf 69823216705591) (lf 9371810775139363586092) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 93462515236876) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 1071986461069115452) (lf 3326217) (lf 3326217))) (node (node (lf 12282290311) (lf 864785696119324716) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 9371846814931498893376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129453998121) (lf 1062930883168141332) (lf 62129453998121) (lf 62129453998121)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 927843787484020794) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8265069196502723313736) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 140748898172970) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261243017) (lf 878301993096364056) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174653585) (lf 7822284261949826400280) (lf 16174653585) (lf 16174653585)) (node (lf 123709085573321) (lf 1062965521945559082) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175145169) (lf 1062939679261163556) (lf 16175145169) (lf 16175145169))) (node (node (lf 14295408773) (lf 837769597188259894) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 8855446048566051340318) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 882780298319200264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140754267570412) (lf 855781789896507442) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 8191210140627843104918) (lf 1080987066810892384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 8855274924974350483510) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 140750239547404) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 1080973871396290632) (lf 12550774955) (lf 12550774955)) (node (lf 15772262603) (lf 8855446074954330406990) (lf 15772262603) (lf 15772262603)) (node (lf 16175177933) (lf 17181179964) (lf 16175177933) (lf 16175177933))) (node (node (lf 1207006482449645572) (lf 1144003925751349272) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3825623077) (lf 8855446045267516456984) (lf 3825623077) (lf 3825623077)) (node (lf 8855446076609906966728) (lf 17181597756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16443547861) (lf 8781713118765142343716) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 900822190994817082) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 7084387486198430908456) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 738668406630367244) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 140749836877880) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15100813457) (lf 1008889889079164952) (lf 15100813457) (lf 15100813457)) (node (lf 12953526433) (lf 9371954895824997842998) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 765690006005432334) (lf 7852630117) (lf 7852630117)) (lf 3391789))) (node (node (node (lf 882795696851320965) (lf 89620399390744) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11611234469) (lf 1144046256412147824) (lf 11611234469) (lf 11611234469)) (node (lf 129756332400842) (lf 122609505796108) (lf 129756332400842) (lf 129756332400842)) (node (lf 132507192058063) (lf 8707610890496253411364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124972175) (lf 1008895937332641822) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236837) (lf 7822194193255813709854) (lf 7852236837) (lf 7852236837)) (node (lf 102762974708232082422267924) (lf 87970057519112) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17249001657) (lf 140748628918310) (lf 17249001657) (lf 17249001657))) (node (node (lf 119309428007061) (lf 954868685058244672) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575931) (lf 8264961094718503436332) (lf 4362575931) (lf 4362575931)) (node (lf 1663131) (lf 90163980304396) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 1062957271447273532) (lf 3162371) (lf 3162371))) (node (node (lf 1026913085091496068) (lf 819747500822282280) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 8855355991966666555450) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1153011674492731412) (lf 7449944167) (lf 7449944167)) (lf 3506497))) (node (node (node (lf 9740205152082650513412) (lf 112163273441356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040419471) (lf 7379472332187444281368) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 950373881590972452) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 8560090981101837107236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071633) (lf 1144021519011135528) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 8265006123018195828766) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 8781397851398063046664) (lf 974871) (lf 974871)) (node (lf 1153055660596461752) (lf 1071950177185005610) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550660251) (lf 1144024269602144328) (lf 12550660251) (lf 12550660251)) (node (lf 12953575611) (lf 8265042159511796252716) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 1062942977795899404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 140753461166140) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174565) (lf 954857688666898476) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 8855355995265201438784) (lf 15503794375) (lf 15503794375)) (node (lf 16175145191) (lf 1153035863748902932) (lf 16175145191) (lf 16175145191)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 1144016569598197818) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 8855392028460266979400) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1098976176351641650) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174817425) (lf 7600959361861928157208) (lf 16174817425) (lf 16174817425)) (node (lf 123709085573265) (lf 122607492366386) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 8707718976887310499876) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 900827140072210486) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 6862963506918730334248) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 1071931485487333384) (lf 5973385241) (lf 5973385241)) (node (lf 17181868268) (lf 1098976173398392882) (lf 17181868268) (lf 17181868268))) (node (node (lf 10805829785) (lf 1144046257687216240) (lf 10805829785) (lf 10805829785)) (node (lf 1581121) (lf 7600923349557583544374) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1062963868517138444) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1008918476381487180) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 9372026976508780085344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 936856485370658884) (lf 15906480301) (lf 15906480301))) (node (node (lf 1207006484530044932) (lf 878296495940796446) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4094058517) (lf 6715371534432717832222) (lf 4094058517) (lf 4094058517)) (node (lf 8855446076609906933904) (lf 140751650029648) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800631) (lf 1153055656032239652) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560988180) (lf 954865386523361338) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94902964506261946789871642) (lf 7379562412976084877352) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761883) (lf 81367887151116) (lf 761883) (lf 761883)) (node (lf 17249067233) (lf 9002947957855609290808) (lf 17249067233) (lf 17249067233))) (node (node (lf 319523) (lf 774706006990356510) (lf 319523) (lf 319523)) (node (lf 1153027620231119008) (lf 7600923351756606799930) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 801728704534691860) (lf 7852564517) (lf 7852564517)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 92369916657704) (lf 2617368583) (lf 2617368583)) (node (lf 129753983303844) (lf 8264852997332330070040) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 17181696012) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 6789167521225479897124) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 1144003926154002462) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966112276) (lf 6863008537417445982238) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1098997070630109380) (lf 738665109706276872) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443580633) (lf 801734196187250730) (lf 16443580633) (lf 16443580633))) (node (node (lf 7969822190145161576596) (lf 1080969474624847936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 8264979109117012951084) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1044925280483049484) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 1044949469739221052) (lf 3227907) (lf 3227907))) (node (node (lf 10847144912192706764834) (lf 918826692624613416) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377215173) (lf 8855446063959214129210) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 801722101559345172) (lf 16577798375) (lf 16577798375)) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 116561319952468) (lf 110510650499207) (lf 110510650499207)) (node (lf 1581229) (lf 8264916047727113371672) (lf 1581229) (lf 1581229)) (node (lf 53331750412361) (lf 1099000915631702052) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662138960) (lf 828752495416639524) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322675) (lf 7600959365160463040542) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 7674611221371986198536) (lf 1777863) (lf 1777863)) (node (lf 2056435) (lf 7674728333653995716650) (lf 2056435) (lf 2056435))) (node (node (lf 10738679956) (lf 1080976073842098252) (lf 10738679956) (lf 10738679956)) (node (lf 106115691372703) (lf 8265060173910305767468) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441441) (lf 101159096745996) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244303) (lf 1153035866567475262) (lf 3244303) (lf 3244303))) (node (node (lf 57728185999399) (lf 837769595913191478) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8855365002464456196160) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 828752502127525924) (lf 16175145189) (lf 16175145189)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 954868683783176256) (lf 15637749897) (lf 15637749897)) (node (lf 7969930299079227113608) (lf 9372026963314640552008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749317144652) (lf 1098979474886524984) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1006739467) (lf 918841536568459288) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 9371846792941266337816) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724066449) (lf 1071979319209607224) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679253) (lf 8560172045895129923620) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 7600833269868454576168) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 1153025967338799112) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 1153055656971763762) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357598865) (lf 774702708455473176) (lf 88521357598865) (lf 88521357598865)) (node (lf 175926223028284) (lf 9371810780636921724982) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 140753058463756) (lf 1990851) (lf 1990851)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 1008919575893114958) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 950373879711924232) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574799) (lf 140753058922600) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067773902854) (lf 878304192522305566) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7852154901) (lf 8855193846986918133790) (lf 7852154901) (lf 7852154901)) (node (lf 1728707) (lf 828737101985054728) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 7674674288259443916838) (lf 2023607) (lf 2023607))) (node (node (lf 101715094462613) (lf 1080971125435793466) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 8855301938875533361192) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 114359947362316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358904033) (lf 1153055657374416952) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1400995) (lf 900806796556959774) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7527172404258653405242) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 140748226986004) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 100066498052150) (lf 13355786375) (lf 13355786375)) (node (lf 1958059) (lf 7084306412609045069848) (lf 1958059) (lf 1958059)) (node (lf 100949364644900102929465358) (lf 122607895838776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 8560054952304818077732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892837519) (lf 819747502097350696) (lf 13892837519) (lf 13892837519)) (node (lf 34638441930791) (lf 8855256897381701435422) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 8707601867903835865096) (lf 729159) (lf 729159)) (node (lf 17248886969) (lf 7010591503803715354666) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269787) (lf 918844288233209928) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 7600923344060025405484) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 828753594659684364) (lf 1040479) (lf 1040479)) (node (lf 3178761) (lf 140751447654460) (lf 3178761) (lf 3178761))) (node (node (lf 12282306727) (lf 1080956279210246184) (lf 12282306727) (lf 12282306727)) (node (lf 8412670172896167502018) (lf 7600959383852160712768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 828743699323617300) (lf 16577781927) (lf 16577781927)) (lf 3424585))) (node (node (node (lf 84122371432581) (lf 139651064135806) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384593) (lf 7379517368183718068248) (lf 1384593) (lf 1384593)) (node (lf 62127843418185) (lf 116009617293350) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 8707691955289546227748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 927848737165393964) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 9371846796239801221150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 7674647250169005228040) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 8707800044979138199594) (lf 17114816747) (lf 17114816747))) (node (node (lf 1310868) (lf 1080977173353726030) (lf 1310868) (lf 1310868)) (node (lf 140200686117023) (lf 8265096202707324796972) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564909216) (lf 107756703416332) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408153) (lf 8707908152260916215888) (lf 3408153) (lf 3408153))) (node (node (lf 57727112224777) (lf 927841588460765238) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 8855446067257749012544) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 1062939682751217700) (lf 16175145161) (lf 16175145161)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 864793392700719162) (lf 12416524455) (lf 12416524455)) (node (lf 128106595147973) (lf 8855355999663247949896) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 93469226270762) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001391241) (lf 774702703288090648) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953428137) (lf 8855274908481676066840) (lf 12953428137) (lf 12953428137)) (node (lf 123709085573325) (lf 122606955495466) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248952557) (lf 882795691481989156) (lf 17248952557) (lf 17248952557))) (node (node (lf 14295408787) (lf 1080971124496269356) (lf 14295408787) (lf 14295408787)) (node (lf 3825655849) (lf 8265069173412979130398) (lf 3825655849) (lf 3825655849)) (node (lf 2023623) (lf 7674674271766769500168) (lf 2023623) (lf 2023623)) (node (lf 17249034477) (lf 8781478939281100046386) (lf 17249034477) (lf 17249034477))) (node (node (lf 86441664369572064459407374) (lf 1080980469741125716) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325179) (lf 7084387493895012302902) (lf 17114325179) (lf 17114325179)) (node (lf 1892581) (lf 134148203708428) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 927851484065415240) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 127554087092284) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476885643) (lf 1008913529116033048) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 8855364980474223640600) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085524113) (lf 129757338239036) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 1153035864822644772) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 1144021519950659638) (lf 12282224791) (lf 12282224791)) (node (lf 12416524441) (lf 7084369471799921393704) (lf 12416524441) (lf 12416524441)) (node (lf 1843417) (lf 8781587002582412951560) (lf 1843417) (lf 1843417)) (node (lf 9445881521099734106334) (lf 1062950674377441336) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12953329817) (lf 918817896531591192) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744825) (lf 8855392018564662329398) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 738668408241160206) (lf 7852597349) (lf 7852597349)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 107212584542232) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 1144030863249358932) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 14160461836) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 6789149506826970382372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731956871) (lf 918841536971112478) (lf 9731956871) (lf 9731956871)) (node (lf 7852204069) (lf 7379472335485979164702) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400632900) (lf 639585917903945736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 1062940778772791334) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 918839888039215168) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 6863008545114027376684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 765702099425329164) (lf 2056403) (lf 2056403)) (node (lf 17248952513) (lf 140750239547452) (lf 17248952513) (lf 17248952513))) (node (node (lf 774711505958748292) (lf 1080950781652107294) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926090784102505085681668) (lf 9371846811632964010042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 7010501419716539875348) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 107215269789760) (lf 40134926082057) (lf 40134926082057)) (node (lf 1958079) (lf 6715389545532692463640) (lf 1958079) (lf 1958079)) (node (lf 8781650092566125297806) (lf 1004400584444756004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 801730897652367396) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 918841537642201128) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 8855274911780210950174) (lf 101717107957927) (lf 101717107957927)) (node (lf 778263) (lf 747672308961034248) (lf 778263) (lf 778263)) (node (lf 1153056760913395896) (lf 936842186350624810) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1532059) (lf 1008916280780783688) (lf 1532059) (lf 1532059)) (node (lf 69823216705567) (lf 7527172396562072010796) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 855777391849848844) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 1099008059235991612) (lf 3178765) (lf 3178765))) (node (node (lf 15503646887) (lf 900814493138354220) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 7600977398250670227520) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 1098959680723976212) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 954865385248292922) (lf 12416524453) (lf 12416524453)) (node (lf 128107132035269) (lf 8855365006862502707272) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 828760198708920370) (lf 15906726091) (lf 15906726091))) (node (node (lf 6198790635083801870468) (lf 837759151089598488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953395345) (lf 8265006119719660945432) (lf 12953395345) (lf 12953395345)) (node (lf 132505178595529) (lf 1098994318964588586) (lf 132505178595529) (lf 132505178595529)) (node (lf 17248952529) (lf 1071946878650122276) (lf 17248952529) (lf 17248952529))) (node (node (lf 954846693886673028) (lf 878304194132918326) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772715033) (lf 9371954882630858309662) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 936823494652952584) (lf 1777753) (lf 1777753)) (node (lf 17181917428) (lf 882803388063383602) (lf 17181917428) (lf 17181917428))) (node (node (lf 8191210140627843104910) (lf 1080987068958376032) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 9371783759039157452854) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 936856480001851404) (lf 1876131) (lf 1876131)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 1144024266179592264) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 9371954909019137376334) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 1071961175657136190) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887797121270128132100) (lf 1144021517937393688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825623061) (lf 9371954879332323426328) (lf 3825623061) (lf 3825623061)) (node (lf 8265082710607389065360) (lf 17181696060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 9003074047650059616292) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 900827140340645946) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399019) (lf 8264979106917989695528) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777817) (lf 765690004797243404) (lf 1777817) (lf 1777817)) (node (lf 9408965512754617893054) (lf 9002866893062316474424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075617) (lf 1080947483117223960) (lf 15101075617) (lf 15101075617)) (node (lf 17248559289) (lf 9372026953419035902006) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 1062927584633257998) (lf 7315693637) (lf 7315693637)) (lf 3457325))) (node (node (node (lf 1105927) (lf 107212585435160) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 6346391613663047041048) (lf 15906218155) (lf 15906218155)) (node (lf 129756131049668) (lf 129757338238988) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194343) (lf 8781397866791225835556) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 1008913529518686238) (lf 13892722831) (lf 13892722831)) (node (lf 7852236821) (lf 8264916051025648255006) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726246480931749908) (lf 6272631650169745866760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577798329) (lf 8560226090190170095654) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715631349897) (lf 954870336271843392) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 9371765739143089799212) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 855774093314916364) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 1071964470836232252) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 837761899331797032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 8265069188806141919290) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 765693304540315668) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 79791760605869319544422404) (lf 113260637585486) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040386703) (lf 7527046284777389129752) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 1004417077119418404) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 8781451909986754379812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233928) (lf 819749701120606252) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107859607) (lf 8855301933377975222302) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 1153012773199069192) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056315) (lf 1098971775351881770) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 927853686511222860) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 8855337969871575646252) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348696) (lf 1071950177184858124) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326221) (lf 140753863868476) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 1008900884195442732) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 9371864829330008408128) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 747687708834709540) (lf 15638257865) (lf 15638257865)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 900825488254632000) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 9371900862525073948744) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 140749435043890) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454317793767399558) (lf 900809545872900120) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1080969475229286544) (lf 7822320290746845429784) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 132505178595473) (lf 1099000916571226162) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315699) (lf 9002866882067200196644) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 927848737836482614) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 7084324435803647606824) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 1098953083654209544) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 140749434224690) (lf 2089087) (lf 2089087))) (node (node (lf 10805829777) (lf 1144046259834699888) (lf 10805829777) (lf 10805829777)) (node (lf 35738356260921) (lf 7822284278442500816950) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 1098992666072973324) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1080976070419546188) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 950352988990685192) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 140750643003460) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 6862945487022662680606) (lf 7852236851) (lf 7852236851)) (node (lf 8855446076609772716176) (lf 140752455336016) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023667) (lf 765703200144965670) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560988168) (lf 954870335869190202) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550665770) (lf 7600923341861002149928) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007691) (lf 90170691190796) (lf 1007691) (lf 1007691)) (node (lf 17249067201) (lf 1153035866164822072) (lf 17249067201) (lf 17249067201))) (node (node (lf 352291) (lf 819742003264143390) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 828750302298963988) (lf 6778560549) (lf 6778560549)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 107213659177000) (lf 9597689991) (lf 9597689991)) (node (lf 1400999) (lf 8855148807692109463576) (lf 1400999) (lf 1400999)) (node (lf 61028197556239) (lf 116008006680590) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 765702100633337892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 11363716797751540088852) (lf 7084369466302363254814) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 972894631594852500) (lf 7231862342004387381256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443580601) (lf 7010564482205951082538) (lf 16443580601) (lf 16443580601))) (node (node (lf 7969822186296669536392) (lf 1080971125838446656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 9371783753541599313964) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1062939679260966924) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 1062963868517138492) (lf 3252619) (lf 3252619))) (node (node (lf 10847144904496058220550) (lf 927833891879370792) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 9371954898024021098554) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 7010564470111323176980) (lf 15638257863) (lf 15638257863)) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 123158389719136) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417361) (lf 8855211858086892765208) (lf 1417361) (lf 1417361)) (node (lf 62127843434569) (lf 140751649669156) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792527921232) (lf 7010591500505180471332) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 7822320294045380313118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 8560054936911655288840) (lf 2023641) (lf 2023641)) (node (lf 2056427) (lf 8560172049193664806954) (lf 2056427) (lf 2056427))) (node (node (lf 10738679956) (lf 1144026468625399884) (lf 10738679956) (lf 10738679956)) (node (lf 140200686117047) (lf 9371864818334892130348) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345375905) (lf 1062950674377408524) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293455) (lf 1153051259730493502) (lf 3293455) (lf 3293455))) (node (node (lf 57727112241161) (lf 864791193677463606) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 90170691387428) (lf 15638241481) (lf 15638241481)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 1008911879311720512) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 8265069198701746569292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144620) (lf 140749837697080) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 7600977376260437671960) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 140752455139384) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852564565) (lf 8560226089090658467876) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 12416639145) (lf 7822194198753371848744) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 7674728314962298044424) (lf 14564368585) (lf 14564368585)) (node (lf 14093884494345342271550) (lf 855785088431390776) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 106113677910169) (lf 819738704729260056) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028280) (lf 7822320307239519846454) (lf 175926223028280) (lf 175926223028280)) (node (lf 1597603) (lf 1071986461069115404) (lf 1597603) (lf 1597603)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 1080977169931173966) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 1004417075240370184) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324303) (lf 1071986464424575084) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365067) (lf 864780749256523806) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094107685) (lf 9371702681051725103134) (lf 4094107685) (lf 4094107685)) (node (lf 1990867) (lf 74770817318920) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 1153022670817132582) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954929289) (lf 1144016570873266234) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001260109995) (lf 9371810772940340330536) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 127554087092236) (lf 1827019) (lf 1827019)) (node (lf 2105585) (lf 882809985133166652) (lf 2105585) (lf 2105585))) (node (node (lf 1466531) (lf 918821195066474526) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7600959380553625829434) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 6272631656766815633428) (lf 15638241445) (lf 15638241445)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 107214598701110) (lf 11208417415) (lf 11208417415)) (node (lf 1564839) (lf 7379454317788934766616) (lf 1564839) (lf 1564839)) (node (lf 100949364644900102929432590) (lf 14966587452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 8707628904894762926116) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600770206283894702214) (lf 878301994170105896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 9371765731446508404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 8781388844198808289288) (lf 974937) (lf 974937)) (node (lf 17248755897) (lf 8707691958588081111082) (lf 17248755897) (lf 17248755897))) (node (node (lf 3959676955) (lf 927851485340483656) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 7822284272944942678060) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 91263491948556) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 1062977062656868412) (lf 3211529) (lf 3211529))) (node (node (lf 11342766215) (lf 1144006673993547816) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959)) (lf 3391821))) (node (node (node (lf 92918464454789) (lf 734173610880778264) (lf 92918464454789) (lf 92918464454789)) (node (lf 1974441) (lf 8855256894083166552088) (lf 1974441) (lf 1974441)) (node (lf 62128917192781) (lf 122606687060006) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 8781478931584518651940) (lf 16175194345) (lf 16175194345))) (node (node (lf 46730922074131) (lf 954857689941966892) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 7600977379558972555294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 8560090965708674318344) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 8707908131370195288106) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 1144027565989544014) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 8855392013067104190508) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564843680) (lf 114354578489356) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424537) (lf 8781713142954398154832) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999369) (lf 954863186225037366) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 9371954901322555981888) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145129) (lf 1098968479770247204) (lf 16175145129) (lf 16175145129)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 900822189719748666) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035271) (lf 9371864833728054919240) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 1044928582776586282) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611218065) (lf 7379562404179991855128) (lf 11611218065) (lf 11611218065)) (node (lf 132505178595533) (lf 950367284923760682) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177937) (lf 936838887815741476) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268876933) (lf 1144008874291871788) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 8855364983772758523934) (lf 3825655833) (lf 3825655833)) (node (lf 1630359) (lf 1153022668803866632) (lf 1630359) (lf 1630359)) (node (lf 16846332141) (lf 9002839868166017318962) (lf 16846332141) (lf 16846332141))) (node (node (lf 105014166282391) (lf 1080980471888609364) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 7379535399074901999670) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 17180360716) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 954873081829687368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302231115) (lf 9372026965513663807564) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 129753110380604) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 1080953530968047640) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 8855392002071987912728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178546321) (lf 130856849883196) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007253) (lf 8707908128071660404772) (lf 2007253) (lf 2007253))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 8264961092519480180776) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 9002947931467330224136) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099733975230) (lf 1071957873766400056) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100813465) (lf 927825095786348568) (lf 15100813465) (lf 15100813465)) (node (lf 17248559295) (lf 9371900852629469298742) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 7674584203072756809742) (lf 7047258181) (lf 7047258181)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 107212987195422) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 1080987065535823968) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062963875027697860) (lf 14965768204) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 747687702123823140) (lf 16175194347) (lf 16175194347))) (node (node (lf 113809185431687) (lf 927848736225869854) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852204053) (lf 7527046288075924013086) (lf 7852204053) (lf 7852204053)) (node (lf 102762089264516544363790356) (lf 7674485120582419595272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896681) (lf 1071947978161750054) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126002723126591642) (lf 7084369473998944649260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 801730896981164044) (lf 1728667) (lf 1728667)) (node (lf 17248952545) (lf 936856480001851452) (lf 17248952545) (lf 17248952545))) (node (node (lf 1026915284316102818) (lf 1144001176435408926) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681079912863791333380) (lf 7600977394952135344186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7674584206371291693076) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 9740061028098481635332) (lf 109962102702152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1958031) (lf 6862963498122637312024) (lf 1958031) (lf 1958031)) (node (lf 8781650092566125265038) (lf 116009483075620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 7010564478907416199204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 1008913530189774888) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957911) (lf 9371783745845017919518) (lf 101717107957911) (lf 101717107957911)) (node (lf 974919) (lf 7674593206973476683784) (lf 974919) (lf 974919)) (node (lf 1108019664322756792) (lf 1044928579018129450) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10671579283) (lf 1080973874818842696) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 7600959372857044434988) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 936842186350477324) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 140753326932028) (lf 3195149) (lf 3195149))) (node (node (lf 8486322021408760414342) (lf 918828891647868972) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 7822338327135587500096) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 140747420958740) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 1008908580776837178) (lf 11342749833) (lf 11342749833)) (node (lf 114912455598217) (lf 9371873840927309676616) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 97867272781874) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379382255801213173892) (lf 878304192119652376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174817449) (lf 8855301930079440338968) (lf 16174817449) (lf 16174817449)) (node (lf 114912858284177) (lf 140751649718314) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818464107210014928) (lf 1098968476816998436) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 864791194952532022) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 9372026940224896368670) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 1044909887320457224) (lf 6510288981) (lf 6510288981)) (node (lf 17181917420) (lf 1062947375842558002) (lf 17181917420) (lf 17181917420))) (node (node (lf 8191210140627843072142) (lf 1144037461594194016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 7379562420672666271798) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 140750642249740) (lf 1925351) (lf 1925351)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 15772115115) (lf 927853683088670796) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 8855446078252865290324) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1098982773421408318) (lf 15906676941) (lf 15906676941))) (node (node (lf 1207006484530044938) (lf 878294296917508126) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 7852204083) (lf 9372026936926361485336) (lf 7852204083) (lf 7852204083)) (node (lf 8855378520966094717072) (lf 1004417078864248894) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800691) (lf 1153051257985663012) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330428896601853558792) (lf 918841538850160698) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 8855274917277769089064) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 78069352218636) (lf 761931) (lf 761931)) (node (lf 2105599) (lf 1153025970560024632) (lf 2105599) (lf 2105599))) (node (node (lf 8265006124671624741008) (lf 1143997877900525592) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695649) (lf 7379562422871689527354) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693605) (lf 140747018305550) (lf 7315693605) (lf 7315693605)) (lf 3391797))) (node (node (node (lf 1006706695) (lf 89620802043934) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 7084261376612771282968) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332400836) (lf 130856849883148) (lf 129756332400836) (lf 129756332400836)) (node (lf 140203907735759) (lf 1153012775078117412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480971) (lf 1080953531370700830) (lf 10671480971) (lf 10671480971)) (node (lf 7852040213) (lf 8855211861385427648542) (lf 7852040213) (lf 7852040213)) (node (lf 119311307415701) (lf 6567779555349635563528) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985321) (lf 1153035864956862502) (lf 17248985321) (lf 17248985321))) (node (node (lf 6789122479188201341064) (lf 1008911880586788928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094124077) (lf 7084387488397454164012) (lf 4094124077) (lf 4094124077)) (node (lf 1126021966727823514) (lf 882795691481792524) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3195139) (lf 1098986069003108412) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 864783497096069160) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8855364999165921312826) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 7010528441314304147476) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 113262785069134) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583311) (lf 7600833261072361553944) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412365) (lf 1062972118612672548) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 9002812838871671652388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 837764099630121004) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 9371810767442782191646) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 765686707470549000) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 140748897353770) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550627467) (lf 954875284275494988) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117051) (lf 7600977387255553949740) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348688) (lf 140748897206284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 1153029269497610302) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241189) (lf 1080958478233501740) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 7822347334334842257472) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 765702107344224292) (lf 15638257833) (lf 15638257833)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 918839886764146752) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035209) (lf 8855446071655795523656) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 101165807665208) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399556) (lf 900827138058944536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 122607895019576) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 1153025969217847332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 954863187500105782) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 7379472340983537303592) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 140746615652360) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902529118) (lf 8707718984583891894322) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12953329823) (lf 711652313672171544) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047702584) (lf 8265006136212335362102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 140751447654412) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1144026465202847820) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 116007604027400) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1044949473497514064) (lf 1957999) (lf 1957999))) (node (node (lf 1215988393071165446) (lf 878301993499017246) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3422855189) (lf 7084306415907579953182) (lf 3422855189) (lf 3422855189)) (node (lf 696403) (lf 140753462091886) (lf 696403) (lf 696403)) (node (lf 2089207) (lf 8560090982201348735014) (lf 2089207) (lf 2089207))) (node (node (lf 10330573028832560971784) (lf 1008908582051905594) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665754) (lf 7822284270745919422504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 93469226123276) (lf 614427) (lf 614427)) (node (lf 17249067249) (lf 1153049060304551992) (lf 17249067249) (lf 17249067249))) (node (node (lf 1351843) (lf 837756401773658142) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 87970862825492) (lf 15906709733) (lf 15906709733)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 94568939913260) (lf 10134560903) (lf 10134560903)) (node (lf 1564843) (lf 6346436649659320827928) (lf 1564843) (lf 1564843)) (node (lf 100949364644900102929465414) (lf 122605076447246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 7010528450110397169700) (lf 17114718443) (lf 17114718443))) (node (node (lf 113810124955783) (lf 774711505823563816) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 7674584199774221926408) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443449529) (lf 8707664936990316838954) (lf 16443449529) (lf 16443449529))) (node (node (lf 7969822190145161576584) (lf 1144019869408149568) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244511) (lf 7379562415175108132908) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 1071946878649925644) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 1071971067906097212) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 954855489643642920) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 9372026955618059157562) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 9002812830075578630164) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 131954482741360) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974445) (lf 9371720692151699734552) (lf 1974445) (lf 1974445)) (node (lf 62128917192783) (lf 140752454975524) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 7231952429390097743908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8265042151815214858270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 1153014972222357512) (lf 1777815) (lf 1777815)) (node (lf 2056379) (lf 1153029268155433002) (lf 2056379) (lf 2056379))) (node (node (lf 1310874) (lf 954876383787122766) (lf 1310874) (lf 1310874)) (node (lf 12953575583) (lf 7822347323339725979692) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 140749836845068) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326223) (lf 1153052359242137662) (lf 3326223) (lf 3326223))) (node (node (lf 31338833158153) (lf 900819990696493110) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 8855392024062220468288) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 855774099891798052) (lf 15638241449) (lf 15638241449)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1080969473349779520) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 8855365009061525962828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 104464342564924) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885804043) (lf 954852741401444376) (lf 2885804043) (lf 2885804043)) (node (lf 837769598262853778) (lf 7822338305145354944536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 116012436029500) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007283) (lf 8707800041680603316260) (lf 2007283) (lf 2007283))) (node (node (lf 10671546515) (lf 1080963977066709046) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 8264916056523206393896) (lf 12416639129) (lf 12416639129)) (node (lf 1777877) (lf 8707745983091911983112) (lf 1777877) (lf 1777877)) (node (lf 115457101795695841518534718) (lf 882806686598266936) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954585) (lf 837753103238774808) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223011896) (lf 8265042165009354391606) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 140753326931980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 1144027564714475598) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 116009482878988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 140753461575790) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731956875) (lf 878307491057238046) (lf 9731956875) (lf 9731956875)) (node (lf 4094107669) (lf 6715389548831227346974) (lf 4094107669) (lf 4094107669)) (node (lf 1728659) (lf 882780298318807048) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 855775192826740774) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462601) (lf 1144021520219095098) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 8855337967672552390696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056415) (lf 129753110380556) (lf 2056415) (lf 2056415)) (node (lf 2105569) (lf 1044939574134423612) (lf 2105569) (lf 2105569))) (node (node (lf 1351717) (lf 927828394321231902) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7822320309438543102010) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6567779561946705330196) (lf 16443613413) (lf 16443613413)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 102265521307706) (lf 13356032135) (lf 13356032135)) (node (lf 1368207) (lf 7600815246673852039192) (lf 1368207) (lf 1368207)) (node (lf 131405666967695) (lf 122608298491966) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 8781415881189735350308) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 878304193193394216) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 7084387480700872769566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 9002749773083725561864) (lf 729111) (lf 729111)) (node (lf 15638143161) (lf 1153022671085568042) (lf 15638143161) (lf 15638143161))) (node (node (lf 1302683) (lf 927851487487967304) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 8265006130714777223212) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 801734195516096524) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 1071984262045827132) (lf 3227913) (lf 3227913))) (node (node (lf 100616656707719) (lf 819749699845537836) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1153022669609173012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055))) (node (node (node (lf 110510650499205) (lf 878288798956634136) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581201) (lf 7084387477402337886232) (lf 1581201) (lf 1581201)) (node (lf 62128917192777) (lf 950357389318963242) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952559) (lf 9002839860469435924516) (lf 17248952559) (lf 17248952559))) (node (node (lf 5704425491) (lf 954870334929666092) (lf 5704425491) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 7822338308443889827870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 9002812823478508863496) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 1153049059365027882) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399830) (lf 1144027568137027662) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911309471) (lf 9371900847131911159852) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 127550328635404) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1153052360450097232) (lf 3522841) (lf 3522841))) (node (node (lf 11342766245) (lf 1008906381753581622) (lf 11342766245) (lf 11342766245)) (node (lf 99135164195684672269221896) (lf 9372026958916594040896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638012073) (lf 140748495519780) (lf 15638012073) (lf 15638012073)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 918836588229263418) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614601) (lf 7822347338732888768584) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1062942981286101034) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261177481) (lf 819744752580083736) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174653609) (lf 7600923333064909127704) (lf 16174653609) (lf 16174653609)) (node (lf 114912858316945) (lf 1044951123436044330) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248952553) (lf 1044925280483246116) (lf 17248952553) (lf 17248952553))) (node (node (lf 14295441557) (lf 1144021519279570988) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558569) (lf 8855392005370522796062) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023575) (lf 855758700152324104) (lf 2023575) (lf 2023575)) (node (lf 17248985325) (lf 1153022671622438962) (lf 17248985325) (lf 17248985325))) (node (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 8264979114614571089974) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1062953972912341004) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 1008916277358231624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893214411) (lf 8855392031758801862734) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 134151156957244) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206988890263601156) (lf 1080971123154092056) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4094107699) (lf 9371900836136794882072) (lf 4094107699) (lf 4094107699)) (node (lf 132506252353681) (lf 134155384815676) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443547861) (lf 8781695104366632828964) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 878307492936286266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 9371765736944066543656) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 8781695088973470040072) (lf 1777865) (lf 1777865)) (node (lf 9445881521099197104318) (lf 1098979471933276216) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12953329809) (lf 954846693550620696) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744801) (lf 8855446061760190873654) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258149) (lf 8707601871202370748430) (lf 7047258149) (lf 7047258149)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 107214597963811) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 1144037460319125600) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114362968260804) (lf 116012436029452) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 7674593222366639472676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671497359) (lf 954870333990141982) (lf 10671497359) (lf 10671497359)) (node (lf 4093943829) (lf 7600833264370896437278) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726248130400632852) (lf 7674512142180183867400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896633) (lf 1098969576328626214) (lf 16577896633) (lf 16577896633))) (node (node (lf 119307280490633) (lf 927848738507571264) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227823600260169882) (lf 7822239236948668891180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 828752495148040204) (lf 2056395) (lf 2056395)) (node (lf 17248821441) (lf 1044942872669356092) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412490009117514285188) (lf 774711504548495400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 7822338323837052616762) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845)) (lf 3473729))) (node (node (node (lf 9740205143286557491204) (lf 109964250185800) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819193999) (lf 7084324427007554584600) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 122606552842276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 7674647265562168016932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026940553) (lf 1080971124227833896) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669491) (lf 7379562407478526738462) (lf 135802102669491) (lf 135802102669491)) (node (lf 581655) (lf 8707610875103090622472) (lf 581655) (lf 581655)) (node (lf 1153056760108089528) (lf 1062942977796046890) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10671579275) (lf 1144024267454660680) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 7822320301741961707564) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 1044928579017981964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 1099009158747635772) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 927836090902626348) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 8265060184905422045248) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 1153025968144105492) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 1080966174814896186) (lf 15637749925) (lf 15637749925)) (node (lf 128107668906181) (lf 8265096218100487585864) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 855781796473192498) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454313395251101828) (lf 864780748853870616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174620817) (lf 9371810764144247308312) (lf 16174620817) (lf 16174620817)) (node (lf 132506252353743) (lf 116010422599730) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662515) (lf 140748494700580) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080579607) (lf 878307492667850806) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 6715389554328785485864) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 1062924286098374664) (lf 5973385289) (lf 5973385289)) (node (lf 16779215084) (lf 1071954575231516722) (lf 16779215084) (lf 16779215084))) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751548574) (lf 7527136373262611120182) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990887) (lf 1044949469739221004) (lf 1990887) (lf 1990887)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 954875280852942924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 9372026969911710318676) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 140750240350270) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 774708756708950046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094058533) (lf 6346436652957855711262) (lf 4094058533) (lf 4094058533)) (node (lf 8855446076609906966672) (lf 1099000918584492112) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 1153052357497307172) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573011789929414664) (lf 927848738104918074) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 9371783751342576058408) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 1062927584632881164) (lf 1007709) (lf 1007709)) (node (lf 17249067249) (lf 7674728341350577111096) (lf 17249067249) (lf 17249067249))) (node (node (lf 303139) (lf 756691608480841758) (lf 303139) (lf 303139)) (node (lf 17248559265) (lf 7527136375461634375738) (lf 17248559265) (lf 17248559265)) (node (lf 7852564549) (lf 738678309751390228) (lf 7852564549) (lf 7852564549)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 107212988088350) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 7379409281792660979736) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 17181597708) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 6567806592340562624548) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124955787) (lf 1080971123556745246) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363464596172407341076) (lf 9371720695450234617886) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134704470204565) (lf 6789140484234552836104) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985273) (lf 8781695105466144456742) (lf 17248985273) (lf 17248985273))) (node (node (lf 7969714099905612644488) (lf 1008913531800387648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575917) (lf 7822257251347178405932) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 936838887815544844) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 140750642249788) (lf 3219847) (lf 3219847))) (node (node (lf 10846928731713944436742) (lf 900812294115098664) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 112713432342661) (lf 8855392020763685584954) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 6789203541226405904404) (lf 16040927463) (lf 16040927463)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 116559172468820) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417385) (lf 7822194189957278826520) (lf 1417385) (lf 1417385)) (node (lf 62127843434573) (lf 1071979317867429924) (lf 62127843434573) (lf 62127843434573)) (node (lf 1657386792662171728) (lf 1153019372147982372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3422724115) (lf 878304193461829676) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841239) (lf 7527172388865490616350) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827033) (lf 7231889363602151653384) (lf 1827033) (lf 1827033)) (node (lf 2089211) (lf 8707718980185845383210) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 1008918479804039244) (lf 10805797013) (lf 10805797013)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 97860561813516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 8781587032269226901566) (lf 3211535) (lf 3211535))) (node (node (lf 31338833174537) (lf 1144008873016803372) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 8265069192104676802624) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 801730904363253796) (lf 128108608430249) (lf 128108608430249)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 927847086018904128) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 9371954905720602493000) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 855785095008075832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 918823944382414872) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 8855337958876459368472) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 1004407182856798264) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 7674728330355460833316) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 954870335600754742) (lf 10671562903) (lf 10671562903)) (node (lf 12953526455) (lf 7527046293573482151976) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 7674701293364533772296) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902398014) (lf 1153025970157371442) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15100813471) (lf 756688309945958424) (lf 15100813471) (lf 15100813471)) (node (lf 1441187619047702584) (lf 8855301946572114755638) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1062977062656868364) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 954876380364570702) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 122604673794056) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 140751448309840) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1216014781350232070) (lf 837759151492251678) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 7852154917) (lf 8264898036627138740254) (lf 7852154917) (lf 7852154917)) (node (lf 1745107) (lf 738665108095467528) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 828753594928267302) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 1008913531397734458) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 8265006128515753967656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 10737909772) (lf 1007643) (lf 1007643)) (node (lf 17249067201) (lf 9003074058645175894072) (lf 17249067201) (lf 17249067201))) (node (node (lf 1368227) (lf 864777999537930270) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9371810782835944980538) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1098966279941685268) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 107213927612460) (lf 11208302727) (lf 11208302727)) (node (lf 1400975) (lf 6715371531134182948888) (lf 1400975) (lf 1400975)) (node (lf 100948774286038799349235726) (lf 950352989795991572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 7674611236765148987428) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 878296496611885096) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 8264961087021922041886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 8560027915313891016712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248887001) (lf 828755793951522858) (lf 17248887001) (lf 17248887001))) (node (node (lf 7969822190145161560200) (lf 1144021520621748288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956091) (lf 7527136367765052981292) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 140748494503948) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 1098992666072973372) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192639614982) (lf 1008898685172187176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1153019371074240532) (lf 16577847527) (lf 16577847527)) (lf 3342661))) (node (node (node (lf 110512261111943) (lf 139648916652158) (lf 110512261111943) (lf 110512261111943)) (node (lf 1581225) (lf 7084369463003828371480) (lf 1581225) (lf 1581225)) (node (lf 53331750395977) (lf 950352991003951142) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194349) (lf 7674674287159932289060) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 918841537910636588) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8855337962174994251806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 801715504489578504) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 8560226092389193351210) (lf 17114816755) (lf 17114816755))) (node (node (lf 1261716) (lf 1008919579315667022) (lf 1261716) (lf 1261716)) (node (lf 17114341567) (lf 8265069181109560524844) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976446263456) (lf 104457765879820) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375385) (lf 8707800059272789360708) (lf 3375385) (lf 3375385))) (node (node (lf 57728185999397) (lf 918834389206007862) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 936838893184614436) (lf 128108474212521) (lf 128108474212521)) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 1144019868133081152) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769480) (lf 8265096220299510841420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429720636300764741676) (lf 107762877497404) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476787339) (lf 954870333587488792) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 8855355973274968883224) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178579089) (lf 122609505796156) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662549) (lf 8781587017975575740452) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 8855211866882985787432) (lf 12953526441) (lf 12953526441)) (node (lf 14564368537) (lf 8560226073697495678984) (lf 14564368537) (lf 14564368537)) (node (lf 141304358985975) (lf 936849882932019256) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 106113677910161) (lf 864774701003046936) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575609) (lf 9371846809433940754486) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 140748226936846) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 1008922874427998292) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 122606552645644) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666995278) (lf 140753864228980) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113809185431691) (lf 900809546275553310) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852236857) (lf 6862963501421172195358) (lf 7852236857) (lf 7852236857)) (node (lf 1744981) (lf 936823494652559368) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 882796790993616934) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954912905) (lf 900825489529700416) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 8855446054063609479208) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826971) (lf 17181179916) (lf 1826971) (lf 1826971)) (node (lf 2105537) (lf 1062953972912341052) (lf 2105537) (lf 2105537))) (node (node (lf 3020234789) (lf 954849992085504030) (lf 3020234789) (lf 3020234789)) (node (lf 46734412161093) (lf 8265042167208377647162) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 6789140490831622602772) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 107214867136570) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1958055) (lf 8855193843688383250456) (lf 1958055) (lf 1958055)) (node (lf 8781650092566125297862) (lf 17181696160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 1153014974101405732) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 864783498371137576) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407757334) (lf 7379535385880762466334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974931) (lf 1153011673687425032) (lf 974931) (lf 974931)) (node (lf 1153056760913527000) (lf 855777391849996330) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1269907) (lf 954873085252239432) (lf 1269907) (lf 1269907)) (node (lf 34638576148511) (lf 8855301941074556616748) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 828755793682972684) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 140753058463804) (lf 3293449) (lf 3293449))) (node (node (lf 127005875314855) (lf 837764098355052588) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 8855337980866691924032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 855765297222090772) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 110511187370117) (lf 774702701744513048) (lf 110511187370117) (lf 110511187370117)) (node (lf 1974465) (lf 7379535382582227583000) (lf 1974465) (lf 1974465)) (node (lf 12396716465226540220488) (lf 950360687853895722) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194321) (lf 1153022670682914852) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704458261) (lf 1008900885470511148) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 8265060166213724373022) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 828737102253850632) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 1153051258388316202) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399822) (lf 1008922875703066708) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866551) (lf 8855446056262632734764) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 129749620326412) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 101716168335525) (lf 1080963975791640630) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 7600977402648716738632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 91270203015206) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3edc31986830e150a6668582db05c633941708d1705aa089466a81af00760a64678823305ca1e2c41782218f2a1e7c11042e59a1608942d48cd485330b6c1718ce505aa40dc1128cd50076342c0d7825904ae348c66285cd00a2075c3ca882f0f1616a20e8cd0b05b60b8c67282e11a2e00dc14c82e705ca0b540dd822519aa06bc69085ad048216c43c5878f105e20ac3ca879f1032088465f8cf103a2346c21d82591a46180430f41d185aa0edc663822b03a1331e685822519aa133c81d41d1844a33540d78045004a012c0e881d70b72172c68f45b1844a33542d88d0b044a335412085a98b520b246638d1ea07b3f6c3c5503983761a3c1504fff83761a4c15047d58fe61f52692d0170f1516a61128cd50b4e06bc2d446e98376161c15045a983821ba42d4474f87d2107a2d4c1ed19c900de81b822519aa06bc3a782d505c6339401b85a91a3e169c2e581ed03823ffc3c545a98b52331e3698d24806f06ec1128cd5006e331c0798fe9207140ee1648d2483a3089466a81af187230ec1ef84031a3e172c0f681d0a06f342c1128cd5047e32fa110c32b0442087c2bf800503ad40ce301861e8c37199430d503187d60092817c09b015d1e861da84c1078d1d3e0dd822519aa0a7c14e868f01e634941668cc68e97089466a85b1806632fa2bec099014d0b6e0dd82db05421a3c2d48d2485b708940798fcc843b026c1128cd51a2e06bc10e821f0656342a10ec21d19ca1e843a787970f16089466a80331a2e089466a81af0b5234942d88f7f0afa074416a82db19f206ec3478f811f9916c61128cd503d207b468186d31a3d16a6112903719a908763c5821d044a335401981b7205e347c2ea903119f216c47bf90331a3616a4690903903ce1a3c31585b50bfe1b4420c83b91f2916a61da822519aa1e2c0198f7f03ce20543e786030e9610ec2d48663078a34941f885b70bfd40ce11282510baa06dc1128cd5206640e669290378592342a81ac6750bfd16c61128cd50b5a16c42d98d211a4a346c819c68f076e3e52818c22519aa0abc685502f8f16089466a80330b4e3dfc0fb86e91a05017602e81e4a05b01147db46e9836e089466a8d0b1f9a0abc1648cf91a4a0b8c3478f808dc31b8427986e8901f20ac407416b82da05ac012502b86d20cf23b2c8310ec940a63d187531fa51d263a480068e9b1d34003502790562062812c3b50b5e13041e44f83836a3e0a3bec4410a991d5e3ab877ca047151c224461b8c02172430d41c9836a072230dc61b0b0220544178802839316ec0e450218b82407e0da81c887c30edc1f0474b8c0606cc3a5501d8b8a406e0da81c48e97026c21d874a9fbb06d47ee501981e63fa23a5c61d102a1d2c3cf8222a02f20bc3ca4809836a011c2e381c88b5316a421d861e8f3310cc05747538ea61e623aac5810eaa202280ac6030441404e304860b0a994046349870e839706d42e2868f03960034150500f8f2e403641887a0a017058c1a05009836a072a803cfdb0ec540161db80470b8e0f72801c3b7008e171c1ef5001836207427ffc74b0f2a07427f5c1b50b7607127edc82f0f3d089611281b51fb508960da824f049234846858cbf19e23fac1128d1b0b8e09bc0e44ffd876e0f840128ffb885611227fcc01507d6042c7fbc529083d3fd67d981769fe702bc7f8c81b0ed31fcc3b44fef8a3613527f6c7671fb320ac3e94225997e00d41278d21087616ac1da8d0b049233c47f5809b0c0606cc11881b504de07242c385c51a4a187c40a88190e961d4c3cf87d3044a0f24193832d098233e47ec8cc69fd7026c30181b3046206d40068027008e010c68d8cc7076a16ac21d80af0ec61d9c3a587530f3e1f4c11283c9064e0cb42608cf91a4a3fa634782a29fcf026c11e80ae838706d40e14fe5836a011c2e381c69fc720647f0c82b0f1d3f7e30980a5045d3f6e7ed8cc71fbe340c10581c50b8a34941658d0a9fbf0af46854fdd8b8a1a3c151800d03953f6e02181c30396082c2e28d031a4a0afc6854fd981e60a8a403c753100e16027ebc79f105e20527eac5190aed3f4e0d9805103a53f4641b877e9f9f16fc3844fcd99aa342c1638cc69f933f347e4847908d628ea7e6cfc9145211bc5114fcb8376057c0b182a29f9328b4519847314413f1e02785cb03a53f16052854c8947157429084a30aed3f0e00c80090b860f7a060c0c11f7d3f062ae85230e8a15e27dfc15d030d103e2af8fa28807103c20185089f7b183c3304fbb868a3ee637f86fd0b3910860b2818f02ce009220dc42109e2106a7dbc3b7099e170c1f04611836a171c0e5460f8c22183c2a64fb58a52054a7d9c15f02c200927d8c52902a93ebe3fb8fad90661f9a7d5c42d08cd138e27484e30e2d3ea62af83e7084e12042304fa78dea3e9611483429f470f9c2324fa18df61c9a24ac55d092a15d27cfc6f50e1d3e7621384449f371dfc41b87769f330c7429581548fc31c5c0abc7870ffe20fa0a6c15709ea053219fc7d110621f8219ec33f0a960cf20b2c11d02ca063a7cbc6230c5a16727cac6250c5e16727c9c16903113e461808353052e0b727c7c1911f0d3e361ac8f849f1719a43338f5a9f131554286854f0ad53e1e0ae81889f0b044c0be4f838086072a7c0c0f305413dfe0d781c09a9b3534019802d197935366a6802919a5) (ReplayFast.packedGroup 6 0x1e1a86bd03f21ab05d42a5870aa1a70b2473750d185ba1ece41687b2a19304c4861c7f9217b20b43bd50978d6e1acc2ce4f8f9f1e2abc17f8b132192425c587831d14aa043c8468b2106ba156439e8b1d0a2a43041cd5097a11a2c841ae90c30f0f42345908559207e42f482b8835107e20dc3ff87f50f0e425c2988f84a1932c4c7c78aaf05fe4234590835d207e41148648b11072e1bb40ad87c1219f20dc69150cda11a2c8481f90ad214b1bb4852815720ad3e3e7c790cb8326271a864c349215b1c2c37a8b10998b33140be50458dea1c2a3f5c4eb0eee20dc3f54f8f96263e3c5579045211a2c841ae82ff0ab242b452a810f0a2a43041cb8349218f2c44862c16302e943063e087c9106e1ffc3bf87fd02fa14c42b550bda11a2c842ac903f0a6e14bc7c2907f212d42b68468b2106ba0bfc18e8b0f0d62044c85e839706922c440b1905b02e62c6c07c854f1f1240643fa82b3106e1ebc16e4f8f962643047c790ad21871cf458e50c18ac60bfc8468b210ab213d4285851d0a463e1c58d8b1d06a2153c2b587fd0ffe1f241c0839706922c4285fc35b209b41348334c39987220d2856c563162642ec52a90ad1f0e048c19250ad8a2a0bfc8468b21207e0d441c08b110dda0d241cb87c10f8a20dc41688350ef6138c8568130a17742ec4e350bda11a2c8481f87c10f9220dc3ff88350ffa419c2979096a177158c08b80c71f7d3e3e2b18f8f0af22c727c7c15d16260bfc8468b211f1e295485b838116221bb48308387161d418628a908d164204448338835106e1ddc8308130a16f158c85b8f869f1f2c4c8468b210ac60bfc2ac8117063a3e3c58783510d6242e458886ed0692413a85cc563022e0e047c750b79c5e048c1ad8b0ea15b03e407f90ac86f315841bc8f86a0ff41fc3bf50b58a2a15540ad8f9b02f942ce37c86f70b3942c625d86f70d2942be39b86b50ac20ddc82f50758f0e41d41cc50ada1562c6a820c0f9208142ae25b84d4a1530f2c26850978aaa3e242b58b1b0a16145425b9096a14f121c2138446a14b044c81b50a38846112a850c123211d427e25b84d0a13b1bbc385509b8ffe1ff2681c1a91a05426635a90818ac21bbc840509794aa425608384d4a12706a42bc509181e60a727cdcf9b0261423e0c98f869a071584681409582420fac28440938126002404a50358b9e16d481a508da07e422e37790898e5a1c2a843c4dd0ad5421614b8f12a107195432d859ca103193c39146478e6a1ad42b0869d0d461bbc32350638d6a158439b837920bf1bbc3925049852e3c22323c7230c87190c323859c82a314ac0a8503fa07e2c8435a856111aa235c377872d0e1a1c8c303865b19c940fe34b903f16221bb43528b1b20be41248318aaf06c6056c82190811639418e3528b1b0d2e40fc588905f2092158c0ae9062a0fb0c1416e505fa0fa2abc0cb905f163941f6376855906c6056c83e8b1d0a9e420628690718ab241c283fc8370fe941f60d5907316261f9c52a4d238ab2348a83dc56306e2048c0c450718ad61fd441b8d238efe20d46914cf980f23eca0b3c52b19f1030609080c08177059c05d8186a07f40fc52a86a5163641c434b816320e62c7480c906581f205da3f3c30f0fcd40fe81f8b13061e1a9458d903f16264194557835d0ab21a5c3f34fcd8a2212d47e650799f120e5c83bc7fd20eb1ffc3e450738aba069468150718a9e41240d28b1c8fcf12d4288810f01fe04c43bb8779106e20cc3bf87e702fa14c4263503fa07e068c52a86a516361d1c58e8697207541be29385f90dcd40fe3528b1b20921d1c58e850d20ca2abc25a869720de0bfc1908a55021e40fa3a3c55d0a461d1a837c73f06d20ec2836c7f520d720dc41a50698c521c32832d06520d2065c58e5069a0ca1a9458d869720bd419e2ac86b106b61c5a82fc54f20be064452a506582d2158c3528b1b0d2e4124831cd03163a4064830c0f902e5417e07f9018a0bb1fd47c4505b820e05ca82cc133057a04ba82bc5590d620d9438b5055845a1672829c37d02463e4a3a3c1ab0e8d414628a856aa09f1c5c826c835106e1f041cb504b820a040401250498a9e4112823c55d0af1411658e90438aba340a820c30f026140fe07f8fcca07714447eac4b50a9e3f5281bc55b06aa056c0be4fd581fe3f523a3c7470af1406625a850d1fab131c7d78f889f9b131c0988fb78fce20cc3bc4d2382fa13a438b4d1b87061c921b6c6fb0d6a158439b836d0e49340e2918cc699f3046c0a84ce58d3a1a8c2ce4cd58ffe1e1a663c73d0af133161cb8c3b8efe30e641b87c08f3f045c7c94795885e15323c7c55d1fa9070601d81c08e97146c269461f8796134a2edc0690bb31e5441787588b63176c2ec85088b531bec173c6c10e4901760db85db00b903de2c9859701ee0a8a112c5b50c6500de685803719f208941578cd485cb028c2a64037806e340c1128cd50576342a16dc1bb20310a663028221813a088a10ec6b903a3149c2fe86e4806f08947e68d0b05b60b8c67282e11a2e0b541128cd5035e074401b8231049633c465f8221105e087201bc1d11a1600dc1128cd5187230ec14c8d1b05ce33c41198c3b187200dc0e882991a360b9c67882db05c633941708d171a160b541128cd5035e0884417878b0e960b92173c0450b7e0ce419d860d0efa)) (q (ReplayFast.packedGroup 6 0x43c85a50fb81f203fc87d51358a4e1cec2fc86de812b149c17f8a670a2a155447888f3064a1ae40c68b5b096e1a9426a90a901f204240818b570aa215ac3fc882d0ef604c4086810f158227842b18193012a44ce05d8024831b14542aa8f8901fe1fd43fc8837105a20d43bd813109d2043c56089e10326428458d818d16c144c606381690702158c0c9818aa14315841c590a0831b06345a6512f81ca024a896c5150aaa15ac2b7855108d22d5c1e590a90e0e11320c6c6ed22021c5c5a281230319418625b86a920c1190e35486a10c8544ae31086bea253157c1f38508a24f0b141668e70a24b07cc7224d1b8ac21ad468d40bb8ac602ea891c4090a11409e0888b448fa7409c3e951218b7617fa88fc5611a371bec68d47fd822e1ff288ec5550ad5446e282841ea233156c087817ca22f11c487a4cc78aba331a88ac7c10731444e37986f10b3944462a5870ea21f03a4149510d905a1f62885d0c3025944262ce8ce50d661b7a882c6272209441e28b813293c7018c4f151058c4216727d1c6511f454206397908096e311ac5b850c78dde0e348635103906e156441a8716a1331cec84c51018dda15641b086b10e2d41c683890ff89ba136c3f050fd8d720c7437350fb89aa2d6a851c66d08aa185485142e78ac60e2c1734fa38ac603647d144c5896a13120c6c56306a2031c0c644d189a242a41e88632a1f3438c1ce50f78c0e1afa87ac3e507fd43ce07c90f18a3a1352183c307073543be37385d30a1143b635a86e2a09f1cec8274f858ab633a47c28b6106a2417a2d4c5610e5a16a2875c47b08fa11d45ab8b551f522d62873c6f521cd41462ad9050a1d3043c09850e78706431a872c2c91ced33a62ad83651f09336e2b085a88fbb349c66d81ed19d104d641b87dc825b04d426e812ca18f158486350e38262436685e87c489ab12dc26a50a9896e42a230fc4b70c3d432e40087cb0739431e397864f0e4d20964138824a17713d428386e2a11b18a4384507b8d6e17a436f506187a2134282fc5610e5a1ad4392504f8e22413c37144d58d4a1352829c7c10735413e3138621212d40fe39d9068998b156c6624fef86aa043c61dc397187640da7c9c3630fc315643f04b1f8ab2413a1b9c373163d3e3e2b1812302d2063a691c697208930e6213854c8eff109c314844885eb1dfc41a817d0a6e1c5a179c2f30a0e0bd2590c10f1f991f863f0817c963f1b0458ec5610e66417a58dc56320a516a61bf85a8963330e41cc4b179f6605c258ac07900da0092588c15b16212c4e25b8fee96230b7419a87b10f7320cc3dc4b0f896a0efc26147af906e1eba35fc6bb0d7e1672557c6070b7a18ca52ad0770735271e29b905691af12dc083851f09a912862ae84a10a4215d246ac2af1be11f2e3e687ca8fbf209c3ef457b8c52127c22444a7894e15ea3fec563070a3e4a2bcc55d032e42ea29ac535163a1cf42bc45358af21cfc29a478782ba41ea2b3c51308fa159a29ad0610af21e1c28e8b1b1f121fdc41987db0fea20dc41a877f0a9e149c58a852b14aa13c42778b130aca42345908559207e1cec58f847d21962abc0d6835d021e40dc0be8181162214d429b80b30dea1c6438786350c72185458c8465090e2c5c1df843c8f0f271c52a85151626423459090c7155e0d743fe878716211ff62bc873b163e423459086ed02b6348c83884b70a9e2c6a3c3cf8f207e1e1c58786b90dca1ff458a85eb0be6235446b816320ab1bd41bd834106860a6c82a47fd8af21cec58f89c714aa145423e87fca12b17542ff49c7a0c206844e347ff896e42523fec5790e762c7c589908d16423e3c81f8787161e1ae437290c7155e0d742ef85590ade1ff43ff88290ce6185438785430dea348c58850c7a19641823c3d06116264234590835b0f0e432c557506196264234590855920c22abc1ae90d914aa043c863851d16363e243fa88370efe05f40ac8174a18f436452a851520c22abc2bc8b13211a2c841ae873b163e438c27d90c71a4742345908559207e1bb40ad8d2320e220dc2a785510fea2c6c58b856f09a211f41e58b14a1c72c4c8468b2120c22abc1ae90d914aa438c7c7830f18b1438e2bc873b163e1e1c58786b91f1e40fc3728a550a2a42345908559218a2c44376815b1a4641c441b854f0fea2c6c2b784b709a211f42018b14a1b341845578b13211a2c841ae8787161e3e3c46a88d702363e640b389c721af00f403690cd9f6605d2830c56320c242ee09183871f0d41860ae8b131f1e42345908b0f06b642ec52a830920c2385c37690d8a16f033401245798af2435c0d389c6a15b1bc438545799f1e40fc58990ad163a157429186e30af21ae40cb8b0f219a2aba856cb13207e42b47c7908d164240fc3768357216e2abc3c3815b161e348c35c88370dc61fd428e8f89163542de865903f1f1e42345908e1b21c629541848b0f0d721b8c28e8b1b1f121fd441b877f216e2abc1ae810f206e38bc1bd8b10a16f42345908f8f1c36438c52a8309161e0e1c85b50e39f1e40fc29586e30d720c0458750e18d721b8a86fc6210de61c2286ec56306d63e4a843c7c10f9220dc3ff877f0ffa421c0be5051a0a2043c400817d0f131f343c450db9c2a389c1618df2a1b30e045884f8f9f1e1cfc7c78747163a0c5c587908d1642435c0ca8aaf06ca) (ReplayFast.packedGroup 6 0x43ae04a81a111e223cc23a90eb08f62d645ab80c5017e412c8a4477b89321dea8c4c50308cd4576377872f22b906261c58188a30f151c387518586c644628c1c65108bd035606a8f8ea30305748bfc123070e06228bec547089545ee0ef86c30bb945e62fe85f507b945c60b186f522e1446e0ad911aa2ef1bec392517581fe3f328b9d1130a9945c6386870b0a9a16f43058632a2df140c373516d8bbe10727dbcfb7025945ae214859ca2d30e1c85851678a661c528b2c5370e2d458e1158342a2c33f4483589c7938e33a28afc7310dde457636083890e49456e28c8574a2b305a40c75157807a023204ac09513c1139e28e90f10d4a03e484f812f077a139c1fe515587ce1182406d07b22261c2a3f6c42b088d178e2f187ed1019454e1c6838707022d845a29101169920be092882ea2a3148c3a28574a29f148c39e8574a29b032c231514b8d2e1c3a261cfaf098545268538171079e3eca8a3d06d223945167d687f72239450e2628fad0fee15a28a0c11d004944fe1c68834a27b14542b751338a4e17f4896d08708392c5e47888f3162d449e2e183dca2371bb41af87e0a1fb169c7bf50fb82c605ca86bc5691f5e131a860c6ef0e4d42a639890a8a163076417d4611808e1842854c6c121471bbc39250939fa21fd42b750918dde1c8a321c6430e45423e2128454a10f140c3724f859f0a33a43778b60a0c301141ee505f818e299a813c42708c140967db84c4a03310fc2a650158bfa106a7fec35110693fe63b480b09f8f1ae4372409584f2025241bc3e7082d20ce092883180b214221eac3d5213d20be08f8024905b155c851482b808a3ff2268c4b709a1209e0d090d6903f1554860481d8aaa421a40bc0091ff110862b184208fcf153c80c455b8ab61f9a409c2cb224d07062d981c0900b1574849422183620882401c1f31f8d1f360d9901482ff156c0bf41cf8362073a2b7c5550add074e0d881d283af06c40eb42238366088a10fc1b3043d089e0d98226878b0ed41e243c7876a0f1a1e1c3b507850f261da83c8899312d426444578aae115a263c4b5098d130e25a84c2899712d4265456d8aaa15b238bc5590e2d060e2ad81828303156c0c047198ab21c6238ac5590e291c762ac871c88b7155c22d44558aae115222cc55708b11ef63e687bc800f20ac003475d90561d723f6c8310fd91d36418874c8fa320c43e8478d90621e323f9c831102d1eae41387aa89d720b4275475190661d423edc8330fb51eb641987ac8f5320cc3d44539906e14e23dbc8370f6d1efe3df881e8fe31efc40947d78f7e1f5a3b9c7f30ee51d7e3f9875e8b0320bc2c04749905e1d223f7c82f10391db6417876c8b03200c2c047ed900a160229cc7ef0a711d463f8853889d71fb427540078ea2001a7c9c6ed02b63e4a7f4c5cb03ab06c40ea45678aaa159a7efc11302fb156c0be45698aaa15a27dfc51b21513ec60ae8191022e062238dc5590e353e362ad8f8c9f5714ac87e4fa389163e8a0b3c31d02cd3e860dd90908f3f158c3cf474b896e1d2a7ccc03920490a660d98298843b0c6c10e40c18ac603027c7c5631f7d3e1e0dd8fe89f0315847d04f398abe3eaa1ecc3b707b10f7e1db83de8d2b12ec34a41c7836a071a0f2c1b703c915de2ae85768aeb15742ba44d7896e135a269c4b709a510c61dd843087b70edc1ed43dd876e0f72230c55f08c108be0dc822e88c7157c231445f8abe117a232c55f08c9119e2af84668e57158439547238ac21c8a393c5610e4d0a8e0dd82a2854b06ec15242a183760a8214ec1bb05390a7e0dd829e9e6b06ec7c04f3382363e62663c5631f0d061e2b181868313158c0c4418b8ac6062a392c5610e491ca62b0872894cf0df47c74787832a1e1a41ac6ef20bd1aee35d90b08fb306e47ef44958a4212520b2c56302c91dfe042852b03421dfc07580bd209605340a786d922351dfe295811907d63ec436c841e8ef702140d080eb017a030c82581710a923ecc1ffc3cf088d02561ff8094894f15740d484a687ff27840c6c5230352331a04ac09514ce06344f041c582460e1c0c7c563031d06365ae8535031a2d5403181c516be0c4439d8e1b1a0a0394799847708e21dfc5ab430b8ac6048c1c3908e85eb158c84741c580c614542aa847d0bc215bc3fc882d0fb21dec1ff84e7062204ca0c6c53511e2149c0c685f9094a1cec37385030d721adc20f8417168a01c47f2830b03ca39fc79a81ed1d7506362938b5d0a6a23c417a818d16b60c4483086a5038a3ce473f82c91e51063628a85351f121fe4416877b062203fc0c6902702611356087913a85eb2d7429a82f516b60c442938515225a1354400875722650bd65af852716ba14542aa85351f121fd43fc8837105a20d43bd82f51582158c0c9872d16c243ec5a2812316363efc7c38b4d01920d443768b590c721c6287dc30b022243ec09842f596ba3e243fa88370aaa14d4087872d16c20bd45a2831103190bd6358836505e944ee07f8130a2730fa42844095812a2d72899c8f111e603e40848103026204340878ac10ac6064c0609132a26f0f9c246841ea11b0054085456ba22642341ee4095a26e299c29a809516aa018c17f90fb0a2a1554096877b105a1fe42b5856f0aa211a423e847116ae2d7c3bfc77f16b144de28e8b5b14ce0bfc0c68324a16b))) (q (q (ReplayFast.packedGroup 6 0x34ca914c2431ca53f3e3548fcf213d489e0da81b91cbd385e70b82a91be9489610681c2a447170480d52218a32411a90fc9ab08f6268a90ec1950f3d486e2a88568a433154490bc47b0ad14856021804709a542de8d9911c817b1c3405e870a8a6714cc22a41219f2a1c3208ec11d23ee331c0ae818b0212048485b5213885a0092908c46508c614142a4818e8c3f146c30f520f8c1610c2321c10902f102f63778f9d0c8501ee05e80c3004901be0b0815f00f601bc012520d8a2a4472905c5e50f271fc43c9519b89ea141420e4fdfa3363f7a062c3ef018a11828fad20b23ea0ad41588df2a41736c470682c71bdd1d0e3a1906896b7153c5ad5199a3320f1208ec11d198d48260d390faa40f18c438652058bca01a4901c75f1021117622e84ae8e4f151c393514182424502900c0c7031547fe31a8722a3fb03640c54e33877e38ca8fdc5930c650dde1bb8728a3f3057c0b951f782ba05ca8facdb5055e36ba7cdc1131f363f7a8f9cfe10ecd4236004908ca3e3010c8f7c5c5201147b6005801b021547ae14b8e0e9643153c59051c3a38604c28f4c10f1f3644628f3c04507c14796297911ca1a31ac437690d08827154c26344058826101428451e38ba6174428451e18a9e131a8dfc65d08c5434e1a68f129e3316dc8df4eb19d623c648698f129e330acc15b8e8e9d633ac478c8f6aa3a731c48e951c58d62324e8e2856898e331c41598c92a3bf044409851d39c4e474c70851dd81e6042a8edc6f5068147661df84c4a3af1a3c79a51d5813a087a8e9c2af1bf5324e1648dee98e3383415b8df298c7318c6538c67056e3242631cc7119260b246314c7185660abc63851d18a6214bc3f04f19855e3c62868d0d10e2d473e11483449e1737442608f0aa39b0fdc71951cba2021ac41b090d1a1a220ea8e4c3e70916107a3a5c3590226207c1cb43d387a604243a551c78c522b028e2d1030fe941fe83f91a0888b18a422249e393c614d28e1d0bd0ff23e228e0c5270bf2105a870c31721c1027e04f8024a37f16d438851bd81b2119a7e6c0ff060a3f328d8d1b10e214166097905902660aac19a51bb81fe46e61828130a36f43ac5a951b59f1246ce8b087f4a3631a0437051af9e6a05da8d1c3bb0a99193e32787289f03193c7c051a18a9e15a28cdd07f1f1123ee04a81ab012a23ec8cd519f8bea17b4889519d81f2465e0b18176a1ef0ddc32f8728a167173c85946f98a0e063a37bc7250e5243b437386f90dee173c2db859ca0e3043c07f830502623f343bb85311fa233a27eac7b50f66335447ec83b138d23ee04a88fb233a025447e91a0963b056c1b186ed20e123f604a88fd1faa465a47ec8fd012917de2f785f70b3923f634b81a7232e3e243fa8fd1233e1cfc82248fba33a23ec48088ff163923ee47d8881110a2c7247dd1a31faa23f447d8b1d86ee427437787330e1a16f458e90f70e4d468e34b909d8e6642728cfd19f234646144ef51ad874220d2876c73721d946ae0058ff4a35317f437351a7845a0d0a8d2cfd9078946160ad9184a347069c4f751a1834e26628cfc1a7032a26c28ced19d14de14545bc519d8a221434538519b834e27aa8ccc7d70f25465e0d389e88cb317ec37046538cb2194c2ce511b8b7e0f72415c1132235025641590430129465635884eb1075464e1de844aa323170c1ec518da13644728a2c10721e1140e37d872a812b025428181072289462e0ec821aa2a70f9c22f5145a1e2140a895c119029d3e76313912a8a73109429c4f858d661a5271ac549089138062e183de96c30f9484749e18a5617ec19186e68a0727842814b5f8a9e143423b83bf22852d76062802493c30a044f04b5ba28a131a5acc3df0b7e11225abc18f16ab03340698024958312147ce482d83b6017a281c82b16ba140c5aa8b5f1582278407c882c8177045c05d80c1209520b65ad850d0a9e159c3fb8fad098a0efc5ab83bd0ff620943fa813508fa429c5ac83e516c220b42f082790a692d8631a863916c22d3639686ef168b1ad43914ac196be2d6c2a785670fea41ac7e88095168a2b048a98fb0968b02540b38b451f0a056c87d8b4c962f0a6c34a48f389e214140a948f18bea16723bdc5c707c1140e3bd8b5d0a0623cc04a807f00ea2c5c0a288f091e702540a588f191e223cc2fc873b0dc241bc34e86a30d6e444c2ce86210e19205e71a8e0103da37da3cac7df0ff5140e5ad882b102e462c8c68469012a03e4294854f0a1a23c447985f90a0610741de91428a07041428184f709fa0fac1f4913520963ecc3518ce522261e528c6c0950a5246328c7c46d211d46362fc841f0836140c8169134a31720ac04a918b094a278240bc09511e218a424b918d0bf2205a8c6c497231714a40a785050bf2107a415c0950342278240bc41b102e04041e6882aa1d70d7c0ad8fde8f3f05740ba477b96b62d743bd89e08eff0f9c25746558cb61954672477b8ef602540d080851e662d145af90eb0a52153c28688f111e615a43fa87f720d63eb48c680f9098e1a5c8c58b6122021e7c5a68b59208a12343bf518d812a06840428f33168a14a40a790fb0a0e2d34880817116c2152c396883504c61c8a8c5c72d0dde1ad438486df0e4616d48a4c6070c651e7e04a86390d62440438d8b4d06a20d943cf8ac08ef7025447888f30ef5) (ReplayFast.packedGroup 6 0x45da7f7c3491fdd473e0b186f5239d415e1ae8cc50a6e2c7a7cdc11102623e6c3bb853720d6415a978c34b1fdd45de1c1917109f245da977c10302120092976c16306f63e9a881c7c10a6e440a851c73121454bae1c186fb1e2b058c7d24ed582c205d2194c3291dde3c541968f3e86534bac77383291da94bae197832b1e194ba61dc84b90a114b9e30b866e8fff393c28f91270ffd4b9612a825305f54b8e911901b0b8a1c22970c1bb036e0be296fc4f909760a8c17c52dd8a9605d256dc35515b54b6e20f841925b316e41f04a3988f611bc51c52d790721ee419a50b18236020c18c8154916b0e24360811b063242c2068c0d11e7122ce45988b500494b561aa835913e14b4e08c8075029d4b460838178a2ab12348aa52cfa59e28441ad89f0a3b3154c8ec52cf86a60d5c5004adb86a60d5c56d4fe384863f8a964c1a120b502ee0c980ba9e1f183478746758cea3172943c0e7250d2b761ad8adc98172ffc6054c0188ea3002919c03d2465435e2a790d6a4af0b1492b52b98ac24b22836c5c320d9489601f92248313048c0c441c1835e0702263c0ff0a2a153c26387e51fa244628a1c50d0a9e450a86ec11721b9496e0d2925a8183064c06045338c7214cc38c47bb866a1eec3dc8cd510724ae2909c46508c60fbc90952cd82ba06440b950dd83364372965c47107ca1152251c1a909454b2625c83b90a561ad4284523d8dda48f2900c19302ba4802963c5150a22260279bc73f0e193aae7558f37057e0b2473c4f379e463d8c1618e889d573cdc75582bb1ec5392e04185fe9a4f0edc1dd849f088d240e28c909e89230eec1dc84910196118247cc8f9120e18e448147dd9a4e1f740f981f91c954b1619086b50e6e4962961c499254543b6190852b21d94b061db83bb08954afe2af92aca57b3c3474482a91e453b3e24c84469d4f08340e34d279a4e3b3c0f58ea6a57712949514e5b876e0ee4294841c9caf396c72b46d589720ee436a86c70a114ae60ad92b786c64ad638b92b389d205f2958c1bd1ad209046a952af8dea1c3294dc6c125354ab61dd84b92557058c37a854c888b121422252a988d2470422292a908da11dc4ae52a992d611c44ac4445876e0eec2224e4f8a3e393a953c6ef0ac24a961dd84b902ba1532951c3b7077202142948418a5430edc1dd8629089547061db83b923814a7e0ad907e89a71474269529d8a5612e41dc86b92537046c2844f0b857e0ab4785507fa0fe05f2787c24b0c653c0e14b8e0c9cd736c415b8dae906f20dc7358e7b055e3c92735c2a9054e3a2a41bce6b1e060aec7874283a0120a0c80f47358e6a2d12245c48b106d4a560ec837b05f541b626783de86671a948224331866614dc19848f18bda23c2828d06d220131be297853720a131b60d188fa98b70d941b18b428c8b192c322859c98a3076417c4c4d989a08fc6374c4b98a24a546554c3f98da311461f824118950e4e1c98c5a900706ec0dc8344836306c4401482d89fa14044165299986e319c0f58c7aa52f06e4117859500494a3e2a88b1c98bb13fc277928e87270e4c62e50cba1963e22133c26706894a5611f8c74a52734940e7529182b64462946c5bb25194a3e38386e4a51b084c01f81c698db31b4121823f19454a2e3af8790a51316343194c6d98ce0914636528784321a2414940c389fa14040f080c300bd4a164e2928386aa2842940d26f15d92e0e1b18b82a4ff180c111527d8c02187262cc03d011d20ae358882a87270e4c62c527b8a262f6a568c35d06b60d5c56852798ed2029a93bc54f163949d61b18b3aa4e70d5c55d4add86ca0d8456e5271809e4992937c35f176d49b612d82f8a4d71814111526980a24992933c051039d2cbe1ae8b2e8ceb173c2af85610c0e19d433052658b9a074a931c0510b96074a22bc56d0ade14b422b52618fea468222bc4d908ad468628691a0a4bf074c92ec5e50fe21e7281ed03d0445496e2929046a4b314ac3735257857a0b0474640918a4e14ac0485255806a0f147f680a8a4a700b47bf4fe38b5a49447f1861ca41717242d3920b24a300cc7bf524f881a4012926c7d70ec1492e9258dcf058e3982925c2b1055e36fa924c1a302f1491e23a8458983b03645334c0b9816300c2388c1c97ff11ec5ff4c0188de11cc6004bff88ea11f45ff4c0b88da11dc60552458a3a1a9484f46498c920fb422f512d8a4e44b2921c5b50b7a1b7a920c51308e215a291fc5130add186e2d0861aa47b11d431c883d0e2a136c27285690f2a115241ec83d107e1f7c84d845509b215a22fac5f50dc93ad602085b908220f72126c24d2445393e08384d29adf20943fd4d5d8b7e170c3884cfb8c5a1c32670ccfb03f207b46704cfb9d6a07ac67d4d459a8a35bc768823f1ab935be11982351add35167278e63047235126b6d23d1cbe35b411f8eeca47b48a411c82331aad48a69168e8e9cb7396c74282351af5396e11c82331a9d395e7718d65047e395a6b4cd691cb6358411b8d489cb708f49144d699afe3a2411a8ee69aa7354c11c823f1cb5354e6b482331aa548ee732832b1c9d48e611e8f52a46f1bbc3865235a46a48dc77782391b0d48de11d82451ac548d679f8edf047a35da919c13f011548c623e847712e1435e28690d6a0ff143483f522f890615d2916cd85046a3bb2915cd350466)) (q (ReplayFast.packedGroup 6 0x42c5f68045214d313617f831103be2cd25c9c0230022042a0efc6231f2e23c40ef80e30435021e0d380f90a2a1a5c35187070d3a1b3436792c116b6021c59a8311037e351c73882451cf1021e5c980e5007a021c1ef844c9727086c07481df22d61122097c5151726153c7c487f71f5a478434b870f0c2a04ba5c8c4b70d4a49147df870f088618c43be93270abe2fc46578c9f0ef30b2463546758abe13fc37a82ff062219d462e877917222c5c4788b390c722cca5c8cb910c722e5a3bccc4d19490b460bd8565035a465c9e982d10dea1cfc90342d380221672168c17b0aca06b407c8515021e058c47d86f50e7e411434b869d1f5e4f5409893850ef20d443d68341052a3cd416982d1062e08fc6ba53d5862209dc4ea53d382f615940d693d18e7e0cca9e7c5eb0dcd4f368f893270e1d432607f90c8a7970ea41d78e7e97272e4c8968bf68e871bd43a153c9897a12ec15053c789ee11829b1c6b106ba18e423a871b107e426c66a93630ad94f16832851506120d649c253c38d2e1f9a9ddc777217a3f443fc93baa7831bd481f53bf9f5209943245305884e4c129cbc3bd214d2fc69cb8bf117bd4e5e23e9396a77b426c66a93bba41a14c488c40c3896e1a9492292ef0e1e1df407180c2a25b145408783650d6242dc63785310fc13ebe7c48faf275104be28a810f241a42dc3fb87f90ff62e4c5cb8fad217a209426290e9025e0ef417f8061214e2e4423a86390cda177c1fb912d17194ee635887e0a157147485553a78a1a4e9a9dbc5f10dc141de83b9348a76b41dc2b753b3869e4bb45b753b18a0a0bea9d7c5292336054a9d6c475146d4eae3188250a34712e48d153a9a32e411407c93a78d2e4782997d32f0fe94e967d9854ca7434e8450953a38896113421384b08633046c18c8c50a74311f450e539f86324a529cec49f0c521134836870ea737452c8cb44878196121c9b4c42708c5461e318870ea297113422484cf230d2b063188ac121ae151c8a55193884e4da42335143a0ca4e1261cc55f187141a68888176958318c40bb80f92326450a324c4270902454a242c629084e1214560864920d23574889539981fe435a9c5c5470892125c9a0c54b0a8e4e2c0bb4ecba682111a590c0ff16412fc623e8bf09a3f347c74d81eb1d954e5e23a8bd88307055c0c152ff808a10628b1c47b25fd05ae0b5916300494e56377872f20d14e4e21380c497e311c45f853918b7e0f829c7c163100549be5c1926f17312d662518b58a71b08dc70144d78386202408484d696b312740ba854916b14e2e225906d808a41b29c4c34b0731430e07990c2a70f11f42b75385a3d243a42988b8a965f0d54597538387ca48fc3fa8135231d4e068c687c8a0eb18c483a537f8086070a9becf970e1d4cf6059933ca6f741dc7c45379837606dc17e4d6f869238a256dc35d15b519c66b786708af74dbc2bd5377837606e419e537580864c1a9b9c5bf0b7a427a9b8d37108fa11c45e65371977611d45e04c27a6e211f42388c26a6e3304423a8c06a6df15240ba536d9012112a5accb59088d1e3e24e878ea6d7056c3dd52c98b12009283ac427090e11220bed07502f92d862358b60a2af42348ab512ba592147c0838e4f02c2057c1eb8025162a44aa9b4c4f70a994d9e1e5851b206201c420c536582c615329b1c5311f194d864d0847313494d7e1ac8b8897070d945c1535d8e62496a89cc6c322710dfe360837f0a054d6e2df83d8a6ab046c18c8152a5a714a40d0810707a64b4c72783b726a94b6e1f3848d25b54d661bd8f14a6af046c04483191f694d567d992c8a6a73c5c6f382b51d294d463988574a69f108c3a847c78ea61d9a327c6c10712193a218c61308611eae3d587c69f030e0c7c0534d8a3242aa9a5c52107ce122420c5031877240c29a4c34f073908b637a83431f4e08b431947398eca1d6a327c7390c9d4d1e022911aa68b0d741ac8ba8a68706c402785daa68315240bb533fa51241527cec6ef0e5e3e74840533d891a103a99dc6a121054ce699c8bb306ba2f4a99cc35506c62fea99bc54b02ed39f679382c71cf9492e9258e711e020ad46ec5335877610b4825483382c2151408d92e125d220cc825533382360bea998c2fb05e61af4151532fa0d61c6a3bdc0470ef54cb66ae83d8a657010c80f53298b7a3c3a7eacfd506ca0b72993c04326114c961db92ad09de427a991c0f305454c862c585970c654c7e379822ea63b058411751fb8b0e47ea98dc60d045d4c661578e7ca62f4c5c1b1835f17514c5e5e98365170d47d68fa870aa62b0ac47834f838b8e3e0a989c1630df60d0a988c0530115047e17982fb023e0a8a987c1e105f50bc632f84ae85df0bc41778508a61b13bc2a651f59f0e47d2985c3eb083d486e236921aa61317048044f9b86ca3e6a5aec0bf16b94c1e2e2901e91fb1e0c47e530587de119a981c3a11c514c062368a369f3b3e7438652ff88da2fc23bfc41d0efe106a8f3c5bf23cd130e23b83bf098615a297ec46308ce0f9c259460f8a9a183c97e4fc58ac21bec7e28342a5fb197c21852fb88ee28a297cc15b17114bde38784d18a36134297acc6f0e2d4bce2a8920ca1873cd481c85870b2618cc3874b8ba1864832572c4f309ea4a5256dc35906aa2e2a568cad115b62b928ffc6ab23fd45de975855d0e62) (ReplayFast.packedGroup 6 0x3ec406d524d805e49340344f75813a0a6405b87730f493dbe3ce87a703a7074c00282229c573dbc71585731ee9477e18491de8c3f14a4818802500ea10621e9c49907a6187c1e587ed02064d9c97751fd86ea47f25acc49d0f1e05d40bc8549008a111a3c7c78f16b14f4e0c98f8ea78b048c06c907182ba063a7dbcfb720e14ee61c38fb09fab1ac47ea5033846e40ca9dbc2e105394eb69d682c1056a3c1a9d6cddd0552375a3bfd28b0efe12ca9d4d3a9275a37241588e6ea75b0b1c1578dd6a7533a3c6f282b51e250b4e0d182d2a74b34541fb8f4ea517149c29184b2829f0a747d080f5029d3f8e21d8fe2a49b4a2c0e05001a49a0f121bcc21f201e40020cdc19b022e0de2964c1b52592407a9cdc68f053d44ae0d0912aa6fb1bbc39782e6a6c70134992c02900d14c662d281b1256f0f143e887969e4f08540a5808a9e0b3c9c7368f1105763c12793d2b71d1a0aa479352b7854e4c6294fc113253d0b4e0a68155020a13ec280811927490a0e0da82d305054a962b192a4a52b0d3414b81bf1cc549260829248a4b31ae418d929488b704d4835845a8e6b1adc359859d19ca4eda326c64d0dde1cd28f0c60d0c120d0a8ecc52b0dc5474601f81c89ff318747fc881a831705740c551af8dde1cc438542df8d620b7a8c9c15d2313064c0ba44d9a66e1c3222ac821105204d484d856d0ade14b426c845488b7116c22c84e522cd331e0cb8cc69bb700a42d0843b1bb30fdc1e24dbf9bb2376c1648dbea2870c8492c417f86ba05fa242c6ef0e5a197c5a240d781ae4c12222c445090909b608d86b9228509ae7d4864904d609b417d516f8bf23eaa8a1c31d25c143fe1c48834a127056c37690ff0add05fe8358fd102fd125e24b85f90c521a325dbcbb70c722ed2353c73b20dd0f56353851d07a93fbe849929095b70c3c7f74ad195b62b42866c50d23c12c5e0d390c48d7b1af458b50718a1e4762626cfcb235d2b0632190cc954f14448384729a3121ca251ec5eb0dbd200e293903f0c52150c29e85470a961c4455386a322e5195e28e86568e970f2c92246578e7e1a9487044ff89e245ba133c15b20d63f4437692b6810f1de4043842902c613fc2af92ad22861bd461c84bb0abe200c1338657232513fe04381a1034610a437a903f23a213fa32ec35d0c722fda27fc0870342068c32e91450dea40fc27f8a3d08ea31349b18a430e96058c8cb80f9158128f651e8a37236a27e23a5cc4d26c6290c4f78301069e14343a54c4d940227ec1ae8639189913fe52489ff236a2902214c1630dea200c27c84ff0d6e1acc2a692ad1f2e10a4992465da28a287c4318a190a1a153c85b89f30d72450a32bc65d0cae33949be532599ca1c3a959c1132771474618e811b25da4a541495143863a440a133d3c904ce0d02881c11b02c61bd4401837b06860bec11581e12096465a867c6b50a0535d62b68f8927592d6e28682bd057e2d6a097d161025d14de26e84db23a106061ae90ce82ff05fc0c0853709c532be186839c994f0c0482b4aa78bd21adc1d486e6810f021c3bcc3831069140e1c18502818717ec373408782c615940bd8087072206b406193c10ef22ab437a919701f2329c553850d1f122d6c40086970f961c3c3188a7526920c3413c8a60994f12dc35292451f7e1c3c54c863108861df423e8a75069e327a3bcc08702f615941c881ad01860d743bc8ca709ba136c286827314de0d3c0be91030731329e0bd8565010e0e440d680c306ba1de45c89197073205ec2b28391035a09cc1a780f917220d7453787e7057e0e6a626cf890fea2fde7e8906b0e321c6c29b92b28ef34f04043817b0aca0e440d680c302c612dc3bc85130dea1a94922870f1f7e18c4221877d152e29a42af834f152211d464f4779810e05ec2b28391035a030c9e084b706ba058c5c891970ef20e5c37a86a5248a1c3c318877d264e319c1618ca68ef3465c25b8163069e1bd435292450e1e3efc31884430efa4c9c5348a7308fa1de46574bed869e0e625d2c635090d2e461ae87c10f92207c835909b151347942714a87860242fa33ac31b0dc9030e0b1810f0a2a0c3c9e2867506a20d748cb80f9026242f43e287f91f1215bc0618ba525da4d245be40c388d24ddc0b186f527360d0c3188a870d4a4c9437a81630456030a543d349169519d628a9142810f058c2b2817b010e19d40d68a8f27822a3437a9197172203e4544850d0a9e3e245ad87f70ff61a5c7d688250e1e131430a83bd214e2a1c599c63908ea19ba33ac08727a2069c33a8f89134d19d60d387f71f5a269c39f850d27510b461f680d083bf1adc373412f8fea15b2043c1630a2a4f048cb80f905a2069c37a880317222e4c0438bf71f122d6c3fc8697217a1c3c8748631264e0bfc182831117322cec35c8b1703bd021e0b193c1232e0b440d386f5172203e409792ed0d7244b40b181a70dea2e445c9880301f214540878095279a021c822870f162e3e5c33a8131270a42f41a887f906823e242b780f317ea11a423e810b17b600f402285eb083519d637a870f0c461ae458b88030a2a0bfc1888675189a077c5ad8b3905860afc632854d084e10fc59984751d09021e37a93cd034e02540b18b911726200c07c8515021e1a5c34e808716b61c345fa8c4d02624e1485e83510ff20d042b780f308ea)))) (q (q (q (ReplayFast.packedGroup 6 0x26fc87f89fb2366459404386fb145e1cb482292af168a191c34e86a30c2a18d4520865308f628dc8e4c4550cdd46ce8629165937e0d640898301141630ee1a48c3aa2070e347d845258a4a15da82cc35d137e299c60e80b3146e35d431c84751f47116c3fa4cc7947e1bb4146807f145e331c520847b0ada41643fa4cc78d721cec1a48397061e0c344d389e113a91ee603f8a3f0f72331c5204b918f822e4440e906b1f23136c8b24cc7a5da0dec4f4834f0e763d0a3dcc28d145e154423d856d10021f2c9768bed13d1142e1be8fb089bb4bb44f4407f947e0a34517855113f61ac43dc8a4100fe269c28a8111061244b488e89bf0fea05743d7906b05ba440438b829514161bac200407f93f60a34517855109ba064466389bf260211dc41590b7144a282c285873b0bf21bd438691c9091601fc9c844dd851a28bc2a884dd260211dc51290c514162c747d189be89bb27ec358828d145e15448628a0b0dda4404649883b09ba3e423dcc9fb147e0a34517847b0d6215443dc84dd0a2a269c66390c51416440441d8f918f663e42663c1910ada46cc4df47b9851a28bc23d8551238a15a437687f9141642f40b1817502ee03e485b91df27c511160918cc6851b111450c87b9134e0a344fd830902224f8452186b106b60e6c3e087af20d6458416e9067220226fc14a86eb14160574200c38106810a363dc840113d20a34520844514324f8452191032086148c39e8197245e26fc51b8639069e40a2881c9a7088a28649f08a43147e145488189bf06ba043c8b7c81f061e0e6a881c4451432269c51f851527c2290c1468a41080227a40ae910314161bd41be8a67068609a418793490f92426c9c3856f144a11d43248a36a2072864376835727121f0482cd06b276a1c627d4c38727891ee620089e9051a29042228a1927c2290c3dc834f1f5241644fd835b06023ca478d86cd0e0e098c7908f230cca3c9282cc28d080211143dc93e1148628644f4834f1f520a4c34e887102361ae488181d91416047c17c86ed06ae0e1c14a936b137d1ee6200828d088a1ee47d4c32305251ee629593e114860a342228a19080227a43dc8f9f0e1e282c37586f30de20d5c7d486e50d561c5c42087cb27113ea6438886f11e20a4a3dcd073147e14ac20089e9051a29042228a1927c2290c438886f0c2a18b42e887030f723e5c3598695052a3ea40c889bf06ba021c50586ed06964daa7d4d3e11486111450c840113d21e7c4df835d02ea43140ac8a0b0dda0d2c3dd47b9947e14ac35b86e50bbe17ac512851308fa19cc414909b270d174638586e10dc61744889444590e221bc22287b90e7e0c848ec87110d661adc7cb4cfb86ea3ec23dcc7b9141611140d1840113d205d40bc854b02be4f347c3834d10071cfc7898e8f05520c84794449783464312222c9a7092e4f8452187b914160d841b184448f73058c90e89bf02ea06ac0438a3e892f0a3452093e114861d1c51f85150f7228944018a0b0dda125c3fa856f08ea28dc3248fa90c6a1c6441f93bd01b226fa401c5270e7e10044f4887110de1bd482292af085233ec34e86230b3a17ac37382ff063e275497181bf279637f23dcc28d14824f8452193870fea125c505816302ea487404389be892f41ac1339101088b26fc3c389fa851b4f84521887110de18a49c5873b255e282c3768445143206540d181ab137e269c51f836302b6043c88c85150f021e0c40187b9217a41641468d68888b4e2c437873b088a28dc31492af14164f8452193db06ae28fc24b8191137e424c415847113f645bc5124497a7c2290c314873b255e10044f48a0b06961bb44d3849713f642fe18490be892f4f8452186290e764abc20089e927164f6c51f8a0b06960d5c4d3851510de111451b86b9092e20fc420909b0f9615bc1cb847105fe1a9c5124497a7c2290c314873b255e4e2c9ed8a3f14160d5c376886f088a28dc38c8635092e289423893e4a71718a49c5873b0e214f9e7b28e8f046e3bb29c5c62902ea4e2c2a4870d0d161122200c86f10e24f9c39d8400a7cf290431893e1148621c443784010e7e1cf450c8a3f27d24fac9f38175218a05745059093137d4fae23484750892109c51b53e986a20d5c50581631f4d4f9e437887108021cf451f873f14324f8452193e51416465c04380f9137e06444d385150ade1fe485e91df25da27ea9f2c34921264d049f1c9bf0322269a9dac639070e4f1451b5093a126099c3fa5341861e14549da839689b304dc9f144018c621c4438684d90d46150c29e85470a964d04889844b089205d4293840b079e100435b86e70a1205049f1c0f102154f865a686ef10e221bc39693df8caa1c2a9eec6230e191be637c872aa7b71d040cb81a5035626fc50c93d927ae282a9eccadb134d4f5e95793d58d0a4542814c35d17ee4452788c5b50dc139b61b4822e9bab40a41104db79b6e36d471382c51c2936de6ea8db3057e36da6eac2bd059638626b4c9d500c628926a9c43507ea0f12175c2310c650ae6333845108fd016e27a82eb00b507962c685fe80b701740f2805b0a110ad615c82b51aa60b241578dd4857335a47368e8d0572398a736c2b1059639b26b4cdbd1b820acc6e34d53856a374415b8de2856b0b3416382b51e21350e6b48d53048a08ec6a153678cce49f206dd31100a6) (ReplayFast.packedGroup 6 0x43247c44faf8b5a3f5c819462b8c564aba5fbc11b273d1ffe1ae8bf68fc31ffc1ed4525834a1492270c4e109be1f8241cc8390f021bb427190369f47149c35c831b23510b7e97790f0839b1ac43d984eb05be0f8c0e685dc975714ac5d54f8f8dda1c62663cfa323412eae1918154974f045c0c880c71f1d2e8e0c8815d20b52e5e35c82f89713459c9654b218c624aba56cc555231e47fc2754729a1b204b2393c7270e5129ee241844693ff17f48ae47238c6a1c6232ac65516991b8e37186b505a72eac37186ab05a62e5c3918ad906ba27fc5908ba30a9e3e2458e87f5171241ac97a919f14f52c868a28b2114f527fe5d3818d13fd247e08b8ef104c23ec248ed37b069245da371c6e315b21c8e8c989fe8dc71b8c5d382d3172e472c3918ba3228a29ec7e78bab0dde1c941a8830f066643c45c480f921691c8e8e586e3174e14347d78722903b03fc8f447238dc62e9c8e582d3172e2e241a4815b198e153c48e891f163a207456d8397175629ec17f86ef0e4619548ec51cb9f9e1cb45d54fcf8dc62e9c7e78a7b228a2e8c2a78b1d1712467e86281a113fd428e186839a9f9f0b4c5cb835d0dc62e9c590c51527760b4c5cb830f21d203e407f90f117451b8e39e90ed15b20b4c5cb8b2117560d747e78ba30a3241cc48e891f0d4a1b8c38586df233e0c927e7c2d3172e41cc53d830f0ab603fc288869723d2056c39e904517112c861698b9720e629ec8768ad9061e428c398835116422e8c2ad80ff0a221a5c8f4904525f12c8639886ef0e46247448f85190e163f3c99d42d3a3962e8c90e8ad913fe069c8628b8902b61cfc1698a7b0e8e2e9c90b8697098e2c841a882ff0761485e0d390d4a39727fc0d3873f0d4a43528b2c5b90dbd2c56293912885a727fc0d18175123a247c2a4854b02be058458a83210a560b4a05dc15d017605c2895d12b25a61ffa1ffc54909320ffa8aec527083d442e9b7844a9bb316946ec41d38b9a18140e950f7a02e3f6c7e9857f0441424627e84f10a0a13dc8f18219081217fa82cc2170bfd347e82c8e4703e6347a82cc1bd03f2347a778c1911f1d33c677883f719e135360178d4c9fdb18ac39d92ae9ebb0e1441a4f55871a036439585470a96119c282818e8d274f2479a86930a993cb695c895681ab046406a4e7da2164472172c7d90c1a0b941174e6d895e3efc2584e61806636fe301809b015e35d68038222868f06ec0dc83469ad312ec151418982ba0622674c43d0cca0fea62cc05718b13356571829715b1331e1aa935e995f3fb40574b4587ee4952521c561253529060ae88bd11763eca390c1191061183e2b087210c1d28fe34b855a945f14741ef4a25944a3e2c7a886651ea528967aa8f5d0cd63d8250cc51d0ba1282e7948e8f03d23b224fdc1f503de3912409cdbf102639f24f4c2c91cc127561598f04937f26fc15682c31cc526fe73882b71e01269e1078fea90e30684862486f828a00f410a80dd26211eee2d6824324a11c5609a906b211e139438a47b9862e1ae417b47b582360bda323c47b0ad90a361b3811f8e7e0ec203fc07f1432047c1468497134d0a3608f828d13f6191c86246f79cda0d12323cb45147e01fc50c811f06da290c0ca912d137d0a3603f8a19023e0d9c0b1873f0dea0a34957904506861a8c13f8f0e823f01fc50c873f023d0bce376815b06c61eea08fc07f1432047c323811b0d720c5c8ec836f05ee0b6c0d18166823f1ed432386b900fe286418b8a0b06de1bdc0ec82fb023e0bcc27a868f0e7e438237bc07f14320dbc4d386b9062e21c443789d506221ee42938787137e1bdc52183630e7e3cb237bc7370ded1ee64d389d5062201fc50c836f062e35a40498d01144a290435c807f14321e1c3a389bf147e0d8c23e8a43006e1cdc87b84b08f6b01fc13f8a1884d71bb41b0826a8c8f191c3da89bf00fe33ec50c47b58c8e27ec505835f02b6282c03f8a192122290c376826b00fe2864505834d04e227a2323ca0b0f7226fc4fd835f02b6269c03f8a1910e221bc3da8a43168a28fc88c85151fa21fd4146909d145e191c2a8921714812d1603f874714311ed64fd835f02b6269c0888305052e1ac416e87b519aa33a23dcc9fb134e04441828a0b052e1ee48e58a428f7301fc8318a1884d70a5c96b910080ff09ac26e93e1148627ec1ad807e8df71bbc353c72d27be2d12173c16922c909ae1738a4104d64574521426b84d620043e587f50d4e4fa41ab835d13d2282c4df8123069e496465789d485cf09ac3fa8fd10f72290c377872d106a16a437d82e706a2282c4d39291137d1ee613588010f961fd4353922f09ba28fc1ab905914151a9e91784dd0f72282c1338cc7137d09ae91784dd147e15b488e85150a26269c51286b9063a046c3538a411aea11ec1358a2ea45f137451f8551245d46ce9c08398a31b136c8c6517786ae0e5a26ec4dd21da26fc83993d889bb1374505448f891e454226ec4dd148646cc1469176a5c7044c8e782951fa9137639e90ed137e0d7497187c122c227ec26e930186f63d0a26ec34f09b94b8e1cd830f20e6269a917c28d145d46ce9ed9042a2cb0e047d34b1b832e2c6a876c5230e7a43b2881c6ed217d43b60cb90468df7424437d8a18a12343b439b887110de1ad432a9090946f0c8c0e846fba6ba28fc438886f2206)) (q (ReplayFast.packedGroup 6 0x43b496383570a4e4ed462f907d1235317e1db924506ae1bb40cd812713020b4c41f909b1f1215bc4c3c47513090b4e880897505a5260629383b707721cec95485f90ade10743fa806120d61c5c27186ab02660bfc837497795b6049c4bb88d292fb0c6c8b44977824e464c43c49758dda18e438c495da55226124a3c98f130e3f7c49148c5876e49144c3489b876e49144c04127a54e1ad42b081290046006487f8127220e437428e889b1189244e0ad8fde91370d4c184889b15b60d2483c88c6918b0044011801f00322b6c459489b95b6232a1c5c38b10690e4e189839c8337244c2ae8c5f0726226c0cd894712ba2b6c462495da1da244a497c6b921b913be37a84ee9227244c4be83931136066c4a3897712ba24bc91389751b9f0c3c48e49c7832605ca4aec91312fa0e4c44d819b128e25dc28a83b70dea13bc462835d061e4e1407f895c9227158462f8913254e2312489c3931136066c56d894690db058c1c74393872625dc6e78913138e2314436897d0aba20ac62f4dcf872625dc2ae929c98bf4ab449749c7872625dc0cec19d208521b61c9935d12ed0e4e29583b71c9e25d42a7850d10da46843fa8fd118be25f41c988c50ac63ec4952929d06a21bac8e28912872714ac1db8e4f12ea21b48d087f51fa2317c4be906b0336251c4e3826706ba244c497811b063a4a746e7837b25da49641c9910f1959373e39d8fab0d1232ca62fc19b128e12e41dc8561254e290c37791a3118a244c0ac8f8c92bb49144ba44ef8ac605a48d143718aba4ab20cdd22712ea066c48983170e7e0dcc4be8dcf118a0dc408d90bb11361a5c277892f02b60d8c263895c89df0dc428092ac86e3317c1b89197125d0dc639f819b12263c2c27790e10d2e489c4ba86b921ba25dc6e788c506e20dcc4be815b06c6131c0d1889a9e17489c4ba819b12261ae486e89770a1a373c4628c5f06e625f41db859900464a7444d80ff255a24bc151815b06c647a478584c6a1bb157429192e89b9f066c3c3891286e31cfc0cd8913062e1664011925d0546373c462837102461ee26e7d22712ea410c4bb854f0336244c39f831724ba24bc1b98b1d12f9317e39f819b1226489c5c9929d12f3068c62f496b842647420cdc19b12bb1d1c4bb419b8046166416a82a1244e25d4008895d12fa0db449782970336226c08580ff060a36c48d68dce833725744be836d125e489c4ba819b25722314086815b06be21b483f495da44e470c44d89750a9e14342b2886d274e1fd483590b72202231486e892e90db4aa44bc847b08fa25ac4ae92c310d9470e4ba850d1c0f03fc0888305238537b67038deca76b1ae42b1812325d14e9e4ba91a112ed445e2899116a73f0764149538d86aa2f52333c6010ccd4e2e1248ea6a6f7084498346418c0a19029afc29706060b728dcc11123714b4e39f8e289c0b03e49d34d3b9c0a34ea783ce6f05763c1a1bac375244f0edc92243758a3a0dd2196c1b5037639bc0da8e8f065a489a544c30925a51c5631c8714947f11d431c8cc6907714541cb87c10f8a1f2483590bd21362a2409847b3a20220ec3d98361147d15ae39d856aa0fb440441d87b3147f1ac483e44dda1da13721bcc5cb06f1137682181ab26be410c51f81a50352137224dc49b229d4dae32a91ae89bb02544ee89990e7a0d6426e535f831a26c299dc835159d28fe51f915f031a27ba97cc41f08360f3c8184a3fa0e628fc0c68998947f410c97c81ab012a0d740d4873d09bb2b6c4ef8333208a28fc26e52f9a086065c0d489b082d74e3c0b5483791f220da061c6b90636030a97ac6b90bf60c6c37352d7871a480283ec111052e41f23ffc7ff20b94b4e08885150ade4d043fa87f90f5e42f416e82b123bd032606493d2a22b0d6c829d1610612414a061c5230e8a030a70bc2672229349669292709c1f385c707529b822e3bc20c3c117018e061a92fc26504c6062a58ccb190e3134966929252a2d3048c35c91689f6f0c3c7db44d5861e135290ad21523dd42ce35b85e90dcd1ec685987b091ab382c46a8e1485ef0a8c17b525d86ce0ec2392c5b70e4948be1828e0aa20f0064011812725d143064fd8ce2a1673eb486647258d6a43048598724a0f7018c883502d807a042a7dbc0ff1f6d20361f49197028a40b420e456b8a3a491435290f120f61b7c2dc9135021215aa1bad2450d4a3574406411d832a0dd408e51f5a1f605cc2a5815f23e94126911901d0e21135e80e84d696e30d4c8244b11852e2c4205ec6ef01792d8e5b1847116e12d8e5b4846d16c53f4e0288fd3016a485e3b9879a9faf181c33b86329f7b15343778fbc8eeb17242f28fd71015199e33385cd08a202dc31f87bf0ee947fe0d9809d009a1d228e5c7ef0c7d46a60f985cb07ee00bc2d593190362185c92e519f8462070a8c7c61517551e8601c87a0a2ef08c43085167846200fc0e1515d8462489206dc26101b542560f685cb00a2497a69ac20721291f4e3e9861897572eac69b8d35047634f26f6cded1bf208ec6f94e079c0e09049c64e079c0e08cc71242258d020892753c03f1d4d4366020911a9bb300a421b8dd89c0743646f6823f1c05436611c82351be543261059222a0671d647ebd0170361381670282391c452eae5d58e07047238925d5c245047a380a041c08317553f3e28881110612) (ReplayFast.packedGroup 6 0x2114093849f111a145469383b312564dc491f87f9217a211c087830b1171211e09383b7061e04c489d80f909a624ca270c845024e127c4468515076e242c69383b312564dc491f87f9217a477c07c84d301fe24ca24fc845024e066c24f827d124d127e6938939258624ac23883b71c9e24cc8d088010f961fd4835813507ca127c4858847127a138445c8359060e09e446e484786b614ca24fcd2712724b0c4958471076e393c49991a10fea153c0d0852b09720ee49da8a43093e197449e449f876e0eec29592c31e6642c44608061115a144c2389241088e1fe424f910d119e178487a4845876e0eec86280e9088d210e35888bd119e12941ad8639265e468241dc47510e920e61a98912906f1bb41ab863916311e161ab883a8c7b11d48d087f9221a1fdc3ed854f0a260f9421283bf19d24e0a261c12320e10ff628684c2833b066c2ca85910cc618e433084af1ef9049e093819d07fa42bc43c43fd84fa049e0ce81270bf6255a1d9c3b707763b3a0cec1270766218c0ce88bd00220064520918885071fd490d419d8506049c1d98891033a0ff44a743b38c7a0ecc13e885b0f0e213a1d9c7b3076518f61d9819d07fa09f443943fd86c6056c28a91191fa21e243fa8841033625d41fe43b3850609f442543778d6a1cdc1bb42f7a562350a141c5950b220ecc17b863d0f0a0c8419380230b320b541528589052e0a0c402cf050fbe27a44df47df9e0a0afc4df478586420c9c011859905aa0a942ca85910b121b341418751852e3c1c401463d876618f4283873f228518f61d981a30642047c1d983510e7e18f435591428c7b0ecc67d852b0642068c0aa8595258a164417b827f0cc20edc72783270046166416a82a5033a162413882771d4e20dc31e815b02263e4c4a3463d864e008c2cc82d5054a4a5445643b38766049c43142f78766049c17b88628c7711d451445e3811217f472d42f787660c9c2f1885b06421664011811b0d720bda2f1c36f10b50ece0ce8127033609f41d944a5876e491446343b3876e253c922894b096a14342a783b312824a8c04292c3257611a472d894512a617f421288e1247a468479689570fea1fe4086811b106a1bbc39687af026a2b64487835109ca4d7a1d9c94f076e49144a5854f094a3f4483585e3076622f22f1c52b276a045c48791011e5912964a7847124c2252a1d9d0eb163a243c08d8f2c833b049c3a3818d10c5049e093819d0a460ecc39e880510950ece839819c85a7401c93f419d833a12941d9819b0bc60b4c4c785fb906a098c5a642d391361bb4212815b0aae154c16945e3876625bc2f192a11315178e1d9812711460674252815b06aa0c9c2f1891b02260d241808cc48bc7198c295819b0b2a166425c802307721644521929d063a1ae44c786610c720a8c64c83190b030c34472419d8766049c0ce90ed114506761d9819d022e3bc406388728a5b143c27544a583360ecc465812710fa0f044678019003e0044011855d253a22cc1a98391064e16542c8852526ba11a44698661071e18e471543c18e8a496a1d9c19b07660f0429583b7002212e401183b9003e00642529245118e3e243fa906b0a5a233c2c088d3148620d4459835106920c0483c458186ae25d2296c0110046007c00c873b2132234c37683570e2e440435588b313c24a7418e88ad061a326a252c19b07820edc25285810d6a4ae408690370f0a3f443ef87f51f1214b42b692452102261a296c3b70a5a1544727807f12da2d3496186352596257a252c3550336424c58e84752552153c252458182b60d542b28327076e166401188c5248a251c35c82a306320d24474830d20f10f0609383b310fa056c1aa83b70bf64914849889f115641fc41a8113071222221d9d13f024e066c1db83b3248a178c42188ab113e1bb41ab850d0a9e17ec8d091c519261fd444486af0d5a41ac9da89750e32149c453863b112a1cec1c38f6d077e0f0444c85810c52205430c8f728bf7066c23a92a9114d178e2b1852b253a045c97486ab1f623bc495283510dd6031c1a4885b060241e458f88c489c3045c95c44a5876e49144c242d386ae20e42708750826712948e0412792ee0d5c3768adb03360edc1d99245024e2114463851105a6232c7c487f50ff241ac88690bd0e321c5c4ba84e30c7a18ec35688cf13022304099806304f622b2169c3570022008c00f801905a641f445942d38e7a0edc92288c702520044011892f02160c3c07f8de705d23772093c3b7248a25dc1ab819b21da4b1c0938841100244044ba82d307fa246c4b1852727690ff61db92451f1225742b742d3876e491487692c703360b4c238856e85a743b468c41278eae066c87683b7248a25dc1ab8c5f1e16049c4af8f890fea41ac8808975122225948c083870e764aa40c98f71254212aa093c19b024e0d5c238885305a504ce1f2847102650b4e1ab86ed076e491487692c708e215bc3fa906b0e2e1ab438c863b0c7a138c4ba91010ff244341f283b305a6211c39d85fb0267445c09983fd0b4a0c4c2f145fb876e018c46d885b0bf6064c8e68e3890a743b40948011003246041c38193011a345c031897d10a53c2e4bb8c5f076e49140cd90ed258e155c44d8963096a0f947858d19923646040c988729a2f346468b873b09613c2e08891952201317e3ab83b7248a))) (q (q (ReplayFast.packedGroup 6 0x1f4467148ad900a050415a47558eaa3dba453c5b90b6e427a44fc2c11cc92266006808e90f30aac6f247d18fa23b02405c6cf1c51072602181c88fa307e472240c78246031c0c745a3897a35a2276d2bf01c90e163768357072e2c7c8c687c8833b0f6c0ce83d885af2dec5ba863916f907560a580928397014405a406b8fae1dac058402b89da318425d84bd190201ac1058c7f00560a8c1538c7c8057226461984ed18c201ac0fe8c77009e083c643802b03ce3104014824f191215142a184bb096e12f41a282a105aa3fa43cb879b0fa21d7c6ed8069190a0fc4801406b8a8a150c25d84bd00d6072c15182a105c20d0a0e5cc8118fa13b463082b10566315c9ba8c8a80d7320463f806b057e322a035c4ed18c215149ba8176805713b4630806b203a226461984ed18c201ac8f88c570056079c0fe820b041e31dc63f8c87009e172c2d18c8507ee0e143ac901703aa0b5416b81cb18f9168e276861118c101ae44c84ed18c2322c43c889f03ce07f4105820f18ee31fc64385a31f06321c2e58c33009e321401783f70bce202c40890170ebe0754182806a913f13b49bf8c60913313b4630820d10f24dd4645889918fe0afc640489b8b8a1b9244cc4ed18c221e401f84b7097a051408548958b4e07b42e585e4912317242f344ed89da0b246404889828a40b2393c3f70e4d13b62768c8a90f315140bb44ed89da31fc3678c8c89db0aec640447f89da4c3219fc3c5067e11fa43ac7650151217e028845110a749a43cd8773016d211634584b2907b12dc2a6450f8a1e2c3a409c813107a495c6e082c31bc5201640289bf1e0920164ea880490874e8c259483d9026495c15d82bf1b8d20ee3029271201e088a333c0510132199a419c6cd0e1d1e861ec919122c9194e3298b4c8f2b0fdc690478f87ee0f1a3a1c1bf167d117633f845c8a0f0d745c8405b8a0e016a393c02f26311c7e39d91b08e370d54849437180760dc21bac73b06e91bf62d58d5287a7038c79343b387660f4a1fec55107f913be25e84ee89cb007c27243c98b660f2237cc0611a9903560c880d48d7b16bc3d0449189220392336c03f26f510c6052843089cf145c273463d8a7e20ca2f1c1a90f1d164628a93848b034d844d5456982263f520b6c16d1f8913be27d92de89cb00748d544a58a264e1a24fc51521d111561ae8b82879300ec1e4442583c60bea1c6c6fd0d790e16095806a86e316cc8cc81c0800b001400192931efd02ae05591f30f7502ae019843901550db682384b0860f34140f58e7e852311b451d4283a43e26a20cfd01b038606762c2800b045d062e2d69252826738f46cf84511c6d049e1c6865f01b21c9c7aa871f0df10396072812702660dc442f4133831a03960728127126e04cc4c7838301ca04cc41a898e82670394099894f01ca226c25f8127126e4ab40c58b93241221ca0c5c73f12f104ce07281331196049c49b835d033a226c0c584bf1726465a0cec1630b32008c37a82a1068209541a2418b8d720dec94e8bf7063a160464b4133a1da039409384ef126d03960ce80e5026644c40c5419b870a48020c5c12725ae24f2099c19b093e06740728283024e0edc1b6818b033e18e449c81331256064c922873b1c6624ca0cfc46d0aa2109441e83070e360d6c48593b50a4e4e0c495418b8336049c2368551084a0edc493819f052220f4183871b06a249144998cc70166062a148c639052224e21b6c19d22620392183c46d0aa2136c27285690f2a423a141c127226224b2072c19d093e066c41d836d01ca25c41418973108a18e41db87ff248a25b2141c1270ef224b2072c49f033a20ec093819b01ca115423685510ada20043e586b50ac242bc5a68835124e18d41a883890506242c2938307220e178c46e4455893e067441d877901cb066c1b6812701ca24e44c9845504fa254a22ac46d0aa20d742b68b910fea45843718455114e1d0c13c88e688ab0dec35c929d063a2fdc64b830d11cd03962ca85910cc2066c1b6827d01ca18f423685510ada11543fa84a50cba4b9c1398906894b11b49c183b70772250429384a50c2e09cc04a463d8c2a11b48e440e5833611b42a8856d0ff620940938639127a0edc1dc88c50c7a25a4293827311f2185c33985df082e107407290c4894b3dec22a8e3b0cda03948b6436d824e066c2ca85911172233c252836d0cc2234c31c873f10a5129601180110032007c25288b3024e22e4461819b10ea210c86788d2908711b442148758b2a16440938875117112962ca8591119e066c46181271172129443ac7790cc11296236837f11a618e425291a10ff6209497382731161214e65a92ac908b09f44a2483b850206723a1c31307350a0e496892b0a262d8409a8282833b127c434819d10ea066c093885f08da0edc922873b00fe411434b919d21ad06760cd886908da049c42f8565076e491403f877910f206743a1873f10c51d0e23691a10c721fec41292e70ffe215c173884e893f066c1db849f108a214c427924500fe153c286874310c64f0441d88750ad21fd432e877910f11d0e24f83b7248a01fc422819b002216542c8858906da1d0c39f904510f220ec43a866116421a5c31c900921ae3da41638eae90a713bc4224847861e04b2422c49f024e217a24fc27d108a049c24f892689c318e45c4449f89c2) (ReplayFast.packedGroup 6 0x3c326d9ce8b1b0208d477443a7a02618ca1d1c3a7075a0e8c98143a79c2a3ca41d38f1a9b630d949594daf939a018c5094bb7976e2ec21d6c3ad1e85367e4b58d1488b718e422d44198ae610626b4c35121524b520a3c145028d331e22f921298c31ae463049118b4224423c7c5a50f1d02ae04c80aa88bb038422e47df85fe1f7a02dc4fb00b523a61dc8cc68d6700b447445d98876176234ac6b30d29031e1c380c69623093c86446fd805e1bf2272c01309c907362ac81cc901b14a44064a1986be2c4206dc0dd01b520763528a188eeb07cc3ba47358a22207231ec73b0e69051e0a3863c9a3f02747e94cdb8b4e425205dc19101752dd6818841e8c1f45041a345399a3e00da0abc15716e90dfe66d860f06fd137e26f8538998f16242cc8cc6817b1cbc05e4d5387720eec57e417d86aa05f2313c6a521e21cec86f86f50c4e1c2226fc4df0e2d077609281dd05f13536187849e9723043c5c84d43871e2b447a14d27852a0c62690cc810a05346605c8b57a42e075a1a3c16907020d1a35dc6bb19010d1e1a38b5683332c7c1cb84e909b6438a0c3c199030d118623080e49a2f08dc7b24d059f7e17fa03dc0e500f5155e1df8f4e8a73155c29c4cfb86ba385a674c35b06ae2e1a663c645077646f40724cc5848634da245c5f90a4e122a3dac6b90f6932d61868396823304640368154953b0c2454e43cd889a11241e6916a97ef1ae45fb4a5d8c72297264dc0d926d132660b483811f49325e12b8eec992741447c44c7f98fe1b8a646c3bf1831322e2df841a99130594150472b8dde1caa643cad90a6932160a58e289903197c072908298ff1a5c5d0472581f24f0a2b0c0e708990e262b08fab04da4a741c48725174131de9b88bd126e22efc9b884731795315e2388a968aeb12742ba4b198dda2c62620c11902a930ce97e84ae851b0c5c1464c218a8e15241a04c1f8a8e1c2a0c1c15b0dda0d8c0c14be59e52379443c82c51f0e3daa5d0c31d0d7247625b7c547088d1ee639f836f0f7102160428e4a875b0eb470e489b8b76226a57ec46701c9116e23a845a953b0d6c28a839718ee42fa18ac639248d0bd617a8c5717c90bd617a8afd032a31fc17aca9d03462a745b78ba1062a0bd4295873f0d723ccc373821911a92f1e4138f3296df0bd45e38c411056308254ecb6f153a30cc60f8c4118420bd45e383630e7e44b4717836f174131fe3cf8afc85eb431417a8be516df069c03f42f585ea2dba63bc52f27012dbe63b8be516de2bf41c0920100fd31de5d08c77188230846198c1f225a068c54e4c77832a2bf2620cc7715fa31048578be498fb068c7144c7798ae418c5f24c5f832238a217acb6f15fa048c1be82f500fd315e03f8b6f23262bf25b7cc4118420d7462f8b6f1c2e2f1a5b7cc33183e31046108c5f16de2e841ae81630dea0dec1a186b90732318462b87c898c3046c18e92e498bf0d245e38b6f27662e8262bd3bd15392dbe6208c2122c21f044158bc7060215a49a48295239e2dba620cc41153a1ad43968adb223e2f1a620c07f034220d41a890ff1742044c18090c518762f1a619c18d00fd2e461878cc49713048c17a4b8397062e2474382451aa12e2612082431af92e0e6cb8ea5047e3d6a5bac36312e92db60dc81bb20552d968928cd096c706ec0da82b496c307b475b4b0f9a62378411e8dca95b3345474781f91ebd295e67287109487290c187830114ad290e591830514b1290628a8e7c90f32904153887894833c4c15e8dd693d337f4709939b1f4238fc1668db88c4f189c3149245212e011489a911a93c34c248f7871089e7013c2e5920489e313c427985dc93b31bd41a249d587ee237222fc3b90776117c072449387720eec0728493230526fe98f870c93270a5c917450f8aa6143a350c6f10d421c2a328cb6316ee2db423b8b648c8b19440728644931714ac8598ce50e6a47623dcc52b21c2046c0b382db0f71147e28f8978930f00fc94691ef0dc125e6308897893032d3c1b18ac892f3485484f48c1a75a23046e445e98bd2339244fc979113e374a4bcc2a90556370a4bbc163068525ce4b98174928f488492d810a91ab23544a3896905b625b24a3c94711ab23544bc8e0d12ee0aec15f8def26ea38424bcc2a9055a0a9c1558e271be64dd46da48d59c2a382c46a82b1056636cc9ba8e1892ef382c70682bd1b6125ce2a5920692df0cf47ff834286f347548079266800b00141bc496d92da38546f982c11b6925b64b68df1058e36ca4b6c2bb057a36ba4b4d0db12d20b2415f8df092d3386415d8dfa92c715249b6495d93b211ec4e84947928e36dc7c3800d260d251e02193230b0e407a4a0cf1b1d02250416182c11e820b6c6ef49419e363a041548f0892730abc70947bd8c624e8a38ec7bd0fd1060e22f84610c6a02cc0c1871c925f1bbc396870c8157090c055492d925a24bc72a823d1a9524be12182371ac524b66c38e91046a3bba495c123070e2d5a489c90320c24d32488c66524f917662d580350789019603285d924e123e643a875a91d3169c0fc8f7e91cf013c0f5806891cb08d411c8c6491c3160c94448dd83e6234a46dc09b03d608d441d46958d3a1a52469c0292685233e2dd820f0bfd232e2938418918f204c9918804918b3d0c789832f1dd9230e1368918918339fc1558e6e8fa3)) (q (ReplayFast.packedGroup 6 0x1d8c7ec875d0f4e03ec7a7900526b6446c74781ab0c8608d487b80df1b5903ee68a83b507ea0f0c3a483c500d2019c07d85af035637947b5824f23e1030e68a8d85000a3d943df80c30bf23d62061cf650872030c7af866b07f2300a061c005181611a47b292af018608c4121823d1d1e3bb446782570fb246fa061c439005202c43b38fe11fb21bf47a790050b723a3c69a85ad018649423dfc56509663d6421c87a7946611f4510464181c638a231bc439086e3d9486c8f4e8bf303a4714459f992e36b2285ce8f0486321a1bec43908763d641b7c40d1e9d0a4e12e8ec8835734547478ad903d616d469a8ec8817309a46d6408585b2499a002c0051c22001404280b927ae0dbc0d5829286df08a47768231064e09c41b7824f1b0a3a3c04d8033043e49e43d2436f9dda08c492d8f650f9a1e8c3d28fe11fb21da41b783f104a236142ec88091e9d0dbe11880931a2a0dbc747818b15b207ac0fa8ec91e521b4c19282e31d610dbe11890051b0a3d3c04d8029087602ba05cc27b0171061637a8342817302e40424127859a379205ccca9195609bc8b84005824e061405c8127010a058c31b850b06fa048c533937711d209ec1b7827526ee0b541938ca91956097412b8ec91dda1ae42fc85270dbe3d7c89c901d20aa3a3c2cf85bd03da345c00246378172049c042827f14360e047a18f81148e0d6c4fe4127810a02e414081268be3144426a4557887210dc706422782261ac4653412782c632a46558f8104fe375c4e082271e864ddc204811b18c21ae418e852b1f564a7409342278cc60c9c130826304aa096c6d68f691dda3b2404e86050b9a089c3d387bf0c7e11447ac8685255d049e1a190ef0be23ee205cc0b9010a09cc09340b9810a049c0b180b91f4d10269a28bfb06ca2e5205cc12704e208a47768557089e08c40b1832704c2098c12d8dad1ed24bf4764809d23aa1734302854700a22adc3d187a71baa0d1405c87530f7e0a540eb8641060615a2093cca9195645c2042c085081202140c28085024e2ba413f8637070e3d0c50d8a0d06ae291a31bcae9010a2cac31b8a0d13fa291c88189a88c6f38a40ca86369657317c042436f9352024c1b78d1495d302148638126956f18143b8876f0ea64034932822303ce2a2e1188292824f02140938409832e38a2141cc01181211e460d4127824e155c0c28084824f02140938185832638a2093cfa9024e10240c28f591436036494d8283156e2832327c479146106160938409195212cc06c929b1f52193c9458e2913522a2c7a1818522522adc5e98b87061242fc79486eb0d8e1c2a55bca470dda42fc4fe4a8b99d22f4c1a98ba88c9f036494d8fa90c6f2ecc5ca8a8b0f662fea093c15d024d155e52284af1eb228e45184409832a38a2061c1eb1d91021604284090aae496c25384a1156e193c57486370186024c68a8bf315b62bb65028063139518de25084a724b6030c31b899e95d31284253925b0186024c68a8ae91329193e55b864f0aad2ba64dc8063135d2ade84c8d4316562ada31bc0931b5e34522abc2811bae14ac84c863717423eac97a85f90aae275c18e8a81861a3ca231bcd4316562ba2204c27f01090dbe513806313ad0216042836f150206342048aed16822d5c6a182d51bf63d0c5f98adb0c6e28425f9c9ad19f626725abc9ab15b6283a5a0d1af0d4a1a5c41a8351031a01fc2ad818d109621249b54aed831a28742048aed16560b540c68a1f14060d8c31b8f4296570e3c9378f4295db457c8d786b50a4632ac9cd910726d63c4c4928297121910260c68aed165626542048de3161a2b8c376830f033203e407f90f1160d10264e2840913692cae0c6884d109e4daa576c18d136d05f60ad817c956f2bb41c78ad315ba3d0a540c5fb15024ce47a1838f05aa2adc5958adb17a618dc5e84b2ba6723d0c5fc863717f5155e5ee8be70d4a46442ab8bf295af03fc2888412956f2a0499c8f43071e0b545548aab0c6f098c12a826104b63da47768dad1d9218dc31c8051013a2d5c05b4a8195d22b845848b0b08130d5c7a1838f05aa098c12a826104b63da47768dad1d9218dc31c8051013a34621b7c1ab215e02141b7840894a32c2441586e286df0dbc13b83171e863ca45288ab706c62a041888b2a956f2aac1888b4094a329441888ab6881338a40d38409262e0e8c56b8c7d15020c145c34c7d905627f256bcaab060a2ea2204ca5115c22c2c3d98ad687130dbc18b83b085f3097c7644085a4b6021207bc0f70a9902161c48c7d195232ac295808526723d0c1c7811b04da4a7435c8ba11f560c74284869d0d46478c67291130e1a404c0b08fcb06320be42ff81e10812412c7da40858a5632a46558ae915c22c2c1ab8f43071e046c5d08fab13821a8c8f1808503423cca1c4d25b0a562d3435a86ef0e1a1c2c921869d071232049cd8935210a2462708c1a91c5138367b2935b1e9d379e6fd8de69c170d5c4da4dfb86ba4a0a6f7c2071d91379e4da83571389378e6f38de3271a2ff26f3caeb161a0d5c5714de386ba0d8c5da41ab835638a26efc25f1415375e0d68e289ba70aa47894dc9a31e38921d3c5bf074d371e1188f9f0e1e4c7c17b4dc39ae239c411a8ed6998b38946628df2874f1df41d34db99ae239c41218f22884b1b0c2124db78c16454a6dace890552) (q (ReplayFast.packedGroup 6 0x3d3c00285bf00b603440358f4f00b63ad47af8059081a3d6400285bf07e2361474780ab046208d47eb8eed1ed2095c3348dad04a6336c76440ab80d63d3c02d8eb51ebe01041db85a71b0a00cc1e180a70ece3f847bf81f703da3ca476481b700ae3ecc1e9817480b701ac7a7805b000a093c308405b80d63d3c00280591b0a34542df83f100b63a3c68a8231046a3f5c7768f690c1a095c78782251b5a198c7af8ad90b4e17249b192030bc9016e6c283c31d1e00a405387670ec63f843ae8fdb0d663d7c02d8dad04ba239c764405b8d023c3c7768e8f1b0a4d8c14c81eb00b500160358f4f00b20fc46c28f65000a103475a837d0156083440440b98136180c6f2861d00623fca055cf5f1eca3d643358d851d1e02e476480ab095502e60f688950f261eea055c2430066168405584a903da016e17c8f68800b3d9402c806b1e9e361402d917700d63d3c6c2805900b634541f880050aca02e47ac840b1ebe16841348dad08ba3da433287751d9207f4404426980d63d3c2e380471b0a00a402c83f10afa1d9c3ae936303ce407a05cc06b1e9e361402c805b0b8e011c68a802907e210e405887670eba407c0f381fd264a013c764405b9d1e090c68a802907e200142b2805b1eb2102c7af8ad90d661e443b4857d1b5a11747b486652415016e74782430b5a34540148ca9195610e425480b11ed21d9c7f08f7f03ce2b640f58ddf0b9e3b2402d86cb080501ae035826901723d94147c5c101a3093c75340b980d609a402c83f11b0a0df405c8f59082a3d7c8ae85d90faa206c2d580050aca0dc448880991ed211746d640b9817208c411e928d1dda3d7c12b8dad01320a3a05cc5d90faa206c2d5837126ce026c04c8f6901723bb2035cd8500b209a40358f651d1e00142b28ca919560f0c1498231046a3bb430682251ebe0a3c7ac80e70d0a101c06884ae8527361402c826900d63d941e18e8f0b660fc40028565195232ac1b884371eb2039c3428407082a12bc7af80d11dda10147b485c9078e142c0f682928a17181481e81c0878f3da430285b3035e361401a83b51b5a119c14c85490f4605dc7ec880701f20f1c34c87e6880b117412f8dad1d9207b487b878b03810346125917104b2034498d4371806a32bc1e2406b9d1e00d41f8837d0bb2090c035426980b232a4655837104d2093c2e084050d0a18cc2ab91710c12404c385816f16223f7443c8f28880b093c285426986e234546c2803500b20fc47b285ab087617643ea87d710221dac3b08405046208f477682531d92269c7af81f30b964d8c2f28dad0cca09a47b4450b877a269c20d44058afa02bc6d6809b192d0dc668a8d85006a01641f88e8f0b660dc47b283c30a163d643428405046a3bb478782530b6a3b247af8ad911a510161e180050aca10147af86b30f161e447ed87690afa36b422e82571ed249ac7764405878632a465580a70ece3f8492981e703d607d47648f290baa016c36584048a1710dc92a43719d1e345401a843b0bb2090c1b887d703d61dac764857d095709746d6428784624c22109c5cf0426448207dc04d016d030e3d3847b25f501666c280c301f60164340868507863d7c7ac90d9051e3d3a02cc0fb0cc6030c6c280050aca3d941438f5901ce1a2433f84ab1ebe3da430080591d1e142c7a780410fc2449c04982150cb10166106803f0126023c02c805308ce15240ba813f02ed142e6c28fe303ee079c79480930513052c0a28178850f3d942348637050e0a2406e8dad0132142c7af868d04be3b241478f4f200a3a3c0f680aa851f0fcc147450b8cf63ad49468f691e9e3a3c01a85ab048612a2143c6371eca142c7af8a2107e63d3c80280410fc23a3c0498243050e2792285c6370cf63ad47b48f4f006a16ac254823104864a3474744a981623fc49b340fb81863614002856503163d64605863701f63d943d383c301c603740bc8557007a3a3c88d8f4f0b6649541f98f5f043216d481a909108c9062e07384b281f7030c6c28005087219043d340c39b0a030c07d8f650502062a147c4370357169492a418b9a2a1a147ac86811ebe0fe451084371e9e401456c827b139d03ee3318d15000a159407d8f590d1219fc7af8f690316113c2558289051e03846d6809903563d3c802850a8357168421d8b44831718047af85c91a2a06ac7a790051d1e2b64121818b23961e2a0d5c6010b4210ec3e98dda81f710e407d8281144103ee21c866300520fe41fa8f5f1e9e19ec8028f691d1e180412185ad1ff1030e68a8d85000a159406180fb1ebe12a47ac84b301d203840bc8dad009a06ac9a38f4e8357155c68a83f70355155e0bc824f23e243520d5cd151b0a32a46558e8f0356493411882351dda45c40ba854b05c912a66c280c3078603ec7af8d15000a11a460583f9095211ec21b855714523d3c80285bf223641840bb81ab0c86152459e80df08c60a148a444a987f200a460180a90cd21d9c7b48fe11fb237647a790050b7e3a3c8a482310d650f0e04d80990b3d03ee68a8029000a15942da8f0f1a6a3bb4764809b009e03ec7ac84b3095203842278dad016e1dbc3b2857d046208d447088cf1d1d03ee2da8f0f1dda001407d847b08ee10dc5148f4f200a3a3c0d58235167a0a145b540fb9a2a16d469a8ec9009e3c3c776809b036600a400280a90ece) (ReplayFast.packedGroup 6 0x16e02d8a448b3f36a411a8da2895312a465d4557805e1e3a235cc0b182a308c2358c2881eb03d414e450ba6ca0b92255cf511a160fdc7a2428397fe0a0a254cced046a3342230cd5b1afa32ec3938d7888bb3b9411a8e8688970574436443987720eec230440b82ea431498e440780160f7a1b8c37102f1101600780210215100e01588e518850f4e34e90ac879316f478843c79d0e35f411a8ee487873a0476f82351aed0df67018d3686e305dc0ae81ac86df1054897436d9dc648e46bd42f981be389216cc0e91c49015602a883085a700fc98340978d8a1b4489180968527013c9924291889630ca134c4b1260a12ca003c59907763204003424b85863d5a0e0c1c121823ada0e0c1c103d627ec73841c199a207a467f40fd81fa070479081e91d0d084e1098f4707f23422109c3f307ea34320e9c2a9058237420e0c1c101f9073e0e78e8719a207ec73841cf839e07d40fb8d0c839f3c840fc8cfe838307c40f68e708297052c3e841b19b5634b41218da28357090c6bb414b829607b40f98cd082973a1c68681eb1d8103f67608e4503ee3ada068cf531d0a090c6bd40b9828206b2058d141031d02be7ec86bc815b026407e4003815a000c05840ab82262862048d08d0121025e04780930a561c8202ccfdb03a500ee2e485cd1d8100b60a58e24800f0ee457e4005800e02ac016828f049e34544d38f5f000a07cc17c4005800e02ac016824f134e3d7c1478d15000a10cc6c283c30052097c764804f0076110c7ac83f901521ce4034403b800a10cc00380ab005a093c1478d15134e3d7c12f81cf1d9100b600380ab000a10cc747802d03ce016468a825f1d9207b47af903507e210447a780d1007616cc1e28eed0fae1dac6c2823505a5016674781eb05f100b674780ab000e0014219802d1a2a03447768d85006608d416987671fc23dfc0e085a71e9e3d7c10c8411206900b67478007015619dc002843300b23b2402780d11dda361411a82d3005a1d9c3b18f5f0ea61d7487b85b50b9e4c946d683f1012e416479440ab800a10cc7b280af1ebe16846c281ab0426079c0d88d1501563d64226866b0b8e3f949c5932b046202e477640ab800e06c468a81ab007e084c0f380051eca02bc7af8d850866039c13282591b5a3bb404c823d24fe1e943b48fe7006a0dbc0554213800e3d940578f5f1b0a097c76485cb04be3b241328dad04b23bb4301823d1ba906c60578f5f00b23b240028d85005210cc1098dad013202a43b387530361084e1328006839f1c9c7a740af9eca001c002867b0b9e36140d588cf015e001c12c8eed047a026c002843300520a420d5c0051b0a3d942198e8f048603447308eec81a3096400340af9a2a0344208844c812f013c1308f4305b2073a02cc25f000f00142198f69012e001c1478d1500b23d7c0578ec903e636141e18029042649c207ec02904d102be02c8f5f012e001c147824f000a10cc0fe8fe51b0a3d3c9d283c30355016604b8007049e269a003ce8f000e01646d682572459016674780af1ebe016476481ed1ed2001421992690f2e1d946c283c3006602a202cce8f00b2001a057c0071d1e02bc91640db8b6600ec0f5804f07ea4adc93240af800a025c747824b000e016476486811ed210cc12b8dad00a236141e1803301521d9c3b187530eda49a405b8a0b03d6113c2288d151eb2039c20a92870dba0ea41b6405984a648b2003ce8f000e3bb47b48605000a10cc02c402d800a10cc359802d0f21001e74780071ebe169c7b482571b5a094c76481ed24d21e5c3c692511b09001e7478f69000a10cc003829280b336141e180da805b1da41698d84800f025c747824b1ed2001421982571b5a00b412982191d9214d40288a0b1b0a0f0c01980af0ece1d8c3b680071e9e110c7ac8451016d001e7ec81af076a0f2400384bf01da03f44448de4805b3a3c12582571b5a3da468a802d1b0a15f43b3875300b214d49348dee8497025c7b48005086608c412582939b0a3bb41e1860501b735d41694097812e0a4c11892251eca036c7474293812e08c47b48f6505260dc4776823d1b090dc668a80050866094c76489a71ebe07cc6c2802904ae36b404c826885273a3c04b81279eca036e1218d84812f3da47b28601000a10cc0938f5f0b921994488881510323f6c3f78fd905260dc468a820d007e0df4776829924d618fc6d68097089e036a1bec20d271609242e285c71ed63d3c7cc937f1bc90dc67b480050866244440d8769102a405c1b881b11d910dc6002843304a63bb46c2809b005202ba149cf69000a10cc48888151fb6405c74782931dda0a646d6825d1d9207b40e942d3806640ba149c0050866244440c8fe11d1e094c76481ed0f763612093cf65024e367c6c28005086600a4149820f04923faa093cf65000a10cc7478d850066049c149cdbf1dd90a4616980ae824f3a3c0028f691eca0a4468a8d850066086421982531d92095c6d680990cce02bc7ac876701ce10547f080930f76282c3698145024e3daa148ce8f0b5a3da400282931dda0a44219825d1b5a3ebc14c42938b5a094c148cec903d63492134d26904271f1c05440d1882a03420c5c029013223e49b140ab8126023c02b8ec903e202aa068c679042502ae6428f2880d71a2420a818a80b70a44519405983d6094c764400580d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1745368a3f14e6017435c91970e4a44d2162c05d0a1a153c88e87f5029e02542b281ad058a0b2c1fd89eb14da19741408a7287f70174286854f223a1fec4128a4b158e03fc3f386970d723e7c89a861516662b32165c2c500ba14342a7911d0ff242f43fa906b026a053c04a82cb1586292c56380ff061e2d7c0988ac50dea13a481f83bd89c22b32165c05d0a1a153c88e87f9221a1fdc3ed87f5029e02542b287ff010e05fc32889eb14d221fc4418a6d14d60f9422983bf07fa0fec21e86990c350b1602e8565029e06b4286854f223a1fdc7d68095077a13741ae808713d629a45358b5f07fa0b2c162907893d701740a78095130314342a7911d0ff2240685e85f089bb0174286854f1586292c07f8b5f098a4e5c56243bd80ba14342a7911d0ff242f43fb8fad0fea053c04a848d07ce137452580ff061e13141de812c89bb1ffc0bf86352679053e25f839118da053c26e48ff8a9e48343fc90bd01fe127c5ad92d2904f431453244dda18a13723d3c6ed0d62209a26ec4dd0f4e01748da879f157d1e9e3d384dc904f044c0ad934f03051e9e649805c89bb2d0c02e854f163a1e7c55e422da16e26c20a7d0c50f0e09f44d8805d0a9e09f458e89de822b3ac470293a880bb137402e8115159608b404a827d13d504568c989ea80bb26044f581a111fe24045e3898113d623fc4808827169214ac4c080f913d606844fd8b51022a053c14b809506020d246478c911e021e9c13c813926fe017429a49fb90e227aa4c5c6f52072430c39d9044930327ac4b1c1a102f11f861808c3a8ea31bb41a48a86822b2d441908115020a0a3439f87b513c21d445a441158642059c0a8811501ea1cfc3f04939a5de465a488c3570dda0d240cc80f901fe23e687882d6845b29c41168adb11d22d42116c911170223e4116491197020d745389053169123e6538835d061e17c485e87c5073523a63968835208a0ccc1a886970ab60b5a116c2d714e208b432b80948ad739cc1648f2a845b147425b86b911fe24041ae8adb16a2058c2b592450d4a3e7c37a8b7f26e60dec116874b0f1e110c3be8b6916ee11cc65648e7a1e6066240ec3b70e7e357440e48e586123e6a324c5310a5e0cd224bc5f11a9a43cc16b40c181822b0222bc8851102047216bc2d709ba2de216bc2d71592464c03f43198f821f2409a909b08ad0b5e4728b7d05ae2d1c18c882b169d0c664728b7d05ae2d1c8968a6f0632125c04a431991ca2df416b8b47225a29bc283831910562d3c1b286f521f64f341808569072e0a5415791d31bfa1b3c6f84319834201fa16bc8e516fa0b5c18c8a6f0c920d749dd919d1a99192647d90c486330c641468094863323945be850706ba0c64851853486332fdc16bc6b911ca2df40bd8b4f13020b5c14680950a0e0d241798397052a0c3418c8534851b068c14642d791ca2df45a786ed02f626045378b1d277a099c3e6883f0fea1c6431a88e70e762dec16b84a50c922d9a473ca6f15b6025447d838891cb239404a827d00fd239687f8b4706b2044c39683011876346c5a748d3a7ce234c756823b1cbd234e11982411dfd22661bd9376912b0d0c17089d89113452c71a817690f307cc6a0486d90da34a41228da690db090411f8d2e906320c4120823f1a7920c669982451bf1206e4b6872512d120667018d3e86fb380c915837c902b096412b8d5281970f54682407b819601ea327c3b7214e0392127c711049e1fba2a1c0c3144e193c52242bda73642b414f41d3a496074c15e82a71b7914f62a1853d23c6444a3f0cbe510f21f82090d11302411ee62978db0851b0a343dc48079d7633ac0fa8e4c8fdf20147d0881283bf17b40ef47e1a62a377220bc3b9076e105a3eac07726151f4e0398c4088431f4c28283ef08411f4e79c84670a9202c235bc6b70a4e4f3a3e8c1e919bd1f362a8854f05e91f1e07f8a408f7f18947ca909714791eee14b90d08f6b3e848fc829c81571bb435880aa8f4f3c4c7d08de487db0fa41f684ac8f272e2c24f4791810e431238ece2923ea37f479a8938800f03940658006802b005444c40078b12001a364c71d219919c61d28f28877b0ef403088ca8acf159c23e85e10ce1017636486d90a1201746708e691c8207cc666478f896e30e238ac71508ea315a38acaa308fa2a42368c71508f61b4238aca9f08ea2a6a2e4c6cf275112ae237871488d717242554283850611aa0e9c2bb03a515f6014857c8f170c743da47758b3623a234ac6f10d290f3696083cc89e707cc279476b8e76262a3aec6b721dd1d261a78cb48e73093c4b1472786922dc2390c8f10dc91bfe06c80e516a91b7637f91a68da311b455146cb86ba19fa362c47714251af634686e28a0f0d74283468da28e440233fc3990a0f1f042838fd120d614c429792b48cf7143493d467982b23f7a04fc1b9013e108232cc4d500fd190610a86e68c7f299c64444d58a2e135231bc6ed033113562a980ff077e409426a445595a2115230ec3571631182645a89f28c0709e419245f9956a49d4594445588aa4a045cc45d9943e12ae25589b688ab11542ec45e5951e29f41b18a4c82af055c8c2452d896a14b22eccadd15a517261ae8e0a8b732b6c50845ad861e43e2113c2270dc516ae8c086e282fb043c0be44ab86c6280a109c2130955169e1e4909720dd) (ReplayFast.packedGroup 6 0x2b341d984a51585045e06b809500ba020c5a58309022e04b47c482d7232643c456780f906b21642096c05d0a2a020c3fa87f91fa242f48ef80f902ee05640ae8f8d159d045e04189ee81af065406b921d1579035e08b80d7045a04b402e8515059508b602e8515045a0b2e70382d6851704448dd422d8106035c5a981170a3a1ed44bc829723a6264c36789e8832b045c06b8195045a0b5c28e87b512f21a948e9412d8e6e14740968e28845b01747c487f51fa243ac04190af16a5065608b80d7010601745a58b430e6e38a40ca82d71f121fd47e8929106560ddc12c8e08832b020c5a587370a3a04b64bc8dfd055e27a208bc129072223ec0d3808313de1a9484e40d7825243141c893d111f5020e0ca808305ae195c06b819501060b5c28e8979022e04b411682ff0642298c41583650ad229941d182af06d237d2116c19501060b5c28e8979022e04b44b68969020e475c531882b06ca29941b48e0e81af065404182d7022e035c02e912d0cae27720d9c81d2489065608b805d012a0d740ca93bb092d06560ca80d713310656041914505ad05fe283835d072d045e08b80d71361054699191d2825b035c08b808305ae01742b2851d21e245143528979020606b432b873f27a20a74758411d8c8644aa06bc0d7010623e206bc05d01f2035c0d38095023a141c1ae8151010e04b404a808305ae0424083839b012a020c16b8301061a298c29a81558dea1a94922870f043a446a0a8c0d7034e025408e835d00ba141c04182d7020e0544532851d069225e41798397052a1a943ef415181ae069c04a811d06ba03e402e812d861e164208ec0d7034e025404182d7020e03e408b8a4b061e047455f86ed06920d5c0cc411d81ae069c04a811701060b5c0838a4b00ba14540b780f9023a1fe485e91df157a04b437a81b30e1e045c45788b101060b5c28e862726e64cfa096c11701060b5c45783b3158603e402e81071496145406b81a7012a0c3c0b7811d0ff242f409884e90fea41ac09a86f50f1e4e741de8ac6823b045c457808305ae01742b7911d0aa21bd4562878f07662b1c2388ac281af020c16b8107022e035c096811d116222bc5608125157a1ecc0a8411d81060b5c08380d7025a13d44bc80f900ba43140aa817f1582049462d811c82ff017432788ef251e23da0aac08305ae06ec8e984cf248904b608b808305ae292c442888115820494531882b104d035e06b812d01060b5c083815502fe0bfc0ca8a630ad20a5428e897923a61b3c34f871c832b0bfc02e8317012a0606283839a82ff020c16b851d12f206020aac0d7025a03e402e811d82aa164206bc12d023a020c16b810701f2045c02e8a4b0a2a035c88e87f50ff241ac85e817f0dd64f340ca813102222af40d989690413474c1708df51c3a0b2471641b381061a9416b419581060b5c17f81818d4a25a20bfc05d022e020c16b81071496145407c871709d204c40aac30f06220254145853481af045c458808305ae2b0402e852f0aa22b141d990c50af62b0c55f8acd094a1fd4835871912ea18d406b8ac6825b045c096827d012a0d5c0a8d0c5157d04b61ae827d0129047608b81bb037222bc08e836306a20cf4476411d81060b5c08380f9022e017444088af225a4eec24f88eb05fe1ae49704117a326047404a811701060b5c0a88155174604b20aac083029e0b5a0a8c11727722662096ca630ea2299208ec11701060b5c5d18456822f020c16b812d022e0dac9bb811c822f04b43c3808305ae045c08ec19502ba47f4072811c825b04b404182d713be053e352924502ba158c25b83331f3e1bd439d83a6825b02541878910822f23b43d988ea810708b4096814f012a0174286854f223a1fd43fb87b720d63eb40c086ed06ae1c5c38c86ab0d5e1ab4165852b0106045c1a4891d05fe0c340a881550a6a03e43f384c50d2e1a6c16182ad076a1b94198928d041206cc30287551bd5020e0a7809502fe0174286854f223a1fd48359101025a2af408d891d061a14d404189b0859706040bf814f012a0174165805d0a1a153c88e87f520d644040a78095025a373c0ae917f14c506060bf8abf025a1e7a0bfc05d029e0254286854f223a1fd41fd818102b205fa1fdc05d029e02542a78b1d0a1a42dc1168b430d720d740968c6f14ca14ac0b3831d1e6603e43f386970dca4a3440d42c5871a2b94390422d82c605fe0ba812d829e025402e850d0a9e44743fa812d045a0b141fd87ff163a05fc31a80b31aa6068435c831d04da14ac372904f13be02cc6a9805d02c6021c7cf88e10b6a4152162c2c507f510961bd842520a90fee09681a1032226c2162c05d0a1a153c88e87f71f5a1a5c86680f9025a068458e919713bd08b6096819103420174286854f045a2772096c05d0a1a153c09682c514c642dc525819313310b16096805d029e02547e789dd032604b402e850d0a9e44743fc90bd029e02542f88abc825b01742a7814f012a0b140968b1d0597373c525412d80ba053c162812d0a1a153c88e87f9217a025455f85f114c90b160968193133201740a78095061e24744ef412d858a064c7d482cb13320174286854f223a1fe485e814f012a0c3c07f812d12fa278a165c2cb13ce299c059805d147e0fec35c805d27321a5c89a89ec87f7017423689ed27822792165ca670166)) (q (ReplayFast.packedGroup 6 0x3a40bc425181160edc07080df1c6101ee045864f01ca00441dd807a833704b431a808b243211ec3fd882525ce060e139805c825b022c22f80e11aa501ee293915501ba4b6a003c08b011a193c8c984ed076e491409680d712a6253c4a288bd124e252c23d91a10fea41ac2cd812d0116039400883bb00460ee4003807b12ae119c1b186ed0e4504b613e808a81af1244045408d8926022e046808b01ca123c439408d811603941db91c7076e49142b2808b025a023406b807e825b03941db848a811b022c09680e5076e123c451808d10fa4914276864d25421f344468b1d115502363ba808b825a212c0cd90ed0306218c1db80e50336022c9a58867109e453c2418869248a1962045c523025a039400880190116023424485fd082d093e07f88468337066c1db8873049e14540c188631f121fe485e85f10516213c9da885a849f491403f419b8a3a149c03f819b01af03fc06b419b8a4e066c1db87bc833716542c4819b0c66489c0c1812d055a2e4c1b8419b8b1200440cd41d39f5206b20cdd0090589060e276873f076e4914138812d00221664011858903062e4c1519009075223020c1c3b7248a2e4c0bc412d802216542c4812d030609c402e90090e7e102c40c41838336166401180e50abe4a7409690c5054a410c1db9245090a11541c78183124647ac49e41838022008c00f80190306246c459891724ee242a0c1c18303a61d4445c41d3830642941288936830703941dd83b9117a243c49381d302261ac42348182834b1214072412d8322068c096413da5d60172096c1a501ca157c94e83b700220eec011801f0b1200642768485025a218c22a838f088e471c24087bd00ba402494b834f078504b6072855f253a0b5c18c84ed0b32008c1508011003e006413a85fb04de205422a838f259202f4127816f056a04f4096424f89da03942af83bb097205dc2a681410e0a1c0c127431989da00442ca8023003e162400c805d20124a5c2fd8455071e24b4342863285af10e4132845e858b205405e42ad81ca0edc1dd8a7a84a346d449941d3929e22f4487894b253e249a0cdc0110046166c0cac6ff253504f6072855f076e1b3c36a86d324b604f43bf4189854e0ab4713412d83a6250208bc7cd0ad9035e434807f10e62d7c43340bd84a20bdc02e409586a60a5c1cb87c10f921edc84d86492239020e18d82c480bb020c02e80bd012a035c53a899921ce066c5258791022d035e04a86f502c601740ca90fb20b603e416b87e70d2e1c2c18c812d00ba02540ca816320b60b5c87d80f90fce1bd434b870b06321e449e681010312474c06b898a831302540ca86f521f6058c82d82d70312017218cc0830e5a27ba0cac08300ba06440d089b113de021c87381178e5a2d344978aaf20890256041809510ae215437d89ee812b020c02e819506320254483890516a6047416b8f890fea3f448758b4b01af01740418907120a047416b8f890fea3f440d08bc701ad025602e831906620b5c7c487f71f5a0dac04a88ef022d0dae0d0805d06e61ccc92487b513c2045208bc3190dde025447686a6812b02540d08349022d0cc60d092d0863302f40418a750662020c05e8a7514ca065402e8f890fea3f4487590ff14c5065605e8083025a065453a412d86d6020c18c8905025a22ba1b5c083120e4a9c45843198176017418c82d701062b3c377818912c50c660d091930c8622c4457912a832b4b5c525411d834204720c4c0f90fce1a5c844412d8dde01740c88ba3259a06243fe82d701f24f343da8c710fcd045e3968e2881af020c05e8a7502ce05cc5a58163236d02f605e80d70106045c2d489ee822f045c04180d7017a417c567805d0f222dcc97987f9217a058c58b809520ca353208bc0d70b5202f606b80bd012a0dcc05e8095010609f44f740bd861e045c0ca83a306ee0d2402e83970f92426c1b5805d0a2a44742a880d7096e0c6485088af11622b1405e812c8633017428a911d0aa21bbc4d8831913ca057461c89e68747020c4f79193159e0dde0878c3a86d741e416b431990aa215c02e85151f1215bc16b8475017a27b208bc117032a0c62198c2d706571a94845431980ba043c28a916e83b317bc8bd4195832a0d540418ffd16a506561a880d7032a2e24041933a832b0d4408b80832676035c04189ef26fa035c02e8fa913ce0d440919071016614544f684750ade0c643fa8135032a14d41a48392832b279c02e89ed08ea020c4f786c1024605742b181d905fa1cac2d186350cb611642118fbc822f2afc06b808307162d4a06bc0d7012a0cc41958117032a0d641a98abe832b035c0ca83310656045c04a89b10612044461d89de822f1de408b433186622d0c08b8f5d032a01741988b4301ae04a42b281ad21890cc606b809506562b6c55e432ba27e045a0cac11701ae06541958b4306624b5c55e433195b60252195c195022e035c04a819b11d22af20cac05d0a2a381c0ca422d82ba271a0cac0d7012a0c24088811700ba145416b8195045a05740c9817301f204c485e87f9223a154495388f5018108b619582d7032a035c04a805d0a2a2b142a8911d0ff242f4116432b85ae017406b809506120d64165d0f30b21065608b80d7012a017428a8195045b43cc8ef419580ba1ddc85e8fd10ff2447429893951f1a464c096c05d115e) (ReplayFast.packedGroup 6 0x39c2064c0c901a10b167a882451b1d03260648241048a353a15fc0db1d6d08a6114805c8577439479842ad848209146a342a184b202f2125c2a104963a12150c2bb057e3a82139ca4306060c341888a7684db2504135c56b057e0aec749425197e22f745f7847317f105960b28a67207108de9d08a1a836f14ac37240f78b4603da0cdc807060e07bc3e8414d8abe12bc00e8cb2824f397411f8d6a822b04547478d57048a3ab208ac127048208fc6ce40c99d3a08fc6c840ab90623312010c2710041016e6348c6b0a99008613b819e803b016c51c801d08ea28c200eca391459005e01e92fe801f0534007801d1176005c5d38860802f0534007801d1176005c0d2888f227e243449287b312a90076007814d034a249400b890d033600744a49145111e0c14064401d924a00840ad817b121a0a5c0da81bb022a06dc00e8955071e1bb40558e65066a0b0c36441b7822a24340898925004205ec14b81b9036a06ec2fd8955071e1ac491d82bb05921ec416e411582f624344928297037206d40dd80f9022a0b1c91d85fb071d0456492802102f6243414b81b5037600744aa838f113e02aa00ec1bb0e5a3c4a00bc14d001e005c0d28924802f003c0a686b9036e06ec00e88bb0246005a00ec19b001e0534136888f0aca05ec0ad8021003a06b4064831104f2237a064c02102b642d439a80f904d500861a88363106a255200ec26d003a1a9411b401d801e0534447819b036a06ec4a4840501fe39ac2634017870e0bf2007c00f025203240da81bb0e760944156400f81920534010800f003a06ec00b81150e7609cc43d81a504da22dc4598353052e3c5c84c838e84e7247c42482810191045612882730336032439d81a5036a06ec4988f890fee3eb408a427381920c9c1a483550e76094484c819b02f60534139817b036a06ec9a988c1071e0bfc1369079113909ce0a6840504da0e3c7a1425181921cec0da81bb0d4a3ac2064c273019217ec128835506ae2342128c349054206d40dd825123a6202c70a425186920a8412881b9036a02f4383800484a30d240da81bb16c622b407c82510dda33ec0cc887a854306e40da81bb0fbe02f43838dd3065909ce06485fb0336069449d88b70a0e0d741cd830f111609b41808908819303240d2919310b9032606482ff06020c3c139826d174e2162139c1b70376221c0918b96819317ec0cd80c904e60d5c3768349150e0e1483c8397163e15443e287c909d2136c85e909b054243c407c8131114a225c252874b11250a8648a830b00fd09ce0648ba304e624744c1427397464a6c5d380b300fe28fc06c886a8193264406488a9174e21da064c3490a2a025449081230d724de41a8934110ee11d4064897a84a3234456d88a8833709cc0cd86ef271e24d412882a103761cb416288a1210a230a162c19b0e5a06d40dd812906560ab620293a884e709cc0cd91af208606a434b935d04a220d419583511092156c03f427383361cc482181a9109a008400780e5032e251a128c14d10c205344a68d0303370534128819b034a09ca154c685017909ce49288610b2e06d4007858b0bc609cc140827912860174319895111be0d340df86171d1109ae878894884a3066c876825104d641cc43d426b836a06ec094873d27523ac4352840484a309ac12882a9061e06d40dd839b01ba03e415a85c924950aa60cd826b20e6069444582a7869233ea137c26f00b909ae0cd814d0372008413582a702ba0aa449d838112dd0aa64aa8197124206ec1a48f02854f24840a689550376069449d82a3871e1c9a135c14d04a2066c2bc88d104d6226449d426b92aa0d240ad8b9104da22a2128c19b029a06e40dd8351067a09444aa893b0e4e0d54490844511a109460dc81bb03360d4419e814d04a224941b08363121a15e445d4251837206ec1a8833d06ba0d6c1ab88b70af224220cdc007029a0084007894d131a066c1ae835b06ae232448c893502461bd41a3419b829a25340cd898d04d60a84826814d129a263412882a18692069449a425184a209ae37586ed271e24d2128c19b118622840cc80f901fe43c44bf419b8602066c48c4237836a06ec8e9419b861e09b4450414d829a06e40da81bb074a0e7c0cd802305760a9c73741a58dea4e3a0cdc1b503763a3c78982a9073e19c20a6c14d037206ec19e827d10b90536138805d037206d40dd834d029a066c7318237065223141d587071009066e0a6827100ba0d340dc81bb067a06d419783ad12810536138805d069a06e40da81bb1da2394c1548ed707562312096cf1500b903960cb91f681bb1f1485e87c120d63f4488c8f9121d1035e16d901126450236003852b0232053467c8170811714ac87f8179218a001c5a686b50e5a1bbc7d086550d2a1c249218c8080f708fc72c402384e2017473f867104663b7200fc0070e220f2429185d080330d34135401191a60ebc6f64007876e491400380110032022c327808d05ea26144af85130335006604580e5076e0eec1dc848d22aa0374465401180f6001e06b84ed126e001c096808b0c9e023400885950046007c2c48019034a263c13c8273102a098c1ab92c900ba18cc496407b897e01ec09686350116193c046854f04a225644b8856704f2238a128c50d097e01ec045864f011a066c4b29231077e2d7c07c82510872))) (q (q (ReplayFast.packedGroup 6 0x2f2202ec14d259a378c34b808b02da45143e6800f08a62f3c571850d07fa141c5e090b70dc601747d187491659114e0a6808b02da0ca61a4800482db45143e68bfd176a2fa40b692cd163a2baa0b6d14517ea003c29580f905b62d7c34a8bdf0fce1a5c0b6857b1d6105360459145029a2ff45fa84530a1a153c37190b9216e2baa0a6c14d069e00120a6d0450d3a4abc045800f0a5616741948871029a127c06184b3196238dc8ce8de9026e05043ae449fa08a1a74957800f0652167424f42db9f420b6c5d044eba3ae2762229d0450d46058c4a8811b063a10921d7cbb50dc60ebc4a88ed50c1e2fa42298aeb02b6044c1b086b10a9e143425a855521d641fc3c0878308d2458c27583e30f4d114e94d92cd01a60dca1d7c1a11439048639e845280bb048402e423184620eba0a7c231029d05b60b6805c84e309c402e450b8462142a205c2310815147e118851e8c4f18ac02e46259932017230fd20700b9186e11889e08c2f08c447046118e720172307c97300b917de11889868bdf41d402e42e584620b920cec231033917a6118931a8bc708c49cf45d184624dfa2e4c2312091089611882248b6f08c48a445a984623f5a2d3cfed00b91676590805c8b3708c44d34599846240722cbc231263d165611893cc8b1308c497b457b84624c9a2b6c23123f515ae11893208acf473c02e455b84624a1a29ec231252d14de11892228a6b08c48f84513846245c2268c23109a113b61188fe489d308c43ec432986520172270c62500b90926124805c89bf08c480d41c78462071a13ac27500b908be118822e89bb18bc02e4285850a017226bd18700b9133e318805c82430c747d58ba10d6e16dc34e812088a7456c28c90f10d4a491435084c90e161c4402286f30886446c22984d08997048402e44c99aba1aa448144c58d4a49146ae891285cf125c045818d05cd12e683584de87730ee466342e7a0e612e452489ab098a1b8c08886b1143a0c3c87689c320ae0b9c1a7805c898b28744d5830f1636270c1ae84c501ba03e407f84c7a1e201fa262ca1d1636270c1ae830f072e0d3c18344b9943a283c83990ed13562b6c4e144978e8e022a244c277033d0dfe138805d069a0012045c08b04e201741bf8bd1069a1cfc002437f81162c5c522408b811630c43779089011630c44c4838485cf0c24971416d8c5e114a045c16d1552022c5e88bf906921ecc3718adb16120d5c376830f033203fc24b8c2c81172fe40b68aa9061e022c02e82e716120dfc97186e287274d6402e42e781160a8e173805c82db0a8c0b686e316120e4c5e88bf90602022c1ead2e300b90e4e528816d82da0dfe0458307a5da01720b6cb0917f20a9c5e8408b948a09e4045830716122fe41a7848915522b6c5e8837b02c60c3c1188989167e1d0c1c987c5217a17c461684b709ae39c47478e810d9e1ae41ae838d186234840b683d506fd12265228bf9069e022c11881a104f20c740b38b3f0e864dfc1868e70860f022c0ae80c71489022e0458b0902ba4624522408b8dc6022c5fc8aa906120c1c9788bd0860f2aa45fc91150ef230c2045ca450dc608c40d0808b184609e459f90c5060e1ed494a8bd081171b8c0d084330462022c5e886f521f6430c244408b97f206844c490a5011630c224fc6b70bd6203224bc38b21e230c407c863685474a6c4c482a2891b132c29b84c8872321c437a872d0722465c0828101091a004c1bd816a891b45142468493949201fc248c54f163a283a246c00f06e61ae418e811b0901120e9d5805c89030dec98741e18e7a1cfc007852b07222fe48a2872d17ea2ff42a78b1d236a2ed437181630dea046c18e86b906f6109417d89770d46226c0f0822b06e6204a1c8c91f07221cfc57543918e5a070e0e182cf961a4a6c4c882a3a59a041408086fe8387120439e852b123e2334584848303860c8c3e982d683871204389873d123e2c2424181c3059e4314371839115c63e8415142cf863a4bb446a41c389021cf448f8b0909062ae4186810501f201740e1834f037e123416787ad0f860e541ad86e3063a39c2246c29509123354245c11b0d720c74936878a8913058c242c9d904aa476a241d145160e153c28690fb02ce1af45714481834206444e1447387f61b92238c34b19f511b6573834b15bd067e138901d033d119e68a8cf5047233021d7d31b137d067e138805d2092488c233819f075e2eaa233c27124463e7a041c6f504e21bdc8ed4059a02e0162003c00701051096003842488bf001c49c40c1800e030222cc0070a79115e003860e8243001c0904453800e1efa210c0070841027e003809e888b001c2d3443d800e4422058c007016110e60038a56882f001c2f44405800e1daa1fdc007212d0f26003892a877b001c32943bb800e44121dcc00716b902ee00380ba85bf001c16f416b800e05aa1dbc0070c3d0eb6003863c80df001c03743ab800e3e721d3c007105d0e9600388f08747001c8b9439f800e2b021c3c0070bed0e16003865486ef001c8894373800e412a1b5c00719c90d1e00386be867b001c7fa4335800e3eca198c0071f710cbe0038fba865b001c7cb4329800e3e5218cc0070b3900960038024860f05e4993861122150c161d58d6c85af001c76a904a823b001c08e42c783e23502068c0d103ee2d82068ce4503e2) (ReplayFast.packedGroup 6 0x1202145c511051503060c980c0842308442fb407986f64ddc19883410dba0a6c18c406d834201e4036833502e906ee0dd868f06310f366b48dfa877f0d5c376830f01fe0d240cc417187760ddc38640638e82018c1df84a1094e0ebc24d83cd1372148c0b884c513ea01fc48088fc879b1d0403183bf0a2e128425383af0ab2126c247852302e2131403f84b5079a26f44d983e50d6204443f5828a879b145c1e680ff11c90f3626a89f6877f128425383af24b6156424d89a1132a123c2918171098a26944cd807f07ca1ac4089852d11f9018e3a084a1094e496c24d80631342268c262932d00fe0efc7a7834f0692189c4ce40638e820f3425084a7075e26e44d78063109a126c4dd83751f6e01fa1e6c7410942129c24d83cd139e274442883750cb10f361ae87410942129c18983cd223205641cd906501b90f36189810f0f0642f483d886506ea17c403f43b184ea1a1408a43af832e3f021c8c1b90b1a164c30683cc86ff1a0c05e428780860a1c226436780be009217bc44909d20bda1a3c3f307f233bc1198cd2867f06a45ac433382ee1a0c71a432f9b5e267a194c40f002a331a181c4cf08990b6e1fa818a842308448b340958692025216bc6b9036d0b4e0288852859f388469c823f1bed0b2e1c2838e857b4dd41698152852f0c8c0db40f5824603d2146c3f3006a169421b833e829301fc50983bf142904e609c81490b61089e34893228093012419a416d82ba4a6c0c880d3019a05b20f0c6c51435069e0d38a1c83870d1c28141a7943611d450b41958116458c5f441718e764bd20b6c37302e1053628a8fee82331bd44bb40c384f2071a05fc5a507ee13ca02ec05d155a1cb437788a501770e14385405d8e26030c546811914a602ec0a680bf069e0174371815586020f5205fc0bb0232294c0618a8d017e089a0a6c7130176411434b8333154a0b9c8ce87e681772a0c08c8a530e2620ac13386e30fea02ec7c482e68233046454191311355046608c8193135504662d580c30ea22a32061c0c30e7e0dfc54140c384e222940b180c30e7e411495783d30d460bac30b860d23c20cbc1b38c4c818748745298791092d017639e805d011502fe1ae871300ba022c39e930081771c4c0118aa5017e1c4c01180bb00ba294a05fc7130116008c452812081771c4c011815d114a43c408181090791017602e80bb017e030c08c8bf50f22153c07f8be90fce1e4c5af869706222f7c10e8b3882330c3c4c08c2f06ba46742c840c3817e02ec37a805d00462a345528791153e4674556835d0a0e1f9c5af8697152e087406140bf81761bd402e8023017e2a34556850706ba1e44878810902aa030e52f8749072502fe05d805d017e1e445f490f10aa203e4084879302aa0c4459c40bf81760c3c05f8791184a43c42a880f90f2502fe18786f50a0e0d741cb834f072502ee02e817b0046378c05d80bf176a2a0c18782ca817f008c02e80bb02f6378c00780bf15b6145463793bd17fa287458e8267107e15443fa871921e21a945f4856f0c6a040c0848fbf08d20ee45f840bf8046017405d817b1bc6003c5468aad13560d242838b1d0e360bcc1cb855108d20a5417f830d153e43c435c8a5f0e96042462887150a0a0e9c05f9026817702ec0618aad24ee2a92061cadb17fa49dc5fa40bb976a2f3c4c08a8280bb008c02e86570926069c05d8bcf11fe2a0a05dc271069a069c969405d8046195c86281a7135601fc07f87e70e7e348a011c05d0346431439f8321051a0ec437182bd06421cfc138827704aa067c4018023069a0c0c596405da0e602ec0f0805c817741cc00780bb0386022c08c80c302f6378c0a68349141d05368a281a102da0c741a486e302ea19e45e740c390e202ec04583910dc604648a281c3232e04141a783010f221f340ca8f9f029a4e4427084dd06460fec51b84b3018604bc7978c2f191a30920cad1d70acd053605d81c30116465c0a683910dc60c040828f9f2042201414a8569149105360b1814102e9046605d91450386022c08c83910dc60d64180814c823302ec8a281c3011605ec6f1814d05fe046405d81c3011605ec6f1867e82db14ac04641198a562644524808d8342023408c82d6829b0e5c83c8507185d02ee92d805d811614ac007814d00ba02ec5d0811b063a3eac34e86a308b2187c0b68187869e0d345da416d995232ac386875d065902ee00791450dc605b45e78bd50a1a153c85b8ae30176283a0b6c6e302da0c048a2834906a6061c83c8c2e830f05b43a886e282db1b8c8a2819480bb0534045914500ba05b43718187032b2ff45fa8bb5052e0ebc15e90d2830f022c0a6805d02da1b8c8a287cd059e06545e7850d216e2b8c0ae8187141d0656045814d00ba05b437191450ea20b3a0b6c00f0a562e8408d8fab0d461164386405d829a022c8a2816d00ba0b6c0ca848b059d065602e80f9011605348a287cd06522f3c1fe819515c50ff628690b718fe1f9a194c14d00ba0b6c07c808b02da45143e6835706922c740ca8b0716022d7c57b8329071e335478b4329863a3e8c5408ab8832b0404082800f03290176045814d02da45143e6805d17421b8c167875117421b8c5e7850d216e4b3457142cf8dc630bc5ea8839059d0176045814d02da01741948bd480bb4b34045814d228a1f3402e8b01163a)) (q (ReplayFast.packedGroup 6 0x13e4955441782ba10160e2813887833a8c11f8d9487771ae429186e686c306b405542cb86fe35b209cc1390e76160c2c3858b0776161421c41e1871e10120e1c38302c61b740e141cd83f207b4673417184aa095c838414584ae02f209cc1e104f609d426f8139069e1cec1d88f58827309fc13d8361064a247c0f0852b001e13fc13a83c1027206fc5918ab5022609fc13d85fb0e760dd459d8b3502e20d9425a850d23420fec0a2843d0ff2192c0e64139878209fc13d8361064a247c0f0827509be003c27f8579069a04e45918ab5165217ec39d8375022641149578b3b166a05c436986c706d619dc1b284b50a1a46840e687f8827309d413d84df04fe0d84192891f001e04e4342868b0bf61c449578455059606aa09cc73b04ea09ec26f81e104fe0d841928579001e05c409c81458d02105c3884139801e05c41fd8c6918d614ac36f843d0d3a313473382b11b8a051409c8538878309fc13d8361064a0f041408a1a8af33a143458e8e83c309fc13d8361064a09d426f84ff03c211a4140827504f617ec39d914f1d1e06fc29789d713b605fc48f89ae8a5f0a0413f827b13990786007827f04f60d8419283750e7617ec13a834d069e0a0448f817103c227cc4db8a1f236a01fa0f0c469229e1cec5d993c1255e41145f3868106d620340f044ff85fe0d82222c11504e9101622a92348357167c0d582450482352a0d5c1ab1d010d86007827504f615e439d85c906c20ab21d6d2af04610d8638f869d0d46191413d82750af21cec29785fb050209fc34086850c420eec27f914f080a0eb42228f290bba0d3c129825b02320d82247c48f1b85164e1ad8359157514be31486390d16164a1b0c52f03c218f45c78beb06c22eba31ec093065e340231cc2ad0c4f13b422645938d0a0e84156870d0e2217140e386f50016165a2bcc27f04f60ff413942c7858e3542297c093065e00da289c54f0f8d0fb65b281f903da338a1f2ce491d4a07cc66c40f5831e18fc07a43a187420f9411e82451dad0f966af823b0b250e8676d8d7304723c8a149c3f710221d7c149438980320c4c18489c8870b082c313431f8432190218bc3ed0bb906ce576899c82ab00640878111136503668d7800f0709033656d80198032190c4d64019819a265442480d9133e0f9400c873f02aa06cc03f854f163a267495780870c61055606c899f019a265400c873f02aa0e8418f8317033e265c4cd81bf06ca3a5200cc019218a267200cc0cd132a056c06c899f02aa1cfc1c4801913350f9606c899f0e8e26a206cc0cd132a055406c8471133903660b186f5019a26540aa834f0d9626a42ae80630e7a453c9578ca92032144a066c1550c9a267490e899f0af2036402e80cd13361ac41ad863920d6053c38b807f0a5e14341a791b281b319344ce81690c7a476c90e899f0ac6055439d904502ca0d3c06c8ca907c918f631e864d8af2193490e899e8c9b05541ab834b0c9a01fc2a7850d23651936424837500ba03343a8899a82ab190c4d6815513361934066827500b91936138899f02aa266c183899d0c8626b415389948c930d241cc41558c8626b4138899f04ea01740aa89a90c9226541518751133919264159161133a1fd43c883d51345055632189ad04e2267c8768995105605544ce4647852a0c042b44643909202ea31ec381133915e687689a8819b03342bc89a88c731fd47c483d5094a01fc4d1874b134103360ae88491f52071406989a50166033451f82df00fd18ce07c84c68c570efc03f455784de4dd201cc3b50072155c8ff87ce8c4f083c37344dd8c661c1c318862304e218ac1178626891f123c11c84dc8c6f08cc61e462b8c6218cc3828161085613940ba81a323da20f43198707189609c22f8c62b1caa08fc2f846338e7e42b4463463184e217dc306873f044a09fc994840b07521b82172d337232e05dc2a282e48c5f0da44bb462b878608e42f846279ada09c22fbc73f04e209dc2fb42ab9b9a3b641558ed28c1f183c11a82391b81183e6e5823f1b7517de0cf8d6c8be30f0c6b182331a9516f66398c750a99049e6d98127047208cc6aa45b199ae08cc67941fb8d864ec42ee41cf80f6073c0fd81f7046613720fdc5b10472123c0fd8cb68b6313740fd8cca8b570dcc29587d2891f123c6b8459f9d22361c11f8f3e89ab19ac33484d48b273c8c11e8d708b1b05e496e85350e1d1566234801d081e150a2aac4750c72291a296c95d13ad145e4de8475138112f62e084bd038d1416721823f1ab1140e79181f11d8513ee52e8a60897b010c0bc436789f613dc25e836689e73d6c68781fb1e4513866c882391df1127e0bc8175007a0cd224bc59f093d0f1e1e38d67048a3bea1e3c23b0472365a156c2ad1b7101ee1e3807b0472125a26ece511abe08fc76b44d59b363d8411f8ea8894f12b47e480c8893f34ac69482331a59125e1198d508927182c60f85bd05d50ab61568d73047e39e2247cd5f0466351a240c37d05ca02aa03dc07b1acd06c643681b088e7467c26f800d0dd105c62c6817088b30c741fe445386b60e6c3e087c920d6426c8f2906687fb14ac39d8405216616140b8c59302e10f969e092ab0862046205dc6ef0e5a02ea1eac5510c8d0d06394839a866343c46074319801e11ca00fc73d003d0a6e37a8894817f00bc05f4125824a) (ReplayFast.packedGroup 6 0xeea00fc1370e8e003c09090430e7a0f4c8a7801f00921c341d687110de6002c351836b0c360fec12c80e90596094c1d285dd062e0fa41b64049803e1cf409b85230c1a03dc02486a30559012600f860d0092453c39e9043026e003c090874701ee1a8c1b582eb087e07741638a8a83bb1574172816f23da1a4c24285e881ef007c39e8137001e04842ae870b020e41cc07b4049803e1cf409b800f0242157402487110e162e8408380f7a3da0b92024c00f229e1cf482185230e8e03dc38686f30092104a07bc6a3001e04dc00f914f0e7a148c3a3860d05d6127454580498636101a00fc73d003e1bd48cb897702c641141bd84ea803f43b43a39043229e03a416581e70e7a0f4c06c801f08aa0a7c0f0838f04fe45dc108857b0b36082c0fe80491b1208e415540499aee3cec6838f3d05263af200fd043229e03a43a382cb026e1cf41e9800f0242148c2ae86b906363e8c2f1831f070a007c0ef840709de02f4382832d0c1603dc80987a103ba05bc02443ad8e7a0eb2135c26b1d023d041618f1a880f077c1b5436d817a1c34083840722f908ee1b684e1048a08ec6b2442b8b0e163c2ff40918a3a024220bc53901c6205a209c0e90595101652c8ab516762cdc8968b2287df3084274408793ae021c4d743c997b603fc54243c38a3a19d21e0ccef047a32f2149c5a505250ef608190aa87630524187801885af0c7416b43ab92fa0b2a1cac2470f560e521d3c21505950e2e02783f7005e40cc0344383a4e62aca097c12f0a621ee210bc687042e2a2a1b0c4b1187212ca0ffc2e303fe11ca199c2cb052e06b2149c3f70b960a4c2f3432f81fe0062195c161085e20f217ec0bd0a6a155a167c3a705f90b2e09b8a8a858f14ac19181de855f148c0ef801f0d3a132a156c57505d50a2677582351b050a06225845504ff17c41e1427b84f6334466e82b3199909ee13d8cfd059233da13dc2af056e344a06bcf9f01ad07167468eeb1d8e344c46d8d828293048c43080ba824721841338a1b029201fc0e280190a2a09ec07c827f1426048c4f991b9217a1fe425283751439048e35c827f142609ec0e28019029201fc28e8267143621841ba92450d4a287411b84a50ff2443485e84e7065e0c6c2fa8fc720c217b41bb870f09ae110c2bd8123059d09fe13d80f904ce286c0e280190a2a052403f886106ea1a943a58a1d142a0f542a887f9217a46e44f9821d139a0c443c989b70246460213dc149098d07160a4815ba28a01fa0a4c14904ce286c286854f10c2056c50181c5024b0dec08c822b0d720c740928373232d099e430826700fe04dc0904267a0e605220e2c149038a280c8398a1b0a1a287c2a789f3217242dc4db41c5829241cc50d850d0a9e056e50f8a1b163a1a344db93b913e5052625f8861003209fc5018281038a065c06c85230e7a26dc2ec8a1f1056056c13389f30fca03fc39a82ff06220eec00f89cd1e321a5c34e8fa303be0e94246814906ee4f720e2c28104fe280c00c8a1b035a153c0ae8137143a0714377872d07161c2c4f9869702223f320e2ca1b0a9e06b400c8511143e1a344f9827b03890a0613f8a0310c2410c50d854f051228741d582808513410c50d854f04fe0064430866305121bbc396870b0d2e1a8c34e83bd034e4e62144ca1b14060a0650f8b1d0f3e26da13fc019050209fc15642818dea058c00c85110502065c06c85230e7a26dc50f870b0d2e1a8c07f8aa7051227cc3f4875721d20bfc18889cd03be01e2140c0190a22286c2a7911d04ff1fdc7d6827f05022872156d0431436153c00c851122390a0600c80ff02c61444144828102e90a2637a81630aba1cf48a7870b255e1a5c2098a150c3e406421f9197189e32a429a823f0b790a0600c8a1b035a3d7450f8f890ff242f414589f314ce09ee0598a3f04f509fe39d93c1208a285434b8ad6824721848789145065605bc0848103003206b450f812314061ecc1e489f284f7074c50b41238dea189450d814f00fe3e243fc90bd00320e0408c828b024627ca13ac22f030507c63989236837f151c231413784f609d402f8537026d05c63a087108247048c0b8413784f609d409b805e828305741e4413987064c4a09bc5990ba241a2099c46b250a1762083c6f50b2d017e02f87450762454202fc27500be0b2a068c1ad06f9017e09b805f050209fc12c825701a205043428107027206b4140827f0266285a09cc1b908b204e20a1c3c11eb1050622280d184a6095c12c813700be0a0413a827f0d161a0c34380c9020e0d840d8852f01a20a243ee8451142d03465c182ad01a207c40fb8e49048a0b1a09bc15d026e0dfc12b8404826f09d40ae81370809017e13a805f0d0604dc20b827500be1a0c09b86850cee0a0413f827b020e0d3c7478f691eb236b40df845113a5041e0078106826f095c6b6410788c611942a4936f07de05dc99a81ac80bf0a0413a827f017a06e412c825504ae045434580c900be4844231846506c2152421683ef06e605da02fc275017a0454343825304ae06e4140827f08d2105c1b084391c6a1134224833302ea0114215813f0282050c09b8101020e0dcc5ba805f1f86421a21cc275015602f4218827f04ea0a0412a8257082e0d840d581150e5e10e40b18de6887302f4129825504ea30fc09c811b02ee050408092e52662)))) (q (q (q (ReplayFast.packedGroup 6 0x3b9c04e82631e7e41cc00c802d06263c8c19391d50f461e947b287530ee61b6405a8f5b06b2172c0eb402d8072000c029827104cd000e0548e2500063d940008f6100720b2c1318f3f04b200cc0bd81ad02f600ec01f802d116a4c4c96a403f8c12048a01dc35f06ca0d645018139143d00ce0008f61007209946d582591dce027412f8ec300a20b2c0f38d1f016a172c3b88f5b0ea6085c01d400380023d8401c800302f6098c132825f04b23cfc6d58ec31dce014404e80b50ee21dbc3a9900d044247542bf81d706a60522001cf6500023d8433e803900023d84001826304b23cfc016c1190265000e00180011ec200e40168f530cbe0072016c0011ec2000c01c82f0800710cc6bf80030ec61db47ed87670ea600b40008f6104c60964019826504be3cfc7738dab1d86026c10f80510b960d7c0eb403380023d8412c826504be3b9c6d58ec30136072a016c0011ec23d947ad85cf005a17cc0078377106500b67b280011ec200e401681e70cfa4e8c40482a0805b00fc21980011ec235fc00187670ec63f840198e8904be09247618ee721ee00b2019c03321f900fe0008f611eca19f47ad85cf0db2233c3668eaa807702147914031832e3892016c2651b550056839805c800300040168015007207f40fb40019d8600b401c81f7005a00540188d0f00023d4c1078f8b055500c60168015007200ea016c03100be00540258d0f007e00c46bf80011ea600b401c8249041a3b9c98880590ec6000c09b8525086614b2025c04d1d860054124804b1dcd013612e80319afe00047a9802d002a18d401c8dab013211441698ec30062343c0268f75012d00c60da803f04020b6a000c0150072000412480311a1e00ee10681f68063005400082531d86092401c80a90596083c7ad803b1e92011c2e38d7f053e00046bf82531d8600b42198257006100ee00a8001049200e405482cb041e3d6c1298ec3005a0a4c6bf4001805a00547738001041a083c0fe8d0f1eb63b0c01d804b24e21e743f880571e9216940394057a2ee0052018c0ad1b550006054860500720b2c6bf809b04461e8c3d287530ed2015c68780010f32389405480391eca015c6878605002a0b2c6bf809b04461e8c4078573005a493c422806b1e920fc47ad85a5112100060168039000200c401a92651bc23d24761840d18b1015e3028039059635fc04d82230f4a1da40258ec304ba15f46d5404b805a20ec04d8d7e805b38940168dab03ce00e405482cb002a35fc1248ee700ae3d4c09b804a80af0a643d287690132114405380011ee9012e0f38039011e02a4165802d1b5600541248ee705321e8c3a9803f036a18d4057804b00ae3b0c2e681d705aa01d41b78f5b064a140a03ad07300ea09a2057c335246605da047c01500a6023c04bc2491dcd023e0168dab00a6343c6bf82990f4a1da42be405383ce00e40fb402d805a343c029825d1d8607bc1084053805a343c7ad81f300bd00b612e8d7f002a02bc0f3803901520b2c1248ee701363d4c01f931100a6023c1f88ca1194649ac3d18fd9005a140c7ad84111e9200d421b83c50b5e38947b1813b012d02be6bf81e7002a00e405482cb04923b9c04d825d002a079c01c80a9059609247738053007e023c2068f49082a3d6c1f8850324d619b443787a31ec602bc6f0407387ee179a02fc25d1d8500560a280148083114407d40159b563a246bf80bd0082017c00a8d0f0d12013401980990072094c76181eb05a649a4227879b0ebe01a41f884ad086602b200ac05f0d1202f401c84150432024c00a842b0152156c1148c61054a0ab495e405f817a3a247ad805f03da03ba02fc05f1e923d6c6bf80bd00e6343c1fb93630eb2405c93480ee80e702f4129805f1e920ed47448f5b1afe00cc04c80bd035e18d401c8ec300a249a43cb878d0e9a43f407680a9074e0b2c7918eab058236d46f090391f0e00f419c833b066e07ec03c816b00e61aa4846405f9eb600e40f4805f1a1e103410a81d51c49017e744803903f2017c3ac875b202e1e3493486b31d86080c0fbc2cb01531cfc7b2405f9d1207e46bf804d006601a41f88039013207dc761926905a61e5c227878d0eca1acc02f80a9094d07de12980bc83d33d6c6bf80bd03d2343c0778e891e460b0446e8de11d560fc483641e99e463a2420682c11d5641b46f04041837236ac6bf80990c6a00e47a9845103fe343c0f48f5b144a0a347a4804105b23c8c0fb885f1d86081416dc32913a50b660208039042a0ca409b8a3a83d336ac6bf8f530132094c761885f03d208461568f2283ff36ac6bf80991ea607fc0f580ee83ff36ac42f80ef84a63b0a030c3f5086e40049b1403980c20be46d58039017a094c76182591ec23a246bf809903d6217c077403981de084468780391afe0be46d5818304f213b47a4843705b500e601c80618422343a01cc1830072166c7ad403980c2079c17c8dab0bbe07cc2798ec304a63b9c01c818281df0b647a9403989da16642e88f491ec63784260803901de07fc78642c7979a0d5458240a9886602a2032c04f00c90abe8368178855b1b647b2429f853e2372155cf5b017e45dc7a4429f87e20fdc1ee8f488423038c71241e185060ee42a141df86420c8c16541dd865e01fa048c03d012103de30386bb0cc1012639e831b00923c6415740498636) (ReplayFast.packedGroup 6 0x305c04ec0dd0735026e4b080ba812f00844be8a8a80db06840368f32812700840498c0920e62a445ec809721da03648a7873d15e2303403184ad01362eec00f859c812f024c0c68c088127024c57891931445024e049802117b2025c5dd8adb152249dc8a28c06812f00845ec809d1522025c606835d277626046a690f3180d025e04e80971521024e0498c0c813b21c4511409b80422b6c5ec40979ffa0084087851517b2207c18793490279024e4ad80ba81230c24229408f9a1210ec65d408d804206b446a408782ba02c2042c02104e5020e1ae818080eb272403a9193156101d6010807513922c9459188d901762c9c283835d17da060a03dc34f0d9501d60c689c880e703a41be406f86920c3478d4055801e004c00591ed0679008613e805507524314010406b8b0a079202ac74704ee1224010806b0e7e0da408f8163030a094c11582570dba2db41e98055010601bc318832d0d6e024c0cd808680df45640b290ba80d700841b481a3023d016627684bd2215015e1fd8296804309c439f85f70462008405181750752137439f805584e209dc0cf811480a71c3c29a817680770264169403982d20e041a140258bd61d3a008c00d001e120c01280bd0056188c31683fb00a600ec36c86d7011a003413c8025001a02f43838011090600ac311800f0c5a0fec029803b0db2201424786d70e0609cc01c858f00aa231c7e58501084900e60088483001a00942fd837f005602f4311800f0c5a0fec029803b0db2123c139870710262014079919308660cb42ff80cb071a0fc424c93bf0216395c33083ff024e05d406f805704fe096c02c8039069e0d34594405983820c3402c405780ca0c3418885e480ab20142c785d3118e0bbc4bb4053801e038c036817502f2127c29f806f0122015201dc025001a02f43818707002217ec241800f00a6015c01d8203064a078c1718f850659015e029800d090602f400880250bf61c0c3839193039e015c12d897680af20143f782ed04fe09e40324053801a02f4311833f002200942fd848306fe003c31683fb0e0e464c0298057091e06dc372821b09ea149c13982fb06a20dec1318127090e01cc18784fb00b9015e00680bd0c460cfc00880250bf6120c1bf800f0c5a0fec38187070056464c21982ff0db600ec02b805f0636019413f82e105d2098c1308c631a8a3e1413d8509024e121c19683e900d601ce5948ab514b22cdc128814c80d702f430a834f092e071415b8e45015a0e52032c5f9165e0e0a02fc455071e09fa02bc1630536180a029c00d090601ec19f8011004a17ec1bf81e7039e052c36d803b064a0df4074841700a6058c14d4053869a0d3c0c38bb30bc211d45d69137176100ee8c981a1063a05d48628280801b0034012cd6d0905003601280110906014c00681df06e100360298011004a120c10b82cb017a1c1c316803b001e4d340068ecb02f20cf41ef85710fa900362fd8483017a1c1c02982b50022009400680e5232e4edc099827e80a700440128483042e00ec05e86290596080c0f383a705fe17ec219805303be015c02284470846109c00f841b1cae069c1a7839d0952084c23087c1031604d45158a2914460c545134057890600ac05e8703007600440859245099a015c3be815d02de15dc06840578ac61574068405380220094241821700f600ec72b802b0596080c1d380bd0e061c1c31686290bf6003c00d800d0202040c0af80f101e630e463189d904f61df41fc841b0b02014c093866917822f7c60c83bf1821014e131826501ee09fc83885d7059e1152012c483017a1c1c40988050022014c24782cb01e6009401e918b00ae0a72012c483017a1c1c3818813100a00440298c5d00560b2c079803b004a1df40b78968804b003c22387ed26de00940ed821b027e01dc922915680a7014c241848f00af120c01d8e57005602f431480110e0617ec0b1897718720e04131837b024e015c01190730aaa069c18089f880af007c06840538022120c05e86290e0e204c402862d00761fbc1138e5700a6007c02b4059869a2eda02bc3ab01a1014e24782cb0432081c0f38813025241cc46b9333020a17f41ef8263046e049c1a781c509520b0c37c80651c89013600f81ac80771a2c241803b0ae60df201dc0110bf6003c24180bd0056188c31687070e060fec026803a805700ac20182390c6d013605e82cb009605740b1816f035a0ccc140852b04324d52025c2cb203230e42b184b10bfa0cca008c4830022012c02686f50e0a1bc4463404d8096152c37a87050de20ea40a8817280973cdc241804b02c60c1426e404b82ea18bc1d484dc807f14a404483e9070e107201dc37d090500e624b84a9031611446b08d5b013a0b4a019cd8d04723bd2018cefd04723662016c7470e8a12848398019075e126c9ea817103e24abc34b81230266018c5158a35138a284494887811f5a143c262807e8007356c11e8eb2800300e400180d90e8e00ec79f826720e60064000802d05963d94019902906b2280418d830f1e4500b601c8031000603643a3803b1e7e04cc1938267005a00047b082291dce099412f826f1b563b0c2c98378807700041318f60806300c4001402d800600047b0803900a609c406c82631e7e00b4099819724bd00b60008f61000600e402982651b56097c761805104b2)) (q (ReplayFast.packedGroup 6 0x3160108de28177008420440b580424ce2058c021059502be01081ac815300845f140a780422fa2050c02117cd026e0108bee812f13c43a7409381c602aa036cb83029601b412081cc80db052c5c183e5048a21e465b40638a4e28ba00ac2a91cad001e2fd8007002a04dc60c40078bf600545158007031a026a003c0151456001c00a8063173e464c57c835900da2a64184859101f243c48cb8c1310722f0a036c00706b2044c00a81a1218a1f845e140638126063400a90ff00c62f0c049905f15f2259c003809b014e30142a8806d1532260406a8c128127005487f8a2a80c743fc00a806315f20c2c5154063a1fe005451580070126026c1aa90ff002a259c0368a99277a05343e4847b08ea4e240318c04812743fc00a818d1455018e2f78092802b005403190430135018e00380a1015e3e2404b806300fe43c4187834901f21e12031c063014202bc89e8475012611a47c4800f002a02c4054919315e502c61cf936f0189025e03180a1015e44f423a809308d20f547c4800f012e00545de8bb9140a4e4c1cf40af8142001c04b80af061e0054041879f15bd02be3fc90bd0fea41ac00386ed06ae138c0508515000e0054820817880c7001c050809700c62f041df830f06923044879878480c7001c05080150e7638a41a4809712520dd45de8f890ff242f4094830f13020a2c1278e1b15be464c031831b036502860038097002a02840578a7f00ba1cec6b740af81421c4c09b80228143028400a80af0f3e293a057c021001e02bc04b80150e26001c05a80b10f6a2e9c1c7872715a902c600a879f137102be04b8adf228a02bc82e8bbc8143001c05080828153001c283835d0cc6025c5de9389163a1c6c61380d300fd02860038097002a3b54050834916b629fc8a28bbc814300840078097002a0bfc00388d506ba05ec3898e1d071e028453f927705e602ec0c440a18b56059a04bc0152189018e0038b85077e2e6a026c3fd004501260d4907300310056003804d0142018c1bd801506ba025c0d480b101520dec024873d1e8502c6003801506ba013406b839b233a037204bc021000e00540bd804d0142026c0d686cb000e0d3c0c14015818e018c02680a1002a026c33183070162293c0c9809681630c1c37a8163000e0c3c28a8007069e4d2486587c9213644f490c847501263074579878f15dd018e02680a1000e018c53c835b06020e6c3e09161149e064c00c40a1800e41cc0584063800e003c03180c7013614540488ad5032627d2031c007061e0054331835d010644541cd809b01ba048407f8b9a802b001c0508063032e005457b80e5222a1b8a072c0070142018c0cb8af706ba00540d4804d06f60c3c054c0a9060d0286003804d0136039428a830f0106114c09b8af70dc60c1c050834f21963042072c007016204dc02e40499126001c1a7830d0092296a06bc30f000d013606b8007069201340c98a0481af01340c98a05000e01340cb809b03261bb41ab861d073218d43e087c920d6426c38b84db0ade11a409b85430c76326c049404d809a4514003804d20e6026c06b80830d96068403f907316b6026a06bc007009a41cc04d8adf06ae451457980cf8a1a153c1a491b2809b013456f8a4f000e0d5c3768349061e0efc0cc90f315e501360268007019e035c53f80e501360c3c04140e5800e29fc88a8b8506ba06a453f8929000e04840248bbd036603fc187834081af0a9c00340d38bde1f32067c00700c6026c36580830692001c1878a7e809b001c0268063013601ec0108007009a018c04d88bf08da293c56f851506ae46cc2a7837515e501360108007009a06a404d80cf15ee11b45278adf106e187428a8357012618d48d984870aa22bba067c007035201ec04d404d8042013200ac0630029031e0d4819713710306187917481771a9454940078042001c49f80bb17b6030450940bb804202ec5d680072262284a05dc021019e026c05d8be10a1a153c3468b8d000e05740638a12800f0084509802115ce02ec5f080d30042033c04d8bdb0a9e19ec58e90b7175a2e3401086b906f6058c36e80cf01362f6c2a7893f024a2a141e4903b0f261a5c18880071661034e01080cf013624fc08e8a8517c2034c5eb855101ab1a94878924501f20424802911b0f26035c3ef40d3804224fc08e8a85019e026c3c88bad230a0d8c3c4884106ea2f7c0ab8f8f174a024a05dc021127e02ea067c021031a284a065c4c922b6146484f87110886244a05acf3302ce1ae40a381748163069409280b1016a2e8c5d3807e816b04dc05887130046026c8a28af3173601fc053812f08f60bd2058c09b034a1c4c09b80231f121fd40578871016902be94d80af016102d60d2812513ea3e243fa9161137102c6059845b012502860b186f50ac620f453380a1034a034c22f40afa536035496680cf06e502a6010834f1e360c6c165409b80422f740548bbf013602bc57a83812402289a054c9610152289c058919315e902c60108bdd016200845ee8a2712c242940368b9c81632b6c54a40af816202bc54a40b1a18a068451340af982e043c0578b9d06121ac42b49057052a0d3c2b340af982e0c1c1ae830f069e0e5c06e80f901fe0cc2053c79102c605d40d08a95061e1e444b080a706ba02a605d8c16814f1e440b1817503422a540bb80f90136) (ReplayFast.packedGroup 6 0x110c12b84b7000a1c0c129825904f213b42858c45012a315494c8ca5007631ea00cc5bf003a400c1ef83d900160114008860d0031024675982351ab5007609b85bf003a110c8f3877b012200340748df281233c3c0488d311e1e35b438382cd051102463078235059a3bac3838d6c805b3114641823518cd007600e802d079e02740da809106690276016816102c617a4008402d800a1c0c8bb844108fe001421983f1002206e412b809d0efa13dc25d8c3518ca310c629841f065a00b40c5409d87e213f461b8c4518aa319c20f86d9031607d464a402d8baa00b204acc9f194a114462a409187d60f3c2df89ff038d007609b85bf0b520bac78791e70ef6182c0938e5722a602448a7801d02f208b48cb81a101be125c228809501362c0c5e5817d1541025623d86d101522bec0be8bc48123395c048808b003a035c3e68179045a465c0d080df0da2125c28a8451058e46ca048c5650a424d44173408d8c2e17fa041c1070e1d01fe3328d111d8a46a47a5407b9992388c1fb8e1e80df168430c404b9af202fc6be40498ae21062016c1eb18f1008e20d8213000d00668cb822e801b0034862800d01ca00b4011814f00fe064400c85110092020c008806f0d2a0cdc8cb80f904ae4564086811e80470034072802d00f63e7c0248083002201bc34a83370dea058c25d8c39071a10a48cb90450e76007c2fd80af00424514011826b069e01fc058804b03a2001c0468f1f219602ec28b408d8602092c23e89fc80df01bc0064083801a0394016807b1f3e411439d86f502c615b40418381080200e412b80f48107003403d90450e763e7c072802d0ada012400f81a5015e049462688ac80f7003434e806f82c6121462680e5005a007c00681a501f60494057404d87ee001a024c6f50b2a465a016c04d001a1bd4024802d025a0d448a2807f0a1a1f340378b5b236501be8a2808300fd00b600680490aca00b2024c04d001a169c0d2806f01b2065c024873d0242411403f869700f6271451a810f0aa6030203dc00d0dea0e4c024800d034a169c090807f0a221cf48228697032e41cc0268155061e07748ba81310aa61ddc4fb9161137501be00682a31382003409e83070ace291c32389fc809b003437a8163099e05dc26b822905f900b615180ae801b17ec0168095001e0134506806f228a01fc2a7850d001a27c40b690b713690036037800d009a00b4506809501de4ee44da807b04dd01be026802d141a0034077801900de023403f898112fa26d2046c00d00de0c6c35c804d01de0c3c0168a0d001e0dd492286a521e214741e18a0f008a08742fa85ed22f2001c1bb84a520ee135a037c04d01de0c3c0168a0d0a2a025496789f10d622a74544834f023a11a47e7911d00fe15443528a0709ae133c811404d812a00b4077804d00de00641a487b301fe02744fe406f809a003c04a802d228a05b403f808d00dd0136007800d012a00b4077831b012201341a48019061e3ca439d808b013b373c319878481230034048809d000e087434b86a500fe1f9c07c935703b9027604a80ef06ae024425288010f961922048c6b9012a003401680ef069225f44e08adb05e6349c00c408d9056324c4e0406f812a00b44d989f124ee27f2006c06f01de00349678095005a02344d989f113fa272428383491969023604a802d01de0c043a889b5141a15a40bf912d05660ac400c87e702b501be00680ef001e05b41c4801900de03bc9678095005a27f450681110f7501be077800d259e025403786ed1b9e0d24473807e80df1454006809501de02444f8400d801a4ee4037800d013a01fc35c8095005a03bc00c830f011a0d441ab84c3141a3ea40598513141206cc0899135141d027600780ce811b03bc00c830f012a00b41df8a0d010729547c4400d80de00b4078808d00fe003409b8082811b49148a28809015e0824046400d8cc603c40378095005a03bc25f8123061a003418e801903ba0efc1cd80dd1369003635c808d023614ac16b8c610916168c04e88c7001a09b4215826304c22c542ac84af05763c7a04ec96b0392054a041c095005a022c24889c280df027400c811b0a560c7415e93b901de00b4352807f02460c34352807f012a00b407780f1024601bc4da8083141901be1a4806f1e521b3412d80fc813b04a4352807f0d2e00b40ee809d0fce283204ec6a500fe02541df80ee812b00b40778a11148e02744e280cd003214541a4830f012a280409986970d4a40ec03f4133803203bc1878a4710ee033c865807e819f491487883bd008a0502066c09d138a21dc0b6409d805a284404e801901de37ec5239145019e01fa016c0ef20e60064099802d0b71027656d80ee805b04cc07780cd10ba41cc00c83cd005a048418781dd013904ce8218197136a21340999073003200b407781210c5504ce87689c4825f1b34002412393ae272c4ed9277135d047e1a785ac819b41cc066411d82221fd43fc87af217a0b7415891b8822711d422d87f5227904262d48db70449040e109823b01730f1c1f983f907823472010c0210171040601083a680970084025405f8042017a07fc021076103ee01083aa81ef008420240d180420342078c021026503be010812281db00840e940e58042052206bc02103290356010825081a7008422a406580420192063c02106e1))) (q (q (ReplayFast.packedGroup 6 0x19400e8ecb002200140588255088e0fbc07987ed037240c40409014803b0014032846901620074316801104ae06e41e78441004e17a4051804109ee13f41f483a2808311a40328005016200740088257079e110401385e90796139400d89ff0112042a013c25304aa06e40b186f5232e08ac24280f302d601dc1b3882d25550076008839105ee38d42268f9f232e170c12c848523ae06ec1f481d8800b0194234800f002206e41d9800505ee113400e8045232d00160328469001e00441c8840b034206e41d9805500ca18b4234800f00220e4420580e3020e096413a825504a6402c013870b000a06ea013c06508d2003c008839104ea465c0838255201603cc12c862d0372070c0b1825304f2102c07180010342095c1d9833f23261c1c293800525f201e436c810b00c2009c1e78041010a333c11f8cb88083021428281eb1a8e39d473d80411b410196006846900d201942cd91770835019e5818bcb013611c46154065801a01a4234806502ea037c03780bd00da019c218406d801a01a4032817501be04dc036406f801a04dc234806f0c1601b2037c2eb044a322a036c00109464554036834f01ae11d423780a080db0d3c06b80a908f6026a032c5450a7e152c0b18481001a04dc03480650ada14fc0b782e51ada1c1c7e582b480cb058c2a59193022a02f412a825304f206ac2fd8065106601b2034c13700fa038c0388ed502ea43140af83350a7a06d42b580bc80cf095c12c840e80c713545c1405b81620834107841a80b3039c10680b0809b362c65f8d8f08360132028c1630689013e0718baa806b024c5c180c90002106c00383f907e600d2025c7951eed00d665e82451a3900be623823f00b5008e20d8103000d006613c800f01d205d402c8610801f003c181800f050e3b2a007d177050a2022004c0e302e900162f5809680071b343864001801200d400186f9026e0004007802f009e3a0c6d180050096008c72b85b50032049c020c437013201fc020404b80060014007804b0019011e2da8047015a0fc4219808c800b003400080530002003c01a802f0006013c6d1809900123a0c37c8e8507ea10dc12c80051d161c1c0208e8d0ee216bc8d2404f8002000c01a8009009e1834028800d04a609640298023044a10cc002870700c60b0c1258f4d1d8e036c7b340639e3e3c7415f8f2480c301d407b859304d501460068001009e0144029c0e90c1a102a028c00900a2008a027c00f046a000c01a804f03f207d422e8ed700a31b64002404f801e00d40178003092e003411a80091dc216cc37c80611cae012e0748e02805f00bc070800c805f000c12b8265024e0974007803500121be40118e57245200bc7418e4507ea011c36c81c0808f013c025402f846a0244770843701b5006600885b6801f00340238009004636140018d490db235c4161812f1b05000601a80090006000401780190192000405e80510dfa3f643f183f5086a0ae4007401980060064006405184ae06c2025c5db24e1011e0748d36805f35e41218e8280070024017800300a100be0298035008e356c0048d790162079c107838b1af9000e23481bd0006185402982470f52208c01a80471ab6013c0048d79005e038469680631afa012c1fb81f300d21d6480b92690cdd018e074820f0979014e01a804700120034031859b004603a40298dff11ba34ea031c003008709e41264003806a011c00480030002008c03180430019018e0318d791d7e23747a34063801a03a40318e2313aa37fa031cd7d2352356a029c00d0012008c021c0e900f5000e001820f0b76071c0058005020e1b3488880528007000402380350012000c0278063005e01bc2dd820f038e010c5878005011e08ec37e83f50fae1d84033812b0db20e82047c20f011e02c2037c0090002018c0238003006a46a403740639af208f4770404783fa094c058804700c6023e0748dc880df3b9411e8d7c80c70024028c59b0045011e0fe8536806b003401a84a90012166c05f4035801a011c12b8cc300de18341298ce300a209646888225086632ec04c80091a1200d40318d0b08a202dc03fc8750edd01be0048023016609e4006404799760024000808f04a6338c04a8d0d0176079c12c804700fe34443cb86010fe601ba05fc063004502ee0048cbb0002025401180b380c602c204ac24319a2094c671820f0162096412b8d111986199c685806381d23322023c25724c6330a004c009001900b62b98114801304dc004400f84b2003a012c4ed008e171c105820f0e1e1bcc0318318803303a4055400f9b02090c74540098012003c0228047054202f40bc933701d2064c002919704aa06ac2fd8833144a0312007c009001e006400e877b07c24b642e1870f1f3e1bbc8c980bd1706094c1f6825504f201940d5401d8932112471a902326de05dc02981a105ee47742424019a0060f7c1ed8e0100221614041840b01d23fea007c009001e006407480df0352222480280bd0192449c141870f04b206fa00cced5055e45dc6e3400f801245dc1e880ab01d2003c28d86a50e1e00941bb40098b7e04dc00c84b7003a025430b856b05d60ddc8bb802d20260cac004911b000a1c1c589816f06f9002600482de813b09e42764095801a007400c85bf07ae030c008403b8d9e086a00ec00d003216fc09b8f0f0882) (ReplayFast.packedGroup 5 0x14e2009c13f007a115c057400f801604dc0018493087e050a005c003003a003c00987030286007400987050e06041c00d800b266e04dc379825904ae1bc40dc8053004e41cc08584d10195009e058801b001604dc619832d08860b4473684b1007e042a009c00f003a041c00d800b0026095409b86f504b21bcc12b933725ba1bc437781b9000606ac06480e90162009c08a8701074a00b404f84211cda1362016c0af05ae034a013c003005a0322007c01d026e096412b933725ba000c29a8027005e45dc00782790ba100be388857301d200941484027803a15ec99b401d803a0032011c6cd0075007613c80030162008c30680530816038c0008043003a312411f8c6a804702c4001870f004603a42cc80c880471634055401d8006032430682e5081605bc2a6802f1939003e058820f001e0834000805b009a001c122804a802f005c7238ea303de1b6473b401783ea07ac76686d91d71003e1628f7880130004004804d047233c2004c0091ea100160028f508013363c11c8ef6800b3a6c11f8d8e80070034234800f04ae000c07580030002002409b8005000e06a400b808b08ee0d3c053401788f211f41a780a08007000c007860d01c6102a007c00f0006001400380170b6a16fc00e80e306f90076000801d00460fd474c82331de5008e2d88000803b0d1c00040178012000c2d4800f026e0bac305800508d2453414181a906f9003e13c8003001204dc2e082eb0c1616a40028469229a0a0c0d484bc800700240028007000602f4802859b009e02e4000400384b2000c0048005026e0074083870f0b8a09e426f40038542005c0078009026e0014234801d000600d200ec1b908d2002c00d81e103523b5200bc1b9001204dc00284691b8e002c00d8259229e0782007c1b9001204dc0028469001e1c3c6e38f9f0a8e1bbc005801b04b206748a683dd03c2146460588a700c60b9a007c009000a1a948c84009800a11a40048ffb001e020c71a844d20da05da007c00f08d200240028011002e0834008800722ee040a00bc01109da1584011400f88d200247fd800f0022083c313400f8106000e0838002801304dc00486f50a96151c0028469067e003c0ba801701c6035463b834b0001005e00882592299002609b800508d2005c0048001067e003c0088257003a0d3c06a401d9872109c9e340178c46005c00c801102c609d200bc54908d2028c223809d002100160028469002e45dc02d4017800a02c40328469002206e41c8840b04ae095400e87ed088e2dbc765822f0a920fbc0798027002e021c1db816b015e01dc0248494802f005c08284f50a42063c057402788d2)) (q (ReplayFast.packedGroup 4 0x3c30a828f0b82000405884ed03520684074801900120bac2ef806b09a604242fd88cb07c6001c339882110523f4409a906b2136045c0338013016a2bfc5858ae10dda12aa009c53315564464585400780ba022c062913d0f9a1fd47e8911916022c345828ae30dda12e2000c01f0416083c13c800f051e0004005817702ba05e400280af0a3e23cc00993af000e005c019803107ee119a00bc1b5001605dc0ae817904f202bc09b8003000a003c147820f0a3e082c479801300124ebc25986230b821c1c02b40138ef6400c2218ff6801f002c0bc9337026e0014001823b0e1a016407485730162031c107820b22ee4ebc421400b826e001400185350b2a4b742bd823b0e22016407485730162009410591331085002620d8009000d001600585470a9205dc2ca800b0a9205dc12a84e9184203cc129936f014a151c0dc8003000a1c3438780c901d215cc058801300450016005854902ee09542748c2101e6095c1298259026e4dbc30980a50a8e14ec2a081b90006003c383801f002e00140298361203202c42c4822523ce086c8cd9159004100162a38c2101e6005c00080051a9e0b246c9401781c6004a002cc2101e604dc006827901c6000401b823f0052391c6d28e9f0036011474b89d5000a005c023401b998e483c21980ad002e) (q (ReplayFast.packedGroup 2 0x3cd2003c00500020df40038005000200440018015017a15ac0b68e57003e12cc0588d6d0e0e17ec2fe82d700bd001e00180050002395c00f8011002a12cc25783e70abe02c405e8d6d0e0e1c0c01580d101da057401c90130bfa0bac94585bf083a04043f74001800a000c09b800b232e05e40bb815902ba) (ReplayFast.packedGroup 1 0x81830019000600180050002395c03980050006000400a80bd1ada1c0c008856d000e0464028919706f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29912 : (runProg 6 (evenMask 217) (s29912,get4 s29912 0) p29912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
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
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z4848 u8 8),Z1018,Z1018⟩,⟨Z1864,Z5791,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z7314 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z183,Z4062,Z183,Z183⟩,⟨(R u88 (R u87 Z1237 87) 88),Z5007,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2076,(R Z6414 u94 94),Z2076,Z2076⟩,⟨(R u88 Z2879 88),(R Z7453 u94 94),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u78 Z486 78),Z4352,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1414 26),Z5288,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2237 107),Z6840,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3185 126),(R Z7688 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4676,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1612 87),Z5502,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),(R (R Z7006 u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1064 u23 23),(R Z4868 u8 8),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1889,Z5827,Z1889,Z1889⟩,⟨(R u126 Z2762 126),(R (R Z7364 u16 16) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4102,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),Z5037,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2092,(R Z6586 u94 94),Z2092,Z2092⟩,⟨(R u126 Z2978 126),Z7477,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4510,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),Z5326,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2273 107),Z6870,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3239,(R Z7736 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u78 Z814 78),(R Z4742 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1657,Z5681,Z1657,Z1657⟩,⟨(R u49 Z2523 49),Z7072,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z4890 u8 8),Z1113,Z1113⟩,⟨Z1975,(R Z6050 u70 70),Z1975,Z1975⟩,⟨(R Z2813 u23 23),Z7400,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z331,Z4220,Z331,Z331⟩,⟨(R u26 Z1321 26),Z5212,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2175,(R (R Z6730 u64 64) u70 70),Z2175,Z2175⟩,⟨(R u107 Z3044 107),(R Z7534 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z603,Z4556,Z603,Z603⟩,⟨(R Z1515 u94 94),Z5411,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6932 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3304 126),(R Z7774 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z906,(R Z4779 u8 8),Z906,Z906⟩,⟨Z1745,Z5721,Z1745,Z1745⟩,⟨(R u113 Z2555 113),(R Z7193 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩⟩,⟨⟨⟨Z141,(R Z4010 u8 8),Z141,Z141⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4951,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨Z2834,Z7434,Z2834,Z2834⟩⟩,⟨⟨(R u88 Z389 88),Z4276,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1387,Z5263,Z1387,Z1387⟩,⟨(R u43 Z2218 43),Z6795,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3100 124),(R Z7598 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4602,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1585,Z5472,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6962 u70 70) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3359,(R Z7791 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u87 Z979 87),(R Z4803 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1782,Z5760,Z1782,Z1782⟩,⟨Z2647,(R Z7261 u94 94),Z2647,Z2647⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R Z4852 u8 8),Z1025,Z1025⟩,⟨Z1873,Z5797,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z187,Z4076,Z187,Z187⟩,⟨(R u88 Z1243 88),Z5015,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2080,Z6434,Z2080,Z2080⟩,⟨(R u88 Z2885 88),(R Z7457 u94 94),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u78 Z503 78),Z4470,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,Z5303,Z1419,Z1419⟩,⟨(R u107 Z2241 107),(R Z6849 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7697 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z773,Z4694,Z773,Z773⟩,⟨(R u87 Z1616 87),Z5659,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2509 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1070 87),(R Z4872 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1924 109),Z5843,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2774 126),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4118,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1309 26),Z5047,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2096,(R (R Z6598 u64 64) u94 94),Z2096,Z2096⟩,⟨(R u126 Z2989 126),Z7483,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z565,Z4518,Z565,Z565⟩,⟨Z1467,Z5363,Z1467,Z1467⟩,⟨(R u107 Z2277 107),(R Z6886 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3262,(R (R Z7740 u64 64) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R u78 Z818 78),(R Z4746 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u88 Z1668 88),Z5701,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2527 49),(R Z7098 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3528⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z3974 u8 8),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u88 Z1122 88),(R Z4900 u8 8),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6080 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2819,Z7407,Z2819,Z2819⟩⟩,⟨⟨Z335,Z4234,Z335,Z335⟩,⟨(R u26 Z1325 26),Z5216,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2179,(R (R Z6770 u16 16) u94 94),Z2179,Z2179⟩,⟨(R u124 Z3085 124),(R (R Z7538 u64 64) u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z607,Z4566,Z607,Z607⟩,⟨(R u26 Z1520 26),Z5449,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2326 109),(R (R Z6937 u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z7778 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z933 u90 90),(R Z4787 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,Z5728,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z7201 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4020 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1190 87),Z4957,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z6326,Z2049,Z2049⟩,⟨Z2846,Z7439,Z2846,Z2846⟩⟩,⟨⟨(R u88 Z399 88),Z4312,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1392,Z5272,Z1392,Z1392⟩,⟨(R u43 Z2224 43),Z6803,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3104 124),(R Z7602 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4620,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1600 87),Z5476,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2457 u16 16),(R Z6967 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3378,(R (R Z7795 u64 64) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z991,(R Z4807 u8 8),Z991,Z991⟩,⟨(R u107 Z1818 107),Z5764,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2659 124),(R Z7282 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R Z4858 u8 8),Z1029,Z1029⟩,⟨Z1879,Z5803,Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R Z7351 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z191,Z4084,Z191,Z191⟩,⟨(R u88 Z1247 88),Z5022,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2084,(R Z6500 u94 94),Z2084,Z2084⟩,⟨(R u113 Z2934 113),Z7464,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4480,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1427 26),Z5316,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2246 43),(R Z6853 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7703 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z804 78),Z4718,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1625,Z5665,Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z7023 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z4878 u8 8),Z1095,Z1095⟩,⟨Z1939,Z5865,Z1939,Z1939⟩,⟨(R u126 Z2780 126),(R Z7377 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4196,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u26 Z1313 26),Z5196,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2100,(R Z6670 u64 64),Z2100,Z2100⟩,⟨(R u43 Z3018 43),(R Z7488 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4530,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1487,Z5373,Z1487,Z1487⟩,⟨(R u45 Z2301 45),(R (R Z6908 u70 70) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3293 126),Z7757,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1674 u94 94),Z5710,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2531 49),(R Z7177 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3986 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4932,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R (R Z6100 u64 64) u70 70),Z2006,Z2006⟩,⟨(R u87 Z2823 87),Z7413,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4250,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1330 26),Z5247,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R Z2202 u110 110),(R Z6784 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3092 124),(R Z7579 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z614,Z4574,Z614,Z614⟩,⟨Z1572,Z5459,Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z6941 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R Z7782 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z958 u23 23),(R Z4791 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1771,Z5743,Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R Z7239 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩,⟨⟨⟨Z174,(R Z4028 u8 8),Z174,Z174⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4961,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2054,Z6344,Z2054,Z2054⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7444 u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4330,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z5278,Z1399,Z1399⟩,⟨(R u107 Z2228 107),Z6812,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7612,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4636,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1604,Z5483,Z1604,Z1604⟩,⟨Z2480,(R (R Z6992 u70 70) u94 94),Z2480,Z2480⟩,⟨Z3385,(R Z7807 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z998,(R Z4838 u8 8),Z998,Z998⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨(R u124 Z2665 124),(R Z7297 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),(R Z4862 u8 8),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1885,Z5813,Z1885,Z1885⟩,⟨(R Z2755 u62 62),(R Z7360 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4092,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1292,Z5028,Z1292,Z1292⟩,⟨Z2088,Z6560,Z2088,Z2088⟩,⟨(R u26 Z2956 26),Z7469,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z547 107),Z4494,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨(R u107 Z2269 107),(R Z6862 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),(R Z7732 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z808,(R Z4736 u8 8),Z808,Z808⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5671,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z4884 u8 8),Z1103,Z1103⟩,⟨Z1959,Z6006,Z1959,Z1959⟩,⟨Z2795,(R (R Z7391 u16 16) u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z326 u23 23),Z4212,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u26 Z1317 26),Z5204,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6721 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7525,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z594,Z4540,Z594,Z594⟩,⟨Z1509,Z5378,Z1509,Z1509⟩,⟨(R u45 Z2312 45),(R (R Z6926 u16 16) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3298,(R Z7768 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5717,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4002 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4942,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2020,(R Z6256 u16 16),Z2020,Z2020⟩,⟨Z2830,Z7418,Z2830,Z2830⟩⟩,⟨⟨(R u87 Z346 87),Z4266,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1365,Z5254,Z1365,Z1365⟩,⟨(R u43 Z2212 43),Z6789,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3096 124),Z7589,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨Z1578,Z5466,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6949 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3351,(R (R Z7786 u64 64) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u87 Z967 87),(R Z4795 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1778,Z5754,Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z7248 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩⟩,⟨⟨⟨Z178,(R Z4048 u8 8),Z178,Z178⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4993,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2061,(R Z6366 u94 94),Z2061,Z2061⟩,⟨Z2872,Z7449,Z2872,Z2872⟩⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨Z1410,Z5284,Z1410,Z1410⟩,⟨(R u107 Z2233 107),Z6833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),Z7619,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4660,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1608,Z5494,Z1608,Z1608⟩,⟨(R Z2484 u110 110),(R (R Z7002 u70 70) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3433,Z7833,Z3433,Z3433⟩⟩,⟨⟨Z1005,(R Z4842 u8 8),Z1005,Z1005⟩,⟨Z1856,Z5779,Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R Z7303 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1020 88),(R Z4849 u8 8),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1866,Z5792,Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z184,Z4063,Z184,Z184⟩,⟨(R u88 Z1238 88),Z5008,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2077,(R Z6416 u94 94),Z2077,Z2077⟩,⟨(R u88 Z2881 88),(R Z7454 u94 94),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u78 Z492 78),Z4356,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1415 26),Z5293,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2238 107),Z6842,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3186 126),Z7694,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z750,Z4678,Z750,Z750⟩,⟨(R u87 Z1613 87),Z5653,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2506 113),(R (R Z7007 u70 70) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u23 23),(R Z4869 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1890,Z5828,Z1890,Z1890⟩,⟨(R u126 Z2768 126),(R (R Z7365 u16 16) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),Z5038,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2093,(R Z6588 u94 94),Z2093,Z2093⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7478 u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4512,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1459 124),Z5353,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6871,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3258,(R Z7737 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z815 78),(R Z4743 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1658,Z5694,Z1658,Z1658⟩,⟨(R u49 Z2524 49),(R Z7073 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z4893 u8 8),Z1114,Z1114⟩,⟨Z1981,(R (R Z6066 u70 70) u94 94),Z1981,Z1981⟩,⟨Z2815,Z7401,Z2815,Z2815⟩⟩,⟨⟨(R u87 Z332 87),Z4224,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1322 26),Z5213,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2176,(R Z6739 u94 94),Z2176,Z2176⟩,⟨(R u107 Z3045 107),(R Z7535 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z604,Z4558,Z604,Z604⟩,⟨(R Z1516 u94 94),Z5443,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6933 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3305 126),(R (R Z7775 u64 64) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4780 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1753,Z5724,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7194,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩⟩,⟨⟨⟨Z161,(R Z4012 u8 8),Z161,Z161⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4954,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨Z2840,(R Z7435 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u88 Z396 88),Z4284,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,Z5264,Z1388,Z1388⟩,⟨(R u43 Z2221 43),(R Z6797 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3101 124),(R Z7599 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4604,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1588,Z5473,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6963 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3372,(R Z7792 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u87 Z980 87),(R Z4804 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1784,Z5761,Z1784,Z1784⟩,⟨(R Z2650 u60 60),(R Z7263 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1026 88),(R Z4853 u8 8),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1875,Z5798,Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z7343 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z188,Z4078,Z188,Z188⟩,⟨(R u88 Z1244 88),Z5016,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2081,Z6442,Z2081,Z2081⟩,⟨(R u88 Z2886 88),(R Z7458 u94 94),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z509 u90 90),Z4472,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1421,Z5306,Z1421,Z1421⟩,⟨Z2242,(R Z6850 u94 94),Z2242,Z2242⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7698 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z774,Z4696,Z774,Z774⟩,⟨Z1617,Z5662,Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R Z7016 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1082 87),(R Z4875 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1925 109),Z5846,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u126 Z2775 126),(R Z7374 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z270 u8 8),Z4120,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1310 26),Z5050,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2097,(R (R Z6600 u64 64) u94 94),Z2097,Z2097⟩,⟨Z2999,Z7484,Z2999,Z2999⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨Z1468,Z5368,Z1468,Z1468⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6888 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3263,Z7746,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z819 78),(R Z4747 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u88 Z1669 88),Z5704,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2528 49),(R Z7141 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3531⟩⟩,⟨⟨⟨Z88,(R Z3976 u8 8),Z88,Z88⟩,⟨(R u88 Z1125 88),Z4922,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6088 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u87 Z2820 87),Z7408,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4236,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1326 26),Z5217,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2180,Z6780,Z2180,Z2180⟩,⟨(R u124 Z3087 124),Z7552,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z608,Z4568,Z608,Z608⟩,⟨Z1521,Z5453,Z1521,Z1521⟩,⟨(R u109 Z2327 109),(R Z6938 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,(R Z7779 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z934 u90 90),(R Z4788 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1768,Z5733,Z1768,Z1768⟩,⟨(R u49 Z2579 49),(R Z7218 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩⟩,⟨⟨⟨Z165,(R Z4022 u8 8),Z165,Z165⟩,⟨(R u87 Z1193 87),Z4958,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,Z6328,Z2050,Z2050⟩,⟨Z2852,Z7441,Z2852,Z2852⟩⟩,⟨⟨(R Z401 u70 70),Z4322,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1394,Z5273,Z1394,Z1394⟩,⟨(R u43 Z2225 43),(R Z6805 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,(R Z7603 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z663 109),Z4624,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,Z5477,Z1601,Z1601⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6968 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3380,(R (R Z7796 u64 64) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z992,(R Z4808 u8 8),Z992,Z992⟩,⟨(R u107 Z1819 107),Z5767,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2662 124),(R Z7293 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R Z4859 u8 8),Z1031,Z1031⟩,⟨Z1880,Z5806,Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z192,Z4086,Z192,Z192⟩,⟨(R u88 Z1253 88),Z5023,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2085,Z6528,Z2085,Z2085⟩,⟨(R u113 Z2937 113),Z7466,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4488,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,Z5317,Z1430,Z1430⟩,⟨(R u43 Z2247 43),(R Z6854 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,(R (R Z7704 u64 64) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z805 78),Z4720,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1626,Z5666,Z1626,Z1626⟩,⟨(R u113 Z2515 113),(R Z7025 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R Z4879 u8 8),Z1100,Z1100⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨Z2783,(R (R Z7382 u16 16) u64 64),Z2783,Z2783⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R u26 Z1314 26),Z5197,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2101,(R Z6672 u64 64),Z2101,Z2101⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7492 u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4532,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1488,Z5375,Z1488,Z1488⟩,⟨(R u45 Z2309 45),(R (R Z6917 u16 16) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3294 126),(R Z7758 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4772 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1678,Z5712,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R Z7178 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3988 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4933,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2012,(R Z6134 u94 94),Z2012,Z2012⟩,⟨Z2827,(R Z7414 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z343 87),Z4252,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1331 26),Z5248,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R Z2203 u110 110),Z6786,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z3093 124),Z7580,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z615,Z4576,Z615,Z615⟩,⟨Z1573,Z5463,Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z6942 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,(R Z7783 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z959 u23 23),(R Z4792 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,Z5746,Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z7240,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩⟩,⟨⟨⟨Z175,(R Z4032 u8 8),Z175,Z175⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4962,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2055,(R Z6346 u64 64),Z2055,Z2055⟩,⟨(R (R Z2866 u24 24) u64 64),Z7445,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z6813,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7613,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4648,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1605,Z5487,Z1605,Z1605⟩,⟨Z2481,(R Z6997 u70 70),Z2481,Z2481⟩,⟨Z3388,(R Z7814 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z999,(R Z4839 u8 8),Z999,Z999⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨(R u124 Z2668 124),(R (R Z7298 u16 16) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,(R Z4863 u8 8),Z1039,Z1039⟩,⟨Z1886,Z5818,Z1886,Z1886⟩,⟨(R Z2756 u62 62),(R (R Z7361 u16 16) u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4096,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,Z5029,Z1293,Z1293⟩,⟨Z2089,(R Z6568 u64 64),Z2089,Z2089⟩,⟨(R u26 Z2966 26),Z7474,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u107 Z548 107),Z4496,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1448 124),Z5321,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2270 107),Z6863,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3236 u64 64),(R Z7733 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z809,(R Z4739 u8 8),Z809,Z809⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5674,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2520 113),(R Z7031 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,(R Z4885 u8 8),Z1104,Z1104⟩,⟨Z1962,Z6008,Z1962,Z1962⟩,⟨Z2801,(R Z7392 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z328,Z4214,Z328,Z328⟩,⟨(R u26 Z1318 26),Z5207,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6722 u70 70) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7530 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z596,Z4550,Z596,Z596⟩,⟨Z1510,Z5381,Z1510,Z1510⟩,⟨(R u109 Z2319 109),(R (R Z6927 u16 16) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R u124 Z3301 124) 126),(R Z7769 u94 94),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4776 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5718,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),Z7189,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4004 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4943,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2021,(R (R Z6260 u16 16) u94 94),Z2021,Z2021⟩,⟨(R u87 Z2831 87),Z7419,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z348,Z4268,Z348,Z348⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z6790,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3097 124),Z7593,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4594,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,Z5467,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6950 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3352,(R Z7787 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u87 Z968 87),(R Z4798 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1779,Z5755,Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z7255,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩⟩,⟨⟨⟨Z179,Z4054,Z179,Z179⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4998,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2063,(R Z6368 u94 94),Z2063,Z2063⟩,⟨(R u88 Z2873 88),Z7450,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z463,Z4346,Z463,Z463⟩,⟨Z1411,Z5285,Z1411,Z1411⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),Z7623,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z724,Z4670,Z724,Z724⟩,⟨(R u87 Z1609 87),Z5495,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u110 110),(R (R Z7003 u70 70) u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3434,Z7837,Z3434,Z3434⟩⟩,⟨⟨Z1009,(R Z4843 u8 8),Z1009,Z1009⟩,⟨Z1858,Z5782,Z1858,Z1858⟩,⟨(R u124 Z2672 124),(R Z7305 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1021 88),(R Z4850 u8 8),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1869,Z5795,Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R Z7327 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,⟨(R u88 Z1239 88),Z5012,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2078,Z6422,Z2078,Z2078⟩,⟨(R u88 Z2882 88),(R Z7455 u94 94),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u78 Z496 78),Z4366,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1416 26),Z5294,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2239 107),(R Z6847 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3189 126),Z7695,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z756,Z4680,Z756,Z756⟩,⟨Z1614,Z5654,Z1614,Z1614⟩,⟨(R u113 Z2507 113),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R Z4870 u8 8),Z1067,Z1067⟩,⟨(R u45 Z1892 45),Z5834,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2769 126),(R (R Z7366 u16 16) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4106,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,Z5043,Z1306,Z1306⟩,⟨Z2094,(R Z6592 u94 94),Z2094,Z2094⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7479,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4514,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),Z5358,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2275 107),Z6872,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3260,(R Z7738 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z816 78),(R Z4744 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u88 Z1660 88),Z5697,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2525 49),Z7076,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z4894 u8 8),Z1115,Z1115⟩,⟨(R Z1990 u110 110),(R (R Z6068 u70 70) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u87 Z2817 87),(R Z7402 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z333,Z4228,Z333,Z333⟩,⟨(R u26 Z1323 26),Z5214,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2177,Z6742,Z2177,Z2177⟩,⟨(R u124 Z3080 124),(R Z7536 u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z605,Z4560,Z605,Z605⟩,⟨(R Z1517 u94 94),Z5444,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6935 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3307 124),(R Z7776 u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4783 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1754,Z5725,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7196,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4014 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4955,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2047,(R Z6314 u94 94),Z2047,Z2047⟩,⟨Z2841,Z7436,Z2841,Z2841⟩⟩,⟨⟨Z397,Z4296,Z397,Z397⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨(R u43 Z2222 43),Z6800,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3102 124),(R Z7600 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4608,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1591,Z5474,Z1591,Z1591⟩,⟨Z2435,(R Z6965 u70 70),Z2435,Z2435⟩,⟨Z3373,(R (R Z7793 u64 64) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z986,(R Z4805 u8 8),Z986,Z986⟩,⟨(R u43 Z1789 43),Z5762,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,(R (R Z7264 u64 64) u94 94),Z2651,Z2651⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1027 88),(R Z4854 u8 8),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1876,Z5801,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z189,Z4080,Z189,Z189⟩,⟨(R u88 Z1245 88),Z5017,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2082,(R Z6446 u64 64),Z2082,Z2082⟩,⟨Z2887,(R Z7459 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z512,Z4474,Z512,Z512⟩,⟨(R u26 Z1424 26),Z5309,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2243 43),(R Z6851 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7701 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z775,Z4706,Z775,Z775⟩,⟨(R u87 Z1618 87),Z5663,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2511 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1083 87),(R Z4876 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),Z5853,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2777 126),(R Z7375 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4192,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1311 26),Z5053,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2098,Z6608,Z2098,Z2098⟩,⟨(R u43 Z3011 43),(R Z7485 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4524,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,Z5369,Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R (R Z6892 u70 70) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7747 u64 64),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨Z828,(R Z4750 u8 8),Z828,Z828⟩,⟨Z1670,Z5708,Z1670,Z1670⟩,⟨(R u49 Z2529 49),(R (R Z7144 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3982 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z4927,Z1128,Z1128⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6092 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2821,(R Z7410 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z340 87),Z4238,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1327 26),Z5218,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2196,Z6782,Z2196,Z2196⟩,⟨(R u124 Z3089 124),(R Z7556 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z612,Z4570,Z612,Z612⟩,⟨(R u26 Z1524 26),Z5454,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6939 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3319,(R Z7780 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z936,(R Z4789 u8 8),Z936,Z936⟩,⟨Z1769,Z5734,Z1769,Z1769⟩,⟨(R u49 Z2588 49),Z7219,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨Z172,(R Z4024 u8 8),Z172,Z172⟩,⟨(R u87 Z1194 87),Z4959,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2051,Z6336,Z2051,Z2051⟩,⟨(R Z2861 u64 64),Z7442,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨Z1397,Z5276,Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R Z6809 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R (R Z7604 u64 64) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4628,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1602,Z5481,Z1602,Z1602⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6970 u64 64) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,(R Z7802 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z993,(R Z4809 u8 8),Z993,Z993⟩,⟨(R u107 Z1827 107),Z5768,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2663 124),(R Z7294 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1032 88),(R Z4860 u8 8),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1882,Z5807,Z1882,Z1882⟩,⟨Z2734,(R (R Z7353 u16 16) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨Z1254,Z5024,Z1254,Z1254⟩,⟨Z2086,(R Z6536 u94 94),Z2086,Z2086⟩,⟨Z2942,(R Z7467 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4490,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1445,Z5318,Z1445,Z1445⟩,⟨(R u43 Z2249 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3232 u64 64),Z7708,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4734 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5667,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R Z4882 u8 8),Z1101,Z1101⟩,⟨Z1955,(R Z5994 u94 94),Z1955,Z1955⟩,⟨Z2787,(R Z7383 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4208,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u26 Z1315 26),Z5198,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6708 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7517,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4534,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1489,Z5376,Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R (R Z6919 u16 16) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3295 124),(R Z7762 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4773 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5713,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3990 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4937,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2017,(R Z6136 u94 94),Z2017,Z2017⟩,⟨(R u87 Z2828 87),Z7415,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z344,Z4254,Z344,Z344⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨(R Z2204 u110 110),Z6787,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 Z3094 124),Z7584,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z616,Z4586,Z616,Z616⟩,⟨Z1575,Z5464,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6943 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,(R Z7784 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z960,(R Z4793 u8 8),Z960,Z960⟩,⟨Z1774,Z5749,Z1774,Z1774⟩,⟨(R u113 Z2605 113),Z7246,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩,⟨⟨⟨Z176,(R Z4036 u8 8),Z176,Z176⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4965,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2057,(R Z6348 u64 64),Z2057,Z2057⟩,⟨Z2867,Z7446,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4338,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨(R u107 Z2230 107),(R Z6817 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7617 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4652,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1606 87),Z5488,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2482 u110 110),(R (R Z7000 u64 64) u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3390,(R Z7816 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z1003,(R Z4840 u8 8),Z1003,Z1003⟩,⟨Z1850,Z5775,Z1850,Z1850⟩,⟨(R u124 Z2669 124),(R Z7299 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R Z4864 u8 8),Z1042,Z1042⟩,⟨Z1887,Z5819,Z1887,Z1887⟩,⟨Z2757,(R (R Z7362 u16 16) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z206 1),Z4098,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1301 u90 90),Z5030,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2090,(R Z6578 u94 94),Z2090,Z2090⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7475,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4498,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1449 124),Z5322,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6865,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3237,(R Z7734 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z810,(R Z4740 u8 8),Z810,Z810⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5675,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z4888 u8 8),Z1105,Z1105⟩,⟨Z1964,(R Z6042 u70 70),Z1964,Z1964⟩,⟨Z2804,(R (R Z7396 u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z329 87),Z4216,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1319 26),Z5210,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6724 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7531 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z599,Z4552,Z599,Z599⟩,⟨(R Z1513 u94 94),Z5386,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2320 109),(R (R Z6928 u16 16) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7771 u94 94),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z883,(R Z4777 u8 8),Z883,Z883⟩,⟨Z1731,Z5719,Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z7191,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4945,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2032,(R Z6264 u16 16),Z2032,Z2032⟩,⟨(R u87 Z2832 87),Z7420,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u88 Z385 88),Z4272,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1383,Z5258,Z1383,Z1383⟩,⟨(R u43 Z2214 43),Z6791,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3098 124),(R Z7596 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4596,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1582,Z5468,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6960 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3353,(R Z7788 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z970,(R Z4801 u8 8),Z970,Z970⟩,⟨Z1780,Z5756,Z1780,Z1780⟩,⟨Z2626,(R Z7256 u64 64),Z2626,Z2626⟩,Z3680⟩⟩,⟨⟨⟨Z180,Z4056,Z180,Z180⟩,⟨(R u88 (R u87 Z1235 87) 88),Z5002,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2066,Z6406,Z2066,Z2066⟩,⟨(R u88 Z2875 88),Z7451,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u26 Z469 26),Z4348,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1412,Z5286,Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z6837,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),(R Z7626 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4672,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1610,Z5498,Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R (R Z7004 u70 70) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3439,(R Z7841 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4844 u8 8),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1859,Z5785,Z1859,Z1859⟩,⟨(R u124 Z2674 124),(R (R Z7306 u16 16) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1022 88),(R Z4851 u8 8),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1870,Z5796,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z7328 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z186,Z4074,Z186,Z186⟩,⟨(R u88 Z1240 88),Z5014,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2079,Z6430,Z2079,Z2079⟩,⟨(R u88 Z2884 88),(R Z7456 u94 94),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u78 Z498 78),Z4368,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1418,Z5299,Z1418,Z1418⟩,⟨(R u107 Z2240 107),(R Z6848 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3195 126),(R Z7696 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z772,Z4692,Z772,Z772⟩,⟨(R u87 Z1615 87),Z5658,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2508 113),(R Z7012 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R Z1068 u23 23),(R Z4871 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1918 109),Z5839,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2771 126),(R (R Z7368 u16 16) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4108,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1308 26),Z5046,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2095,(R Z6596 u94 94),Z2095,Z2095⟩,⟨(R u124 Z2986 124),Z7480,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z559,Z4516,Z559,Z559⟩,⟨Z1466,Z5362,Z1466,Z1466⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6875,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3261,(R Z7739 u94 94),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z817 78),(R Z4745 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1661,Z5698,Z1661,Z1661⟩,⟨(R u49 Z2526 49),Z7078,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),(R Z4897 u8 8),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6078 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2818,Z7405,Z2818,Z2818⟩⟩,⟨⟨(R u87 Z334 87),Z4232,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1324 26),Z5215,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2178,Z6758,Z2178,Z2178⟩,⟨(R u124 Z3082 124),(R Z7537 u94 94),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z606,Z4564,Z606,Z606⟩,⟨Z1518,Z5448,Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R Z6936 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3309 124),(R Z7777 u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z932,(R Z4784 u8 8),Z932,Z932⟩,⟨Z1755,Z5726,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7200,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4016 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1188 87),Z4956,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,(R Z6316 u94 94),Z2048,Z2048⟩,⟨Z2843,Z7438,Z2843,Z2843⟩⟩,⟨⟨(R u88 Z398 88),Z4300,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1390,Z5268,Z1390,Z1390⟩,⟨(R u43 Z2223 43),Z6802,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3103 124),(R Z7601 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4618,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,Z5475,Z1599,Z1599⟩,⟨(R Z2456 u64 64),(R Z6966 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3375,(R Z7794 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z989,(R Z4806 u8 8),Z989,Z989⟩,⟨(R u107 Z1815 107),Z5763,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2652 u60 60),(R Z7271 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1028 88),(R Z4855 u8 8),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1877,Z5802,Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z7345 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z190,Z4082,Z190,Z190⟩,⟨(R u88 Z1246 88),Z5020,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2083,(R Z6498 u94 94),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4476,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1425 26),Z5315,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2244 43),(R Z6852 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7702 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨Z1621,Z5664,Z1621,Z1621⟩,⟨(R u113 Z2512 113),(R Z7022 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R Z4877 u8 8),Z1093,Z1093⟩,⟨(R u109 Z1936 109),Z5859,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2778 126),(R (R Z7376 u16 16) u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4194,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1312 26),Z5193,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2099,Z6668,Z2099,Z2099⟩,⟨(R u43 Z3016 43),(R Z7487 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4528,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,Z5372,Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z6897 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3292 126),Z7748,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4768 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1671 88),Z5709,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u49 Z2530 49),(R Z7173 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3984 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),Z4928,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1996,(R (R Z6098 u64 64) u70 70),Z1996,Z1996⟩,⟨(R u87 Z2822 87),Z7412,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z341,Z4240,Z341,Z341⟩,⟨(R u26 Z1328 26),Z5221,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2201,Z6783,Z2201,Z2201⟩,⟨(R u124 Z3091 124),Z7558,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z613,Z4572,Z613,Z613⟩,⟨(R u26 Z1530 26),Z5458,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),(R Z6940 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R (R Z7781 u64 64) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z957 u23 23),(R Z4790 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1770,Z5739,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z7238,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩⟩,⟨⟨⟨Z173,(R Z4026 u8 8),Z173,Z173⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4960,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2052,Z6340,Z2052,Z2052⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7443 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4328,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,Z5277,Z1398,Z1398⟩,⟨(R u107 Z2227 107),Z6811,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7608,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u78 Z698 78),Z4632,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1603 87),Z5482,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6983 u70 70) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3384,Z7805,Z3384,Z3384⟩⟩,⟨⟨Z997,(R Z4812 u8 8),Z997,Z997⟩,⟨(R u107 Z1828 107),Z5769,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,(R Z7296 u16 16),Z2664,Z2664⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1033 88),(R Z4861 u8 8),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1884,Z5810,Z1884,Z1884⟩,⟨Z2750,(R Z7354 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z194,Z4090,Z194,Z194⟩,⟨(R u26 Z1255 26),Z5025,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2087,Z6540,Z2087,Z2087⟩,⟨Z2946,Z7468,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),Z4492,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1446 124),Z5319,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2251 43),Z6857,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3234 u64 64),(R Z7711 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4735 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5668,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7027 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R Z4883 u8 8),Z1102,Z1102⟩,⟨Z1956,(R Z5996 u94 94),Z1956,Z1956⟩,⟨Z2792,(R (R Z7387 u16 16) u64 64),Z2792,Z2792⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4210,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1316 26),Z5203,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6716 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7522 u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z592,Z4536,Z592,Z592⟩,⟨Z1503,Z5377,Z1503,Z1503⟩,⟨(R u45 Z2311 45),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3297 124),Z7764,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4774 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5716,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7186 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3992 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4940,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2018,Z6182,Z2018,Z2018⟩,⟨(R u87 Z2829 87),Z7417,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4256,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1362,Z5253,Z1362,Z1362⟩,⟨(R Z2206 u110 110),Z6788,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u124 Z3095 124),(R Z7588 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z617,Z4588,Z617,Z617⟩,⟨Z1576,Z5465,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6945 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3339,(R Z7785 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z962 u23 23),(R Z4794 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1775,Z5753,Z1775,Z1775⟩,⟨(R u113 Z2612 113),(R Z7247 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩⟩,⟨⟨⟨Z177,(R Z4046 u8 8),Z177,Z177⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4992,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2060,Z6350,Z2060,Z2060⟩,⟨(R u88 Z2870 88),Z7447,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,Z5281,Z1409,Z1409⟩,⟨(R u107 Z2232 107),(R Z6830 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),Z7618,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4656,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1607 87),Z5489,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2483 u110 110),(R (R Z7001 u70 70) u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3432,Z7819,Z3432,Z3432⟩⟩,⟨⟨Z1004,(R Z4841 u8 8),Z1004,Z1004⟩,⟨Z1853,Z5778,Z1853,Z1853⟩,⟨Z2670,(R Z7301 u16 16),Z2670,Z2670⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),(R Z4867 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1888,Z5823,Z1888,Z1888⟩,⟨(R Z2759 u62 62),(R (R Z7363 u16 16) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),Z5032,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2091,(R Z6580 u94 94),Z2091,Z2091⟩,⟨(R u124 Z2975 124),Z7476,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4500,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1457 124),Z5323,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2272 107),Z6869,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3238,(R Z7735 u94 94),Z3238,Z3238⟩⟩,⟨⟨Z811,(R Z4741 u8 8),Z811,Z811⟩,⟨(R u88 Z1656 88),Z5679,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨Z2522,(R (R Z7067 u16 16) u64 64),Z2522,Z2522⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z4889 u8 8),Z1112,Z1112⟩,⟨Z1972,(R Z6044 u70 70),Z1972,Z1972⟩,⟨(R Z2810 u23 23),(R (R Z7397 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z330,Z4218,Z330,Z330⟩,⟨(R u26 Z1320 26),Z5211,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2155,(R Z6725 u70 70),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7532 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z602,Z4554,Z602,Z602⟩,⟨(R Z1514 u94 94),Z5408,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2321 109),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7772 u94 94),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4778 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1742,Z5720,Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z7192,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩⟩,⟨⟨⟨Z139,(R Z4008 u8 8),Z139,Z139⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4948,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2043,(R (R Z6292 u16 16) u64 64),Z2043,Z2043⟩,⟨(R u87 Z2833 87),(R Z7422 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u88 Z387 88),Z4274,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1385,Z5259,Z1385,Z1385⟩,⟨(R u43 Z2217 43),(R Z6792 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3099 124),(R Z7597 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4600,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1584,Z5469,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6961 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,(R (R Z7790 u64 64) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z971,(R Z4802 u8 8),Z971,Z971⟩,⟨Z1781,Z5757,Z1781,Z1781⟩,⟨Z2628,(R Z7257 u94 94),Z2628,Z2628⟩,Z3684⟩⟩,⟨⟨⟨Z182,Z4061,Z182,Z182⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5003,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R Z2072 u8 8),Z6410,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u88 Z2876 88),(R Z7452 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u26 Z475 26),Z4350,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1413,Z5287,Z1413,Z1413⟩,⟨(R u107 Z2236 107),(R Z6839 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),(R Z7629 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4674,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1611,Z5499,Z1611,Z1611⟩,⟨(R u49 Z2495 49),(R (R Z7005 u70 70) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩,⟨⟨Z1017,(R Z4845 u8 8),Z1017,Z1017⟩,⟨Z1862,Z5789,Z1862,Z1862⟩,⟨Z2677,(R (R Z7311 u16 16) u94 94),Z2677,Z2677⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29912 ok29912)
