import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25420 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 11841668929566) (lf 3589) (lf 3589)) (node (lf 84643) (lf 66711580) (lf 84643) (lf 84643)) (node (lf 27165) (lf 15971274248200) (lf 27165) (lf 27165)) (node (lf 64872167) (lf 6203738284902412) (lf 64872167) (lf 64872167))) (node (node (lf 27022135943) (lf 11839088900112) (lf 27022135943) (lf 27022135943)) (node (lf 23800925861) (lf 13218611227688) (lf 23800925861) (lf 23800925861)) (node (lf 53843595) (lf 29969382420) (lf 53843595) (lf 53843595)) (node (lf 64875251) (lf 7330053738222628) (lf 64875251) (lf 64875251))) (node (node (lf 7259959083474570) (lf 25809664024) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8468586023) (lf 17482441071660) (lf 8468586023) (lf 8468586023)) (node (lf 109267) (lf 28364533802) (lf 109267) (lf 109267)) (lf 215313)) (node (node (lf 40185479) (lf 11979749609500) (lf 40185479) (lf 40185479)) (node (lf 32664022707) (lf 14594347673658) (lf 32664022707) (lf 32664022707)) (node (lf 128715) (lf 64084179) (lf 128715) (lf 128715)) (lf 210255))) (node (node (node (lf 83603) (lf 25817073204) (lf 83603) (lf 83603)) (node (lf 24338844293) (lf 13217534860318) (lf 24338844293) (lf 24338844293)) (node (lf 101059) (lf 14523468636172) (lf 101059) (lf 101059)) (node (lf 17073763371208) (lf 12113434664972) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 37558923) (lf 7259544870211600) (lf 37558923) (lf 37558923)) (node (lf 5370334616419582986) (lf 7473128226723880) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31863442061) (lf 55394366) (lf 31863442061) (lf 31863442061)) (node (lf 8742593090398388) (lf 16386953894948) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 23794622093) (lf 7189177199251480) (lf 23794622093) (lf 23794622093)) (node (lf 5444222897855679502) (lf 17067440370734) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 61017) (lf 29976719408) (lf 61017) (lf 61017)) (lf 215327)) (node (node (lf 11015690987656) (lf 25814915100) (lf 11015690987656) (lf 11015690987656)) (node (lf 24340417173) (lf 33340096590) (lf 24340417173) (lf 24340417173)) (node (lf 15491736383696) (lf 31717396488) (lf 15491736383696) (lf 15491736383696)) (lf 215409))) (node (node (node (lf 51712645) (lf 27699267150) (lf 51712645) (lf 51712645)) (node (lf 31050257063) (lf 34141715486) (lf 31050257063) (lf 31050257063)) (node (lf 20746823) (lf 32807655436) (lf 20746823) (lf 20746823)) (node (lf 61707947) (lf 16240650769422) (lf 61707947) (lf 61707947))) (node (node (lf 4830535840238408708) (lf 6415944567515152) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8245948290253962) (lf 7259960945171500) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 32132404879) (lf 28362960932) (lf 32132404879) (lf 32132404879)) (node (lf 33484826856) (lf 16241731855402) (lf 33484826856) (lf 33484826856))) (node (node (lf 28097987217) (lf 13218338596888) (lf 28097987217) (lf 28097987217)) (node (lf 90673) (lf 13219151246388) (lf 90673) (lf 90673)) (node (lf 114327) (lf 31730787378) (lf 114327) (lf 114327)) (lf 216367)) (node (node (lf 19520230533132) (lf 30111983644) (lf 19520230533132) (lf 19520230533132)) (node (lf 24608590998) (lf 17070937909324) (lf 24608590998) (lf 24608590998)) (node (lf 124647) (lf 18269892616) (lf 124647) (lf 124647)) (lf 14044983498768))) (node (node (node (lf 43851399) (lf 34145404494) (lf 43851399) (lf 43851399)) (node (lf 7663276583) (lf 13217269045288) (lf 7663276583) (lf 7663276583)) (node (lf 31327621829) (lf 15352397864974) (lf 31327621829) (lf 31327621829)) (node (lf 34288279215) (lf 16248973873172) (lf 34288279215) (lf 34288279215))) (node (node (lf 10615537167) (lf 7261743893483536) (lf 10615537167) (lf 10615537167)) (node (lf 31855040165) (lf 7049679344792620) (lf 31855040165) (lf 31855040165)) (node (lf 21271057) (lf 28363485222) (lf 21271057) (lf 21271057)) (node (lf 17557085609182) (lf 31736254526) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 28635900563) (lf 17481630519320) (lf 28635900563) (lf 28635900563)) (node (lf 25950507665) (lf 34156406836) (lf 25950507665) (lf 25950507665)) (node (lf 56988313) (lf 31999188030) (lf 56988313) (lf 56988313)) (lf 197951)) (node (node (lf 30241275537) (lf 28504533020) (lf 30241275537) (lf 30241275537)) (node (lf 15492651) (lf 15346490689544) (lf 15492651) (lf 15492651)) (node (lf 61196997) (lf 32811061256) (lf 61196997) (lf 61196997)) (lf 26213891100)))) (node (node (node (node (lf 69253) (lf 14590448019486) (lf 69253) (lf 69253)) (node (lf 84517) (lf 7048440515153950) (lf 84517) (lf 84517)) (node (lf 8471211551) (lf 16385201724424) (lf 8471211551) (lf 8471211551)) (node (lf 60657319) (lf 8174063136557068) (lf 60657319) (lf 60657319))) (node (node (lf 27017945737) (lf 14175560022032) (lf 27017945737) (lf 27017945737)) (node (lf 31319216807) (lf 13219148100648) (lf 31319216807) (lf 31319216807)) (node (lf 10891856397) (lf 31733917716) (lf 10891856397) (lf 10891856397)) (node (lf 65922739) (lf 12116654317604) (lf 65922739) (lf 65922739))) (node (node (lf 2285640201) (lf 33325856792) (lf 2285640201) (lf 2285640201)) (node (lf 14914708015) (lf 34150111276) (lf 14914708015) (lf 14914708015)) (node (lf 109141) (lf 14526160865322) (lf 109141) (lf 109141)) (lf 199957)) (node (node (lf 41758343) (lf 25813864476) (lf 41758343) (lf 41758343)) (node (lf 8527424074368146) (lf 15421665749050) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 59095765) (lf 7327988395808776) (lf 59095765) (lf 59095765)) (lf 211285))) (node (node (node (lf 3412485) (lf 26222883898) (lf 3412485) (lf 3412485)) (node (lf 8033879178167428) (lf 6556683935967262) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11428729413) (lf 29967282188) (lf 11428729413) (lf 11428729413)) (node (lf 17073762832552) (lf 14312462646284) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 44899979) (lf 17477333438480) (lf 44899979) (lf 44899979)) (node (lf 5372024291182003210) (lf 17070123162664) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8317833031813260) (lf 29985161296) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 65400563) (lf 22296424486) (lf 65400563) (lf 65400563))) (node (node (lf 28089589385) (lf 17477335535640) (lf 28089589385) (lf 28089589385)) (node (lf 23802498703) (lf 34141723694) (lf 23802498703) (lf 23802498703)) (node (lf 36375) (lf 15350796159024) (lf 36375) (lf 36375)) (lf 199973)) (node (node (lf 14864921995400) (lf 14591636559900) (lf 14864921995400) (lf 14864921995400)) (node (lf 24340154516) (lf 65126592) (lf 24340154516) (lf 24340154516)) (node (lf 15491735330976) (lf 7329637663262728) (lf 15491735330976) (lf 15491735330976)) (lf 199555))) (node (node (node (lf 43330181) (lf 65111744) (lf 43330181) (lf 43330181)) (node (lf 31050256007) (lf 17482168965150) (lf 31050256007) (lf 31050256007)) (node (lf 60661447) (lf 15346492262414) (lf 60661447) (lf 60661447)) (node (lf 31871060172) (lf 8388193296097294) (lf 31871060172) (lf 31871060172))) (node (node (lf 27560059533) (lf 17066895633424) (lf 27560059533) (lf 27560059533)) (node (lf 6588487181) (lf 6415948325611564) (lf 6588487181) (lf 6588487181)) (node (lf 8389164252632206) (lf 15352403632164) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33484296408) (lf 16248979640362) (lf 33484296408) (lf 33484296408))) (node (node (lf 40708755) (lf 17479214591000) (lf 40708755) (lf 40708755)) (node (lf 12868113) (lf 7471892886746164) (lf 12868113) (lf 12868113)) (node (lf 8670640303869078) (lf 28371355704) (lf 8670640303869078) (lf 8670640303869078)) (lf 197939)) (node (node (lf 10069198377858062) (lf 13768341875740) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33065618582) (lf 17483255294030) (lf 33065618582) (lf 33065618582)) (node (lf 120515) (lf 16373517938696) (lf 120515) (lf 120515)) (lf 34142494736))) (node (node (node (lf 6977933276680327) (lf 34146977364) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14107824679) (lf 6415535471877160) (lf 14107824679) (lf 14107824679)) (node (lf 31329723081) (lf 31733914638) (lf 31329723081) (lf 31329723081)) (node (lf 17486886575278) (lf 31720030250) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 27824824975) (lf 7262018771392528) (lf 27824824975) (lf 27824824975)) (node (lf 31856089741) (lf 17067439846444) (lf 31856089741) (lf 31856089741)) (node (lf 28105872017) (lf 14526159816742) (lf 28105872017) (lf 28105872017)) (node (lf 203659) (lf 16386965429328) (lf 203659) (lf 203659))) (node (node (lf 28635900549) (lf 17070924277784) (lf 28635900549) (lf 28635900549)) (node (lf 13217941770384) (lf 15418175026230) (lf 13217941770384) (lf 13217941770384)) (node (lf 38427) (lf 31730796612) (lf 38427) (lf 38427)) (lf 222127)) (node (node (lf 30249665177) (lf 14595394670620) (lf 30249665177) (lf 30249665177)) (node (lf 25145463962) (lf 15347295998984) (lf 25145463962) (lf 25145463962)) (node (lf 62245541) (lf 5991120222297100) (lf 62245541) (lf 62245541)) (lf 26217568284)))) (node (node (node (node (lf 99973) (lf 26222876716) (lf 99973) (lf 99973)) (node (lf 5263725831013024772) (lf 6133921711937566) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 11192967450090526) (lf 15344344246284) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 12673603213496360) (lf 8385306809617420) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 7047339141565572) (lf 6414432739015696) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31317117577) (lf 14182026091560) (lf 31317117577) (lf 31317117577)) (node (lf 22825623914508) (lf 29973626916) (lf 22825623914508) (lf 22825623914508)) (node (lf 32947153589) (lf 16791486096420) (lf 32947153589) (lf 32947153589))) (node (node (lf 6581131785) (lf 7047752515075096) (lf 6581131785) (lf 6581131785)) (node (lf 14910510631) (lf 13218344364078) (lf 14910510631) (lf 14910510631)) (node (lf 32940337813) (lf 15972893773866) (lf 32940337813) (lf 32940337813)) (lf 214297)) (node (node (lf 78361) (lf 14591099686940) (lf 78361) (lf 78361)) (node (lf 7664330277) (lf 34150118458) (lf 7664330277) (lf 7664330277)) (node (lf 48719) (lf 7328125834763272) (lf 48719) (lf 48719)) (lf 221525))) (node (node (node (lf 5511685) (lf 30113613370) (lf 5511685) (lf 5511685)) (node (lf 7394316839) (lf 17066899303454) (lf 7394316839) (lf 7394316839)) (node (lf 30791801541) (lf 14527763619852) (lf 30791801541) (lf 30791801541)) (node (lf 62773995) (lf 16248971776012) (lf 62773995) (lf 62773995))) (node (node (lf 7118946179815563) (lf 15416286009360) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25144153739) (lf 34150109224) (lf 25144153739) (lf 25144153739)) (node (lf 14919441935) (lf 32002359406) (lf 14919441935) (lf 14919441935)) (node (lf 66973427) (lf 31718931494) (lf 66973427) (lf 66973427))) (node (node (lf 23794621065) (lf 13217264850968) (lf 23794621065) (lf 23794621065)) (node (lf 32123999911) (lf 17070930044974) (lf 32123999911) (lf 32123999911)) (node (lf 111303) (lf 31733932080) (lf 111303) (lf 111303)) (lf 197927)) (node (node (lf 41760403) (lf 12392873352220) (lf 41760403) (lf 41760403)) (node (lf 93751) (lf 7473132521691208) (lf 93751) (lf 93751)) (node (lf 54887) (lf 11425703021576) (lf 54887) (lf 54887)) (lf 11221713563664))) (node (node (node (lf 3936775) (lf 33338525256) (lf 3936775) (lf 3936775)) (node (lf 8104385361822854) (lf 17483242711070) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 10890807817) (lf 15347297571854) (lf 10890807817) (lf 10890807817)) (node (lf 16317982808236) (lf 6274108103346196) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7189451020506244) (lf 17067432506384) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 12868133) (lf 15417367095340) (lf 12868133) (lf 12868133)) (node (lf 21274189) (lf 31733925924) (lf 21274189) (lf 21274189)) (node (lf 65922747) (lf 16244149356592) (lf 65922747) (lf 65922747))) (node (node (lf 7121154581) (lf 17067434603544) (lf 7121154581) (lf 7121154581)) (node (lf 25950510765) (lf 14594346100788) (lf 25950510765) (lf 25950510765)) (node (lf 59093717) (lf 61974072) (lf 59093717) (lf 59093717)) (lf 198969)) (node (node (lf 7821947101064334) (lf 34139040796) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 7664325145) (lf 34156423252) (lf 7664325145) (lf 7664325145)) (node (lf 100003) (lf 16244138870792) (lf 100003) (lf 100003)) (lf 13425302336536))) (node (node (node (lf 9808650761) (lf 10464695169040) (lf 9808650761) (lf 9808650761)) (node (lf 14105727525) (lf 17065828178984) (lf 14105727525) (lf 14105727525)) (node (lf 8177095005538440) (lf 14521860114452) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29151825) (lf 31736283240) (lf 29151825) (lf 29151825))) (node (node (lf 27829018251) (lf 17070922180624) (lf 27829018251) (lf 27829018251)) (node (lf 16241464267916) (lf 15420051460140) (lf 16241464267916) (lf 16241464267916)) (node (lf 30253882001) (lf 15972892725286) (lf 30253882001) (lf 30253882001)) (lf 200969)) (node (node (lf 14592727393412) (lf 11566088993820) (lf 14592727393412) (lf 14592727393412)) (node (lf 5514450355327091730) (lf 34141727798) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 128733) (lf 32804544592) (lf 128733) (lf 128733)) (lf 206149)) (node (node (lf 15418974878872) (lf 34144819228) (lf 15418974878872) (lf 15418974878872)) (node (lf 17205014647962) (lf 28355620872) (lf 17205014647962) (lf 17205014647962)) (node (lf 8601235784829092) (lf 16236892134412) (lf 8601235784829092) (lf 8601235784829092)) (lf 26221245468)))) (node (node (node (node (lf 99975) (lf 30115977260) (lf 99975) (lf 99975)) (node (lf 30781297317) (lf 15416289679390) (lf 30781297317) (lf 30781297317)) (node (lf 50684064) (lf 14522126453772) (lf 50684064) (lf 50684064)) (node (lf 33481411273) (lf 7330050516997132) (lf 33481411273) (lf 33481411273))) (node (node (lf 71179) (lf 6063276210278416) (lf 71179) (lf 71179)) (node (lf 15965644998792) (lf 7261747114709032) (lf 15965644998792) (lf 15965644998792)) (node (lf 31864494789) (lf 29975199786) (lf 31864494789) (lf 31864494789)) (node (lf 32943483573) (lf 31718407204) (lf 32943483573) (lf 32943483573))) (node (node (lf 9575653213215752) (lf 6133646028722200) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8468057615) (lf 17066903497774) (lf 8468057615) (lf 8468057615)) (node (lf 7755433910044820) (lf 16385210637354) (lf 7755433910044820) (lf 7755433910044820)) (lf 215325)) (node (node (lf 9857679021583380) (lf 11980286482460) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 14969381) (lf 14595959859276) (lf 14969381) (lf 14969381)) (node (lf 130783) (lf 7328538151626760) (lf 130783) (lf 130783)) (lf 207763))) (node (node (node (lf 18106885) (lf 26893960776) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 17067436176414) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 7473132551373956) (lf 31733913612) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65920747) (lf 8384070127462414) (lf 65920747) (lf 65920747))) (node (node (lf 10346570253) (lf 13217531190288) (lf 10346570253) (lf 10346570253)) (node (lf 6556273527833738) (lf 6556273498151980) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 6020685853485732878) (lf 15346766466084) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64868023) (lf 16248978591782) (lf 64868023) (lf 64868023))) (node (node (lf 28097979021) (lf 7259958260816920) (lf 28097979021) (lf 28097979021)) (node (lf 16378903745702) (lf 34156403758) (lf 16378903745702) (lf 16378903745702)) (node (lf 126675) (lf 32807673904) (lf 126675) (lf 126675)) (lf 197931)) (node (node (lf 49100427) (lf 30110407708) (lf 49100427) (lf 49100427)) (node (lf 8470160935) (lf 34150125640) (lf 8470160935) (lf 8470160935)) (node (lf 124645) (lf 7330049980126216) (lf 124645) (lf 124645)) (lf 13423421184016))) (node (node (node (lf 39654023) (lf 33339573836) (lf 39654023) (lf 39654023)) (node (lf 6587436581) (lf 6133923054114856) (lf 6587436581) (lf 6587436581)) (node (lf 5912387943877872648) (lf 28357193742) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 34288293583) (lf 11702191543316) (lf 34288293583) (lf 34288293583))) (node (node (lf 73231) (lf 30115176464) (lf 73231) (lf 73231)) (node (lf 23801976485) (lf 15417635531820) (lf 23801976485) (lf 23801976485)) (node (lf 21274129) (lf 15347303863334) (lf 21274129) (lf 21274129)) (node (lf 17557085609182) (lf 32795815986) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 4973805503337735172) (lf 33336406040) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25950510737) (lf 17069320998964) (lf 25950510737) (lf 25950510737)) (node (lf 59093705) (lf 64071224) (lf 59093705) (lf 59093705)) (lf 198973)) (node (node (lf 21650813585) (lf 30113559580) (lf 21650813585) (lf 21650813585)) (node (lf 21448140804120) (lf 15343537888264) (lf 21448140804120) (lf 21448140804120)) (node (lf 27576869) (lf 8388192490790920) (lf 27576869) (lf 27576869)) (lf 14044985595928))) (node (node (node (lf 22720877191) (lf 15413601644560) (lf 22720877191) (lf 22720877191)) (node (lf 7663276553) (lf 7260372725164072) (lf 7663276553) (lf 7663276553)) (node (lf 104011) (lf 15348104454164) (lf 104011) (lf 104011)) (node (lf 53841) (lf 8174203796737060) (lf 53841) (lf 53841))) (node (node (lf 27829026447) (lf 34156388368) (lf 27829026447) (lf 27829026447)) (node (lf 6589011495) (lf 17069855774764) (lf 6589011495) (lf 6589011495)) (node (lf 15421268400272) (lf 16385209588774) (lf 15421268400272) (lf 15421268400272)) (lf 203021)) (node (node (lf 14430743) (lf 14589757504540) (lf 14430743) (lf 14430743)) (node (lf 32662973107) (lf 34150116406) (lf 32662973107) (lf 32662973107)) (node (lf 114331) (lf 16386432490600) (lf 114331) (lf 114331)) (lf 216393)) (node (node (lf 18979) (lf 33341614108) (lf 18979) (lf 18979)) (node (lf 15489565) (lf 14311926571016) (lf 15489565) (lf 15489565)) (node (lf 62771943) (lf 8172963624921100) (lf 62771943) (lf 62771943)) (lf 27700010012))))) (node (node (node (node (node (lf 5639) (lf 13423424854046) (lf 5639) (lf 5639)) (node (lf 85667) (lf 6133646834028574) (lf 85667) (lf 85667)) (node (lf 23069) (lf 15972884860936) (lf 23069) (lf 23069)) (node (lf 62770887) (lf 11288799365132) (lf 62770887) (lf 62770887))) (node (node (lf 22720877189) (lf 11976528377872) (lf 22720877189) (lf 22720877189)) (node (lf 22726658697) (lf 7471616398224424) (lf 22726658697) (lf 22726658697)) (node (lf 8247326714725514) (lf 14527765717012) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 64349875) (lf 8174478674646052) (lf 64349875) (lf 64349875))) (node (node (lf 7259959083474566) (lf 14039194286104) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6589009423) (lf 17070929520684) (lf 6589009423) (lf 6589009423)) (node (lf 108227) (lf 29975146538) (lf 108227) (lf 108227)) (lf 216337)) (node (node (lf 48050839) (lf 12392068042780) (lf 48050839) (lf 48050839)) (node (lf 6556824359486610) (lf 30115198010) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 104091) (lf 64084191) (lf 104091) (lf 104091)) (lf 215375))) (node (node (node (lf 99987) (lf 26222880820) (lf 99987) (lf 99987)) (node (lf 30783396517) (lf 17065825557534) (lf 30783396517) (lf 30783396517)) (node (lf 102083) (lf 15348102357004) (lf 102083) (lf 102083)) (node (lf 17073763371176) (lf 7330462833860620) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 40704651) (lf 7470651104317456) (lf 40704651) (lf 40704651)) (node (lf 5372024291182269986) (lf 17069854726184) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31867640461) (lf 58540094) (lf 31867640461) (lf 31867640461)) (node (lf 16868812368052) (lf 12116922753062) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 28089589389) (lf 7259545943953432) (lf 28089589389) (lf 28089589389)) (node (lf 23802500775) (lf 17479757231150) (lf 23802500775) (lf 23802500775)) (node (lf 45591) (lf 28366109744) (lf 45591) (lf 45591)) (lf 217375)) (node (node (lf 14864921996436) (lf 13766999693340) (lf 14864921996436) (lf 14864921996436)) (node (lf 32930883237) (lf 34145402958) (lf 32930883237) (lf 32930883237)) (node (lf 7931769028452512) (lf 5851894024521736) (lf 7931769028452512) (lf 7931769028452512)) (lf 218023))) (node (node (node (lf 39131781) (lf 28504573524) (lf 39131781) (lf 39131781)) (node (lf 24606232199) (lf 7472852006637598) (lf 24606232199) (lf 24606232199)) (node (lf 54366919) (lf 28361956366) (lf 54366919) (lf 54366919)) (node (lf 8812479994762410) (lf 31712636942) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23257750155) (lf 6556682056919056) (lf 23257750155) (lf 23257750155)) (node (lf 88621) (lf 15416561785900) (lf 88621) (lf 88621)) (node (lf 32132402831) (lf 29973573668) (lf 32132402831) (lf 32132402831)) (node (lf 33484826840) (lf 31719977002) (lf 33484826840) (lf 33484826840))) (node (node (lf 7330463521249416) (lf 17066629294104) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 6589010449) (lf 7049680418534452) (lf 6589010449) (lf 6589010449)) (node (lf 126663) (lf 16383602121778) (lf 126663) (lf 126663)) (lf 198961)) (node (node (lf 81439) (lf 33333209116) (lf 81439) (lf 81439)) (node (lf 33065624742) (lf 17483254769740) (lf 33065624742) (lf 33065624742)) (node (lf 118467) (lf 14311925772296) (lf 118467) (lf 118467)) (lf 14590444349456))) (node (node (node (lf 52240007) (lf 30120429140) (lf 52240007) (lf 52240007)) (node (lf 6587436553) (lf 17065559742504) (lf 6587436553) (lf 6587436553)) (node (lf 28104297097) (lf 15971275821070) (lf 28104297097) (lf 28104297097)) (node (lf 17486886587598) (lf 16386949700628) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 23526186635) (lf 7472850127589392) (lf 23526186635) (lf 23526186635)) (node (lf 31855040141) (lf 7260785578898476) (lf 31855040141) (lf 31855040141)) (node (lf 28105874121) (lf 29974097958) (lf 28105874121) (lf 28105874121)) (node (lf 199555) (lf 32005741630) (lf 199555) (lf 199555))) (node (node (lf 24333593221) (lf 7473126079240216) (lf 24333593221) (lf 24333593221)) (node (lf 13217941772456) (lf 13219151770678) (lf 13217941772456) (lf 13217941772456)) (node (lf 65385113) (lf 32002333758) (lf 65385113) (lf 65385113)) (lf 201023)) (node (node (lf 30249665183) (lf 58818588) (lf 30249665183) (lf 30249665183)) (node (lf 8471209515) (lf 14522125405192) (lf 8471209515) (lf 8471209515)) (node (lf 61196965) (lf 11014211902476) (lf 61196965) (lf 61196965)) (lf 22591328284)))) (node (node (node (node (lf 71301) (lf 33337195550) (lf 71301) (lf 71301)) (node (lf 13569905189) (lf 15415752806430) (lf 13569905189) (lf 13569905189)) (node (lf 8471207455) (lf 32804507656) (lf 8471207455) (lf 8471207455)) (node (lf 8671741968485542) (lf 16239844935692) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022140041) (lf 33323759632) (lf 27022140041) (lf 27022140041)) (node (lf 31317118601) (lf 15418171356200) (lf 31317118601) (lf 31317118601)) (node (lf 22825623917636) (lf 16383594257428) (lf 22825623917636) (lf 22825623917636)) (node (lf 8813030826419378) (lf 8174890991509540) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6581132813) (lf 34131163160) (lf 6581132813) (lf 6581132813)) (node (lf 14911036943) (lf 34156402732) (lf 14911036943) (lf 14911036943)) (node (lf 23376455574596) (lf 14527771484202) (lf 23376455574596) (lf 23376455574596)) (lf 206101)) (node (node (lf 48053911) (lf 13766462820380) (lf 48053911) (lf 48053911)) (node (lf 8527424342803602) (lf 17070933190714) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 59095757) (lf 16236622649352) (lf 59095757) (lf 59095757)) (lf 212309))) (node (node (node (lf 5509637) (lf 14182433463354) (lf 5509637) (lf 5509637)) (node (lf 8034428933981316) (lf 7260371382986782) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5840188786643076100) (lf 28356672524) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120427) (lf 31712115724) (lf 120427) (lf 120427))) (node (node (lf 53288587) (lf 6133919832889360) (lf 53288587) (lf 53288587)) (node (lf 25144679083) (lf 17482440023080) (lf 25144679083) (lf 25144679083)) (node (lf 8318658068976780) (lf 31193907304) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 66974455) (lf 15965226037286) (lf 66974455) (lf 66974455))) (node (node (lf 23798817423) (lf 6133920906631192) (lf 23798817423) (lf 23798817423)) (node (lf 32124526247) (lf 7473129032030254) (lf 32124526247) (lf 32124526247)) (node (lf 6165082517612825622) (lf 15352406777904) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 202021)) (node (node (lf 8141339) (lf 30109882396) (lf 8141339) (lf 8141339)) (node (lf 32796664996) (lf 66699456) (lf 32796664996) (lf 32796664996)) (node (lf 52837) (lf 8174062599686152) (lf 52837) (lf 52837)) (lf 201607))) (node (node (node (lf 51718789) (lf 66683043) (lf 51718789) (lf 51718789)) (node (lf 31052353159) (lf 17070120541214) (lf 31052353159) (lf 31052353159)) (node (lf 54365831) (lf 14522126978062) (lf 54365831) (lf 54365831)) (node (lf 31871060140) (lf 16248972300302) (lf 31871060140) (lf 31871060140))) (node (node (lf 27560057477) (lf 17479212493840) (lf 27560057477) (lf 27560057477)) (node (lf 11818533) (lf 13218343839788) (lf 11818533) (lf 11818533)) (node (lf 8389164252630158) (lf 15971281588260) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66975475) (lf 16386955467818) (lf 66975475) (lf 66975475))) (node (node (lf 47000211) (lf 13219143906328) (lf 47000211) (lf 47000211)) (node (lf 12866065) (lf 15418174501940) (lf 12866065) (lf 12866065)) (node (lf 23374409) (lf 28374507576) (lf 23374409) (lf 23374409)) (lf 199987)) (node (node (lf 10069198377856014) (lf 14043220831260) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 7664855593) (lf 34150128718) (lf 7664855593) (lf 7664855593)) (node (lf 120483) (lf 32784805896) (lf 120483) (lf 120483)) (lf 26212317208))) (node (node (node (lf 70153) (lf 65126595) (lf 70153) (lf 70153)) (node (lf 14103629321) (lf 6556272961281064) (lf 14103629321) (lf 14103629321)) (node (lf 31327621769) (lf 16383592684558) (lf 31327621769) (lf 31327621769)) (node (lf 17486885526702) (lf 31721603120) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 27829019279) (lf 17069848434704) (lf 27829019279) (lf 27829019279)) (node (lf 31855037069) (lf 17479756706860) (lf 31855037069) (lf 31855037069)) (node (lf 30253883025) (lf 14527770435622) (lf 30253883025) (lf 30253883025)) (node (lf 207763) (lf 32811110504) (lf 207763) (lf 207763))) (node (node (lf 12389946041476) (lf 17483241138200) (lf 12389946041476) (lf 12389946041476)) (node (lf 13217941246096) (lf 17067442467894) (lf 13217941246096) (lf 13217941246096)) (node (lf 23789576950810) (lf 31733942340) (lf 23789576950810) (lf 23789576950810)) (lf 198981)) (node (node (lf 30249665169) (lf 34143768604) (lf 30249665169) (lf 30249665169)) (node (lf 33603544234) (lf 14523467587592) (lf 33603544234) (lf 33603544234)) (node (lf 64342725) (lf 6272595201104908) (lf 64342725) (lf 64342725)) (lf 24201947164)))) (node (node (node (node (lf 71303) (lf 14179340426284) (lf 71303) (lf 71303)) (node (lf 5263726380768838660) (lf 6345027946043422) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50684064) (lf 28361955340) (lf 50684064) (lf 50684064)) (node (lf 33481412297) (lf 6204150601765900) (lf 33481412297) (lf 33481412297))) (node (node (lf 7048438653193348) (lf 13215383698448) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 12117354301576) (lf 30115188776) (lf 12117354301576) (lf 12117354301576)) (node (lf 28105348805) (lf 28363538470) (lf 28105348805) (lf 28105348805)) (node (lf 33484557013) (lf 15964957601828) (lf 33484557013) (lf 33484557013))) (node (node (lf 10876099081) (lf 7258858749180952) (lf 10876099081) (lf 10876099081)) (node (lf 8468059663) (lf 17478951921710) (lf 8468059663) (lf 8468059663)) (node (lf 32941386389) (lf 31730783274) (lf 32941386389) (lf 32941386389)) (lf 220441)) (node (node (lf 3361483273) (lf 30108831772) (lf 3361483273) (lf 3361483273)) (node (lf 7664330261) (lf 14595422988360) (lf 7664330261) (lf 7664330261)) (node (lf 48671) (lf 16236891085832) (lf 48671) (lf 48671)) (lf 214359))) (node (node (node (lf 9705989) (lf 30115984442) (lf 9705989) (lf 9705989)) (node (lf 5298136284355380230) (lf 17479216163870) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 28642216581) (lf 15971275296780) (lf 28642216581) (lf 28642216581)) (node (lf 65919723) (lf 16386947603468) (lf 65919723) (lf 65919723))) (node (node (lf 72205) (lf 17065553451024) (lf 72205) (lf 72205)) (node (lf 31590275755) (lf 34156400680) (lf 31590275755) (lf 31590275755)) (node (lf 14918915655) (lf 64071328) (lf 14918915655) (lf 14918915655)) (node (lf 64874167) (lf 32792673318) (lf 64874167) (lf 64874167))) (node (node (lf 28089588361) (lf 15416288106520) (lf 28089588361) (lf 28089588361)) (node (lf 32123999887) (lf 17483246905390) (lf 32123999887) (lf 32123999887)) (node (lf 126681) (lf 16383601597488) (lf 126681) (lf 126681)) (lf 200999)) (node (node (lf 41760395) (lf 25815440412) (lf 41760395) (lf 41760395)) (node (lf 8470687283) (lf 15420595673160) (lf 8470687283) (lf 8470687283)) (node (lf 58983) (lf 7329775102217224) (lf 58983) (lf 58983)) (lf 13420736819216))) (node (node (node (lf 10228231) (lf 34143831624) (lf 10228231) (lf 10228231)) (node (lf 8104935117636742) (lf 33344797726) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112033289) (lf 14523469160462) (lf 14112033289) (lf 14112033289)) (node (lf 31869474988) (lf 11289873106964) (lf 31869474988) (lf 31869474988))) (node (node (lf 14041896524426) (lf 17479749366800) (lf 14041896524426) (lf 14041896524426)) (node (lf 6588484109) (lf 17478951397420) (lf 6588484109) (lf 6588484109)) (node (lf 10892384785) (lf 16383598451748) (lf 10892384785) (lf 10892384785)) (node (lf 65918651) (lf 16248981213232) (lf 65918651) (lf 65918651))) (node (node (lf 11416121877) (lf 17479751463960) (lf 11416121877) (lf 11416121877)) (node (lf 23802501777) (lf 30115194932) (lf 23802501777) (lf 23802501777)) (node (lf 56994505) (lf 61980216) (lf 56994505) (lf 56994505)) (lf 201017)) (node (node (lf 15277240431766) (lf 25818592284) (lf 15277240431766) (lf 15277240431766)) (node (lf 10981448363298840) (lf 66711776) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 8530729332999330) (lf 8387367857063944) (lf 8530729332999330) (lf 8530729332999330)) (lf 25812611096))) (node (node (node (lf 9808654857) (lf 5921439209238544) (lf 9808654857) (lf 9808654857)) (node (lf 7661177353) (lf 17478145039400) (lf 7661177353) (lf 7661177353)) (node (lf 8177644761352328) (lf 14522128550932) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29151793) (lf 6203878945082404) (lf 29151793) (lf 29151793))) (node (node (lf 23529856647) (lf 17483239041040) (lf 23529856647) (lf 23529856647)) (node (lf 16241060825228) (lf 17069318901804) (lf 16241060825228) (lf 16241060825228)) (node (lf 30253879953) (lf 31730781222) (lf 30253879953) (lf 30253879953)) (lf 206089)) (node (node (lf 14592728181380) (lf 11840967949340) (lf 14592728181380) (lf 14592728181380)) (node (lf 5516420955310679586) (lf 17482443693110) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 113307) (lf 31736309352) (lf 113307) (lf 113307)) (lf 211273)) (node (node (lf 15418974878864) (lf 14596199980060) (lf 15418974878864) (lf 15418974878864)) (node (lf 17205014647962) (lf 29966233608) (lf 17205014647962) (lf 17205014647962)) (node (lf 118375) (lf 8383657542163468) (lf 118375) (lf 118375)) (lf 50415132)))) (node (node (node (node (lf 75403) (lf 34142510126) (lf 75403) (lf 75403)) (node (lf 24337795717) (lf 17065557121054) (lf 24337795717) (lf 24337795717)) (node (lf 50684064) (lf 15346760174604) (lf 50684064) (lf 50684064)) (node (lf 33481411241) (lf 8174475453420556) (lf 33481411241) (lf 33481411241))) (node (node (lf 3938827) (lf 6133644954980368) (lf 3938827) (lf 3938827)) (node (lf 15966585310344) (lf 7472853348814888) (lf 15966585310344) (lf 15966585310344)) (node (lf 28105345677) (lf 28366159920) (lf 28105345677) (lf 28105345677)) (node (lf 17075377129684) (lf 16245756829732) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 9575653213214728) (lf 6415121007530008) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 14914706983) (lf 17479220358190) (lf 14914706983) (lf 14914706983)) (node (lf 8600134121530516) (lf 32804525098) (lf 8600134121530516) (lf 8600134121530516)) (lf 220445)) (node (node (lf 9857679021583368) (lf 12392604915740) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 14969365) (lf 33339572300) (lf 14969365) (lf 14969365)) (node (lf 114335) (lf 16237696395272) (lf 114335) (lf 114335)) (lf 201065))) (node (node (node (lf 37032581) (lf 26894762056) (lf 37032581) (lf 37032581)) (node (lf 5299825684776764422) (lf 17479753036830) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8036082504795268) (lf 16383592160268) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62772939) (lf 5992632319232014) (lf 62772939) (lf 62772939))) (node (node (lf 10346576397) (lf 15416554445840) (lf 10346576397) (lf 10346576397)) (node (lf 8245948290520738) (lf 13217538530348) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 6020685853485730830) (lf 14522669618212) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8953906156129462) (lf 16386954419238) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 23798817417) (lf 17065823984664) (lf 23798817417) (lf 23798817417)) (node (lf 8385998717799566) (lf 6556824327711796) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 108183) (lf 28366630962) (lf 108183) (lf 108183)) (lf 199979)) (node (node (lf 12803069781130) (lf 33331633180) (lf 12803069781130) (lf 12803069781130)) (node (lf 5588619561984085014) (lf 34156417096) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 117443) (lf 16240649196552) (lf 117443) (lf 117443)) (lf 13425300239376))) (node (node (node (lf 43848327) (lf 34144880204) (lf 43848327) (lf 43848327)) (node (lf 7661178405) (lf 6345029288220712) (lf 7661178405) (lf 7661178405)) (node (lf 5912387943877871624) (lf 29967806478) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 34288293551) (lf 12251945788436) (lf 34288293551) (lf 34288293551))) (node (node (lf 6316368399) (lf 33336401936) (lf 6316368399) (lf 6316368399)) (node (lf 23801976461) (lf 17066902973484) (lf 23801976461) (lf 23801976461)) (node (lf 21273161) (lf 14523475451942) (lf 21273161) (lf 21273161)) (node (lf 34291182814) (lf 31722077234) (lf 34291182814) (lf 34291182814))) (node (node (lf 4974933053048890372) (lf 34141712408) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25950509737) (lf 7473129837336628) (lf 25950509737) (lf 25950509737)) (node (lf 65389273) (lf 31197024318) (lf 65389273) (lf 65389273)) (lf 203069)) (node (node (lf 25946308249) (lf 33334785052) (lf 25946308249) (lf 25946308249)) (node (lf 95803) (lf 14519709476872) (lf 95803) (lf 95803)) (node (lf 26511909) (lf 16795505303560) (lf 26511909) (lf 26511909)) (lf 14590446446616))) (node (node (node (lf 27015844487) (lf 17062869086224) (lf 27015844487) (lf 27015844487)) (node (lf 14107828777) (lf 17066633488424) (lf 14107828777) (lf 14107828777)) (node (lf 20748875) (lf 14523739169812) (lf 20748875) (lf 20748875)) (node (lf 53809) (lf 16240119663652) (lf 53809) (lf 53809))) (node (node (lf 6132957785691270) (lf 11565283686424) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8468586027) (lf 17482172635180) (lf 8468586027) (lf 8468586027)) (node (lf 15421268398224) (lf 14523476500522) (lf 15421268398224) (lf 15421268398224)) (lf 206093)) (node (node (lf 14433815) (lf 33327430684) (lf 14433815) (lf 14433815)) (node (lf 25146254995) (lf 34156407862) (lf 25146254995) (lf 25146254995)) (node (lf 108235) (lf 32810051176) (lf 108235) (lf 108235)) (lf 211277)) (node (node (lf 20003) (lf 34146920476) (lf 20003) (lf 20003)) (node (lf 30253) (lf 14527762571272) (lf 30253) (lf 30253)) (node (lf 64869095) (lf 14315162738700) (lf 64869095) (lf 64869095)) (lf 58820124))))) (node (node (node (node (node (lf 9735) (lf 13425303909406) (lf 9735) (lf 9735)) (node (lf 87715) (lf 6344753068134430) (lf 87715) (lf 87715)) (node (lf 21723152930844) (lf 31730765832) (lf 21723152930844) (lf 21723152930844)) (node (lf 62770855) (lf 11288800937996) (lf 62770855) (lf 62770855))) (node (node (lf 22722974341) (lf 12801165244432) (lf 22722974341) (lf 22722974341)) (node (lf 31317118629) (lf 17066901924904) (lf 31317118629) (lf 31317118629)) (node (lf 105037) (lf 15971277393940) (lf 105037) (lf 105037)) (node (lf 65924851) (lf 16240656536612) (lf 65924851) (lf 65924851))) (node (node (lf 7259959083209862) (lf 14588952197144) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14911036967) (lf 17483246381100) (lf 14911036967) (lf 14911036967)) (node (lf 124627) (lf 28364536874) (lf 124627) (lf 124627)) (lf 220433)) (node (node (lf 41758355) (lf 12529507520540) (lf 41758355) (lf 41758355)) (node (lf 8527424343074466) (lf 33336423482) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 128667) (lf 5216926054750216) (lf 128667) (lf 128667)) (lf 216399))) (node (node (node (lf 6836920372497540) (lf 34142514230) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6345029317903492) (lf 17478142417950) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 104131) (lf 14523737072652) (lf 104131) (lf 104131)) (node (lf 16042568028328) (lf 16241455554572) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 44898955) (lf 15415749136400) (lf 44898955) (lf 44898955)) (node (lf 5372023466279846922) (lf 17482171586600) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8318658068976836) (lf 28371402820) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17075373451444) (lf 8174891259944998) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 21647138441) (lf 7470652178059288) (lf 21647138441) (lf 21647138441)) (node (lf 23802500751) (lf 14182027664430) (lf 23802500751) (lf 23802500751)) (node (lf 42567) (lf 29976722480) (lf 42567) (lf 42567)) (lf 220447)) (node (node (lf 14863981684872) (lf 14041878648860) (lf 14863981684872) (lf 14863981684872)) (node (lf 32930883221) (lf 33341669460) (lf 32930883221) (lf 32930883221)) (node (lf 15491736383648) (lf 5992631513925640) (lf 15491736383648) (lf 15491736383648)) (lf 203659))) (node (node (node (lf 43326085) (lf 28505374804) (lf 43326085) (lf 43326085)) (node (lf 31052354215) (lf 17069315231774) (lf 31052354215) (lf 31052354215)) (node (lf 60658375) (lf 29972569102) (lf 60658375) (lf 60658375)) (node (lf 31871310509) (lf 16374323248142) (lf 31871310509) (lf 31871310509))) (node (node (lf 27560057483) (lf 13218336499728) (lf 27560057483) (lf 27560057483)) (node (lf 6588487205) (lf 17065829227564) (lf 6588487205) (lf 6588487205)) (node (lf 8389164252632262) (lf 28362964004) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17144231350488) (lf 31719980074) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 13380115) (lf 17478946154520) (lf 13380115) (lf 13380115)) (node (lf 12869161) (lf 7190417907938356) (lf 12869161) (lf 12869161)) (node (lf 102039) (lf 55344184) (lf 102039) (lf 102039)) (lf 201009)) (node (node (lf 10069194215795726) (lf 34138515484) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 33065624726) (lf 34150127692) (lf 33065624726) (lf 33065624726)) (node (lf 118435) (lf 15961199505416) (lf 118435) (lf 118435)) (lf 14594739316752))) (node (node (node (lf 43855495) (lf 30120445524) (lf 43855495) (lf 43855495)) (node (lf 14105727527) (lf 17477876602920) (lf 14105727527) (lf 14105727527)) (node (lf 31329718981) (lf 15972886433806) (lf 31329718981) (lf 31329718981)) (node (lf 17486886587566) (lf 32811067412) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 23526186631) (lf 17069311561744) (lf 23526186631) (lf 23526186631)) (node (lf 23801973389) (lf 7471891813004332) (lf 23801973389) (lf 23801973389)) (node (lf 30253883085) (lf 28363488294) (lf 30253883085) (lf 30253883085)) (node (lf 201607) (lf 16245765218372) (lf 201607) (lf 201607))) (node (node (lf 28628560517) (lf 17069850531864) (lf 28628560517) (lf 28628560517)) (node (lf 12186746441872) (lf 7190418176373814) (lf 12186746441872) (lf 12186746441872)) (node (lf 42571) (lf 64071230) (lf 42571) (lf 42571)) (lf 203071)) (node (node (lf 25946305169) (lf 65110044) (lf 25946305169) (lf 25946305169)) (node (lf 25145726619) (lf 15346759126024) (lf 25145726619) (lf 25145726619)) (node (lf 64346853) (lf 5780013988191244) (lf 64346853) (lf 64346853)) (lf 26216517660)))) (node (node (node (node (lf 75397) (lf 34142501918) (lf 75397) (lf 75397)) (node (lf 5262036981152760836) (lf 17065020248094) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8470158879) (lf 15343538936844) (lf 8470158879) (lf 8470158879)) (node (lf 119401) (lf 8385169370662924) (lf 119401) (lf 119401))) (node (node (lf 27022144137) (lf 34129066000) (lf 27022144137) (lf 27022144137)) (node (lf 23800924809) (lf 17067438797864) (lf 23800924809) (lf 23800924809)) (node (lf 11686719445829644) (lf 32804513812) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 33484564181) (lf 16241461846052) (lf 33484564181) (lf 33484564181))) (node (node (lf 6581132809) (lf 5921852599843864) (lf 6581132809) (lf 6581132809)) (node (lf 8468059687) (lf 6415948594047022) (lf 8468059687) (lf 8468059687)) (node (lf 11968745254193172) (lf 15352405205034) (lf 11968745254193172) (lf 11968745254193172)) (lf 211225)) (node (node (lf 48049799) (lf 14041341775900) (lf 48049799) (lf 48049799)) (node (lf 92725) (lf 17483250051130) (lf 92725) (lf 92725)) (node (lf 58043085) (lf 8383519566338056) (lf 58043085) (lf 58043085)) (lf 214357))) (node (node (node (lf 9703941) (lf 14593536337978) (lf 9703941) (lf 9703941)) (node (lf 8034429470852228) (lf 17478947727390) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5840189336398889988) (lf 29967285260) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29152811) (lf 16244139919372) (lf 29152811) (lf 29152811))) (node (node (lf 44906123) (lf 6345026066995216) (lf 44906123) (lf 44906123)) (node (lf 23533541003) (lf 17070928472104) (lf 23533541003) (lf 23533541003)) (node (lf 8318657665534092) (lf 61974176) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 65400551) (lf 31718928422) (lf 65400551) (lf 65400551))) (node (node (lf 28097979023) (lf 6345027140737048) (lf 28097979023) (lf 28097979023)) (node (lf 32124526223) (lf 17070124735534) (lf 32124526223) (lf 32124526223)) (node (lf 111315) (lf 15972895346736) (lf 111315) (lf 111315)) (lf 204069)) (node (node (lf 15481371) (lf 33331107868) (lf 15481371) (lf 15481371)) (node (lf 32796664980) (lf 66711744) (lf 32796664980) (lf 32796664980)) (node (lf 54885) (lf 16239843887112) (lf 54885) (lf 54885)) (lf 213919))) (node (node (node (lf 51726981) (lf 66684608) (lf 51726981) (lf 51726981)) (node (lf 6415535501558918) (lf 17482437401630) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8106588688450694) (lf 15346760698894) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16317982808236) (lf 16386948127758) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 11839114384516) (lf 13219141809168) (lf 11839114384516) (lf 11839114384516)) (node (lf 6051088909) (lf 7049267027929132) (lf 6051088909) (lf 6051088909)) (node (lf 8389164117101710) (lf 15972892200996) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66975467) (lf 32811078698) (lf 66975467) (lf 66975467))) (node (node (lf 47003283) (lf 7049676660438040) (lf 47003283) (lf 47003283)) (node (lf 10699422554935312) (lf 17067441943604) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 23374361) (lf 31193878584) (lf 23374361) (lf 23374361)) (lf 202035)) (node (node (lf 5155429569463331854) (lf 30112508956) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664855577) (lf 33344825428) (lf 7664855577) (lf 7664855577)) (node (lf 124611) (lf 14311925775368) (lf 124611) (lf 124611)) (lf 11841667356696))) (node (node (node (lf 5509489161) (lf 66699459) (lf 5509489161) (lf 5509489161)) (node (lf 7663276581) (lf 13217537481768) (lf 7663276581) (lf 7663276581)) (node (lf 8177645701663940) (lf 16385203297294) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8953285932850350) (lf 61947960) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 23529856651) (lf 17070116871184) (lf 23529856651) (lf 23529856651)) (node (lf 12117892221068) (lf 33336416300) (lf 12117892221068) (lf 12117892221068)) (node (lf 30253882057) (lf 15352404156454) (lf 30253882057) (lf 30253882057)) (node (lf 222127) (lf 32811636846) (lf 222127) (lf 222127))) (node (node (lf 14588969297028) (lf 34150101016) (lf 14588969297028) (lf 14588969297028)) (node (lf 91699) (lf 17479759328310) (lf 91699) (lf 91699)) (node (lf 113363) (lf 31730802768) (lf 113363) (lf 113363)) (lf 200005)) (node (node (lf 13215790084240) (lf 14595931543580) (lf 13215790084240) (lf 13215790084240)) (node (lf 33603544218) (lf 15348101308424) (lf 33603544218) (lf 33603544218)) (node (lf 64342693) (lf 9776972438540) (lf 64342693) (lf 64342693)) (lf 26219669532)))) (node (node (node (node (lf 75399) (lf 14182429793324) (lf 75399) (lf 75399)) (node (lf 5263726381305709572) (lf 6556134180149278) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 98992) (lf 29972568076) (lf 98992) (lf 98992)) (node (lf 33481412265) (lf 11701116228620) (lf 33481412265) (lf 33481412265))) (node (node (lf 7048439728771718) (lf 17063674395664) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 15966585310372) (lf 33336414248) (lf 15966585310372) (lf 15966585310372)) (node (lf 28105348749) (lf 29974151206) (lf 28105348749) (lf 28105348749)) (node (lf 33484556981) (lf 31718404132) (lf 33484556981) (lf 33484556981))) (node (node (lf 10884489737) (lf 17063676492824) (lf 10884489737) (lf 10884489737)) (node (lf 14914706987) (lf 6556823522405422) (lf 14914706987) (lf 14914706987)) (node (lf 32939281045) (lf 31733929002) (lf 32939281045) (lf 32939281045)) (lf 211229)) (node (node (lf 7656974857) (lf 33330057244) (lf 7656974857) (lf 7656974857)) (node (lf 13919781) (lf 33338523720) (lf 13919781) (lf 13919781)) (node (lf 115423) (lf 16786646899720) (lf 115423) (lf 115423)) (lf 210267))) (node (node (node (lf 18094597) (lf 33337209914) (lf 18094597) (lf 18094597)) (node (lf 5299825684777029154) (lf 13219145479198) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 30789700229) (lf 15972885909516) (lf 30789700229) (lf 30789700229)) (node (lf 62248651) (lf 32811063308) (lf 62248651) (lf 62248651))) (node (node (lf 6047408653) (lf 17477870311440) (lf 6047408653) (lf 6047408653)) (node (lf 31590276779) (lf 6345167264046124) (lf 31590276779) (lf 31590276779)) (node (lf 6020685853485732934) (lf 64077472) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66973415) (lf 8387371883595814) (lf 66973415) (lf 66973415))) (node (node (lf 23798817421) (lf 17065555548184) (lf 23798817421) (lf 23798817421)) (node (lf 32123997839) (lf 33344805934) (lf 32123997839) (lf 32123997839)) (node (lf 111255) (lf 16385212210224) (lf 111255) (lf 111255)) (lf 202023)) (node (node (lf 49102491) (lf 14179586563100) (lf 49102491) (lf 49102491)) (node (lf 7664854567) (lf 17070936860744) (lf 7664854567) (lf 7664854567)) (node (lf 118501) (lf 8174200038640648) (lf 118501) (lf 118501)) (lf 26210220048))) (node (node (node (lf 10231303) (lf 14595952257100) (lf 10231303) (lf 10231303)) (node (lf 8104935922943110) (lf 34150104094) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 14114132489) (lf 15348102881294) (lf 14114132489) (lf 14114132489)) (node (lf 122479) (lf 8385170444404756) (lf 122479) (lf 122479))) (node (node (lf 14041895736452) (lf 13769702936592) (lf 14041895736452) (lf 14041895736452)) (node (lf 12868109) (lf 6556823253969964) (lf 12868109) (lf 12868109)) (node (lf 21274185) (lf 16385209064484) (lf 21274185) (lf 21274185)) (node (lf 17488499299514) (lf 16386957040688) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 11422413333) (lf 13769705033752) (lf 11422413333) (lf 11422413333)) (node (lf 25950510761) (lf 33336420404) (lf 25950510761) (lf 25950510761)) (node (lf 65385173) (lf 31999188024) (lf 65385173) (lf 65385173)) (lf 205113)) (node (node (lf 15277240431758) (lf 14043757704220) (lf 15277240431758) (lf 15277240431758)) (node (lf 21448141334568) (lf 14518635730952) (lf 21448141334568) (lf 21448141334568)) (node (lf 117349) (lf 8177086256685064) (lf 117349) (lf 117349)) (lf 26222866456))) (node (node (node (lf 4758337232222555140) (lf 7188076613873680) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14107824677) (lf 13218342791208) (lf 14107824677) (lf 14107824677)) (node (lf 8177645701663880) (lf 14522665423892) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 56913) (lf 11429459545124) (lf 56913) (lf 56913))) (node (node (lf 27824823943) (lf 33344790544) (lf 27824823943) (lf 27824823943)) (node (lf 16241464264844) (lf 17481635762220) (lf 16241464264844) (lf 16241464264844)) (node (lf 15421268400328) (lf 31733926950) (lf 15421268400328) (lf 15421268400328)) (lf 198925)) (node (node (lf 77335) (lf 11978407427100) (lf 77335) (lf 77335)) (node (lf 5516420680164066322) (lf 17070932142134) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 114387) (lf 31736315496) (lf 114387) (lf 114387)) (lf 213321)) (node (node (lf 7894515137982608) (lf 34145344540) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 15493661) (lf 28355623944) (lf 15493661) (lf 15493661)) (node (lf 27577895) (lf 5850795049756684) (lf 27577895) (lf 27577895)) (lf 51216412)))) (node (node (node (node (lf 83595) (lf 12806024623156) (lf 83595) (lf 83595)) (node (lf 30783394469) (lf 17477873981470) (lf 30783394469) (lf 30783394469)) (node (lf 50684064) (lf 14522663326732) (lf 50684064) (lf 50684064)) (node (lf 31332864681) (lf 16240650245132) (lf 31332864681) (lf 31332864681))) (node (node (lf 11278859) (lf 6344751189086224) (lf 11278859) (lf 11278859)) (node (lf 15966585309320) (lf 17069317853224) (lf 15966585309320) (lf 15966585309320)) (node (lf 31864494733) (lf 29976772656) (lf 31864494733) (lf 31864494733)) (node (lf 17075377129652) (lf 8388196248887332) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 19499129481) (lf 6555858496933912) (lf 19499129481) (lf 19499129481)) (node (lf 14910508559) (lf 13219149673518) (lf 14910508559) (lf 14910508559)) (node (lf 8599858840176788) (lf 14523746509872) (lf 8599858840176788) (lf 8599858840176788)) (lf 210207)) (node (node (lf 21649239701) (lf 12530044393500) (lf 21649239701) (lf 21649239701)) (node (lf 7664323093) (lf 34144878668) (lf 7664323093) (lf 7664323093)) (node (lf 30257029793) (lf 8384069322156040) (lf 30257029793) (lf 30257029793)) (lf 207209))) (node (node (node (lf 39129733) (lf 27430831692) (lf 39129733) (lf 39129733)) (node (lf 24607806119) (lf 14182023470110) (lf 24607806119) (lf 24607806119)) (node (lf 8036632260609156) (lf 16385202773004) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62772907) (lf 16239845459982) (lf 62772907) (lf 62772907))) (node (node (lf 4829408839209325572) (lf 17065821887504) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8245123388097674) (lf 7048854711065644) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 32132931271) (lf 15347303339044) (lf 32132931271) (lf 32132931271)) (node (lf 33485089513) (lf 8174891796815914) (lf 33485089513) (lf 33485089513))) (node (node (lf 28093784713) (lf 17478140845080) (lf 28093784713) (lf 28093784713)) (node (lf 16378903745678) (lf 7260511774731316) (lf 16378903745678) (lf 16378903745678)) (node (lf 114375) (lf 28366634034) (lf 114375) (lf 114375)) (lf 203051)) (node (node (lf 7616021) (lf 34136939548) (lf 7616021) (lf 7616021)) (node (lf 24608853655) (lf 7473270497516620) (lf 24608853655) (lf 24608853655)) (node (lf 117411) (lf 7330462296989704) (lf 117411) (lf 117411)) (lf 25812606992))) (node (node (node (lf 52236935) (lf 14596220692558) (lf 52236935) (lf 52236935)) (node (lf 5513169417) (lf 6415398032922664) (lf 5513169417) (lf 5513169417)) (node (lf 31325523653) (lf 28357196814) (lf 31325523653) (lf 31325523653)) (node (lf 34288291535) (lf 16791481902100) (lf 34288291535) (lf 34288291535))) (node (node (lf 10611335695) (lf 34141708304) (lf 10611335695) (lf 10611335695)) (node (lf 31856089771) (lf 17479219833900) (lf 31856089771) (lf 31856089771)) (node (lf 10891858449) (lf 15348109172774) (lf 10891858449) (lf 10891858449)) (node (lf 34291178718) (lf 61897784) (lf 34291178718) (lf 34291178718))) (node (node (lf 24333593235) (lf 7472851201331224) (lf 24333593235) (lf 24333593235)) (node (lf 23801975441) (lf 33344809012) (lf 23801975441) (lf 23801975441)) (node (lf 59093657) (lf 61974078) (lf 59093657) (lf 59093657)) (lf 205117)) (node (node (lf 30241275545) (lf 34140091420) (lf 30241275545) (lf 30241275545)) (node (lf 16545331) (lf 28361953288) (lf 16545331) (lf 16545331)) (node (lf 62247653) (lf 16248970727432) (lf 62247653) (lf 62247653)) (lf 33337192472))) (node (node (node (lf 22722974343) (lf 17475185946640) (lf 22722974343) (lf 22722974343)) (node (lf 14105727497) (lf 17478950348840) (lf 14105727497) (lf 14105727497)) (node (lf 54368971) (lf 28358766612) (lf 54368971) (lf 54368971)) (node (lf 27566641) (lf 6204153822991396) (lf 27566641) (lf 27566641))) (node (node (lf 7258857692533894) (lf 11840162641944) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6589011471) (lf 15420856769580) (lf 6589011471) (lf 6589011471)) (node (lf 15421267873936) (lf 15348110221354) (lf 15421267873936) (lf 15421267873936)) (lf 211217)) (node (node (lf 40185491) (lf 34132737052) (lf 40185491) (lf 40185491)) (node (lf 32664021683) (lf 13769713946682) (lf 32664021683) (lf 32664021683)) (node (lf 128723) (lf 32005793390) (lf 128723) (lf 128723)) (lf 212301)) (node (node (lf 22051) (lf 65126428) (lf 22051) (lf 22051)) (node (lf 30237) (lf 14311929716744) (lf 30237) (lf 30237)) (node (lf 61198023) (lf 31717398540) (lf 61198023) (lf 61198023)) (lf 65111580))))) (node (node (node (node (node (lf 4650039322884967428) (lf 25812614174) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 91811) (lf 6415121812836382) (lf 91811) (lf 91811)) (node (lf 8471211567) (lf 31733911560) (lf 8471211567) (lf 8471211567)) (node (lf 64868007) (lf 7329638200133644) (lf 64868007) (lf 64868007))) (node (node (lf 22722978441) (lf 25807566864) (lf 22722978441) (lf 22722978441)) (node (lf 23800925833) (lf 17479218785320) (lf 23800925833) (lf 23800925833)) (node (lf 10354461197) (lf 31730771988) (lf 10354461197) (lf 10354461197)) (node (lf 64874163) (lf 8385584908751908) (lf 64874163) (lf 64874163))) (node (node (lf 74257) (lf 30104631320) (lf 74257) (lf 74257)) (node (lf 8468585999) (lf 33344804908) (lf 8468585999) (lf 8468585999)) (node (lf 108179) (lf 29975149610) (lf 108179) (lf 108179)) (lf 198933)) (node (node (lf 48049811) (lf 12804386476060) (lf 48049811) (lf 48049811)) (node (lf 8527149196461202) (lf 34141729850) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8811378329097370) (lf 5779876012365832) (lf 8811378329097370) (lf 8811378329097370)) (lf 221519))) (node (node (node (lf 68101) (lf 25818646074) (lf 68101) (lf 68101)) (node (lf 8034429471640226) (lf 6415946446563358) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 100933) (lf 28356669452) (lf 100933) (lf 100933)) (node (lf 17073763356840) (lf 31712112652) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 53287563) (lf 17065016578064) (lf 53287563) (lf 53287563)) (node (lf 5372024290913567754) (lf 15420855721000) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 7754883078391948) (lf 28374548560) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 126583) (lf 12254361707558) (lf 126583) (lf 126583))) (node (node (lf 23794622089) (lf 17065018675224) (lf 23794622089) (lf 23794622089)) (node (lf 32124526251) (lf 33336417326) (lf 32124526251) (lf 32124526251)) (node (lf 48711) (lf 14526162438192) (lf 48711) (lf 48711)) (lf 198949)) (node (node (lf 14864921996424) (lf 14179318126620) (lf 14864921996424) (lf 14864921996424)) (node (lf 32930876053) (lf 34146975828) (lf 32930876053) (lf 32930876053)) (node (lf 15491736379552) (lf 11288262494216) (lf 15491736379552) (lf 15491736379552)) (lf 215971))) (node (node (node (lf 51714693) (lf 58820288) (lf 51714693) (lf 51714693)) (node (lf 31052357287) (lf 7473126884546590) (lf 31052357287) (lf 31052357287)) (node (lf 52792967) (lf 14521858541582) (lf 52792967) (lf 52792967)) (node (lf 31869737645) (lf 8387368662370318) (lf 31869737645) (lf 31869737645))) (node (node (lf 23257750149) (lf 17478944057360) (lf 23257750149) (lf 23257750149)) (node (lf 12868139) (lf 17478146087980) (lf 12868139) (lf 12868139)) (node (lf 7825252091006094) (lf 29973576740) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33484820696) (lf 16245758402602) (lf 33484820696) (lf 33484820696))) (node (node (lf 39660179) (lf 17066897730584) (lf 39660179) (lf 39660179)) (node (lf 12869137) (lf 7260786652640308) (lf 12869137) (lf 12869137)) (node (lf 126615) (lf 58489912) (lf 126615) (lf 126615)) (lf 203057)) (node (node (lf 10069198377858070) (lf 12806265531420) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16929599868054) (lf 17070938433614) (lf 16929599868054) (lf 16929599868054)) (node (lf 124651) (lf 31711064072) (lf 124651) (lf 124651)) (lf 33337188368))) (node (node (node (lf 52252295) (lf 33341670996) (lf 52252295) (lf 52252295)) (node (lf 7661178377) (lf 6345166727175208) (lf 7661178377) (lf 7661178377)) (node (lf 31325522569) (lf 31730768910) (lf 31325522569) (lf 31325522569)) (node (lf 16455422287022) (lf 31718457380) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 23529857679) (lf 17481628422160) (lf 23529857679) (lf 23529857679)) (node (lf 31856089765) (lf 15418172404780) (lf 31856089765) (lf 31856089765)) (node (lf 30253883081) (lf 29974101030) (lf 30253883081) (lf 30253883081)) (node (lf 201987) (lf 16386962283588) (lf 201987) (lf 201987))) (node (node (lf 28635902613) (lf 17070118968344) (lf 28635902613) (lf 28635902613)) (node (lf 13217941772432) (lf 7471893155181622) (lf 13217941772432) (lf 13217941772432)) (node (lf 42523) (lf 64077374) (lf 42523) (lf 42523)) (lf 205119)) (node (node (lf 30241272465) (lf 66682908) (lf 30241272465) (lf 30241272465)) (node (lf 33737762475) (lf 14522662278152) (lf 33737762475) (lf 33737762475)) (node (lf 62245573) (lf 5850382732893196) (lf 62245573) (lf 62245573)) (lf 23128201244)))) (node (node (node (node (lf 83589) (lf 26222874664) (lf 83589) (lf 83589)) (node (lf 5263726381306497570) (lf 17477337108510) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 21861264550958) (lf 14519710525452) (lf 21861264550958) (lf 21861264550958)) (node (lf 27562537) (lf 16240113372172) (lf 27562537) (lf 27562537))) (node (node (lf 5921439234722948) (lf 6344063994313744) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31319216805) (lf 17479755658280) (lf 31319216805) (lf 31319216805)) (node (lf 22825623917580) (lf 28363014180) (lf 22825623917580) (lf 22825623917580)) (node (lf 33484564149) (lf 12254093272100) (lf 33484564149) (lf 33484564149))) (node (node (lf 10884489743) (lf 6132958833949720) (lf 10884489743) (lf 10884489743)) (node (lf 6319525391) (lf 6556686083450926) (lf 6319525391) (lf 6319525391)) (node (lf 23376455574548) (lf 15971283161130) (lf 23376455574548) (lf 23376455574548)) (lf 213273)) (node (node (lf 6414433838244998) (lf 14178781253660) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 14969395) (lf 33344812090) (lf 14969395) (lf 14969395)) (node (lf 30122813644) (lf 9776433994760) (lf 30122813644) (lf 30122813644)) (lf 217429))) (node (node (node (lf 18092549) (lf 14594750326842) (lf 18092549) (lf 18092549)) (node (lf 85543) (lf 13218608606238) (lf 85543) (lf 85543)) (node (lf 5840189336935760900) (lf 15350786721804) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28087851) (lf 16245750538252) (lf 28087851) (lf 28087851))) (node (node (lf 53302923) (lf 6556132301101072) (lf 53302923) (lf 53302923)) (node (lf 31587130027) (lf 33344802856) (lf 31587130027) (lf 31587130027)) (node (lf 8318658068973708) (lf 31999213678) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 65400503) (lf 32792670246) (lf 65400503) (lf 65400503))) (node (node (lf 21647137417) (lf 6556133374842904) (lf 21647137417) (lf 21647137417)) (node (lf 23533014671) (lf 17482441595950) (lf 23533014671) (lf 23533014671)) (node (lf 114393) (lf 31730786352) (lf 114393) (lf 114393)) (lf 207141)) (node (node (lf 15482395) (lf 34136414236) (lf 15482395) (lf 15482395)) (node (lf 32796657812) (lf 7262026287585352) (lf 32796657812) (lf 32796657812)) (node (lf 58981) (lf 11425701448712) (lf 58981) (lf 58981)) (lf 211867))) (node (node (node (lf 69127) (lf 14595415386184) (lf 69127) (lf 69127)) (node (lf 8104935923207842) (lf 17070925850654) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 102985) (lf 14522663851022) (lf 102985) (lf 102985)) (node (lf 31871047852) (lf 31717402644) (lf 31871047852) (lf 31871047852))) (node (node (lf 14038137640068) (lf 7190413076100112) (lf 14038137640068) (lf 14038137640068)) (node (lf 11818509) (lf 7190004517333036) (lf 11818509) (lf 11818509)) (node (lf 107089) (lf 31730780196) (lf 107089) (lf 107089)) (node (lf 66975419) (lf 15966568214576) (lf 66975419) (lf 66975419))) (node (node (lf 76309) (lf 15418167161880) (lf 76309) (lf 76309)) (node (lf 23802501801) (lf 14044590282804) (lf 23802501801) (lf 23802501801)) (node (lf 23368217) (lf 31197024312) (lf 23368217) (lf 23368217)) (lf 214327)) (node (node (lf 21650812559) (lf 33333734428) (lf 21650812559) (lf 21650812559)) (node (lf 7664849433) (lf 34150131796) (lf 7664849433) (lf 7664849433)) (node (lf 124579) (lf 7331836686534664) (lf 124579) (lf 124579)) (lf 13423423281176))) (node (node (node (lf 9804456457) (lf 66711747) (lf 9804456457) (lf 9804456457)) (node (lf 6587435529) (lf 7259960408300584) (lf 6587435529) (lf 6587435529)) (node (lf 7614145052117128) (lf 28361959444) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 56937) (lf 31726846020) (lf 56937) (lf 56937))) (node (node (lf 27824823947) (lf 15421654738960) (lf 27824823947) (lf 27824823947)) (node (lf 16241464267940) (lf 34141722668) (lf 16241464267940) (lf 16241464267940)) (node (lf 28105347729) (lf 15971282112550) (lf 28105347729) (lf 28105347729)) (lf 198921)) (node (node (lf 14592728181394) (lf 34156392472) (lf 14592728181394) (lf 14592728181394)) (node (lf 7933291059) (lf 33336421430) (lf 7933291059) (lf 7933291059)) (node (lf 113355) (lf 16385220598864) (lf 113355) (lf 113355)) (lf 202053)) (node (node (lf 15414813339792) (lf 33339512860) (lf 15414813339792) (lf 15414813339792)) (node (lf 33603540122) (lf 14523736024072) (lf 33603540122) (lf 33603540122)) (node (lf 60132005) (lf 7328126371634188) (lf 60132005) (lf 60132005)) (lf 25007256604)))) (node (node (node (node (lf 83591) (lf 30109943340) (lf 83591) (lf 83591)) (node (lf 24338846373) (lf 13217266423838) (lf 24338846373) (lf 24338846373)) (node (lf 98976) (lf 15346491738124) (lf 98976) (lf 98976)) (node (lf 31333388969) (lf 11701117801484) (lf 31333388969) (lf 31333388969))) (node (node (lf 7048439728771716) (lf 17475991256080) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8174891678910600) (lf 34141720616) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31863445133) (lf 28364587050) (lf 31863445133) (lf 31863445133)) (node (lf 33484548789) (lf 32792145956) (lf 33484548789) (lf 33484548789))) (node (node (lf 9575653213215756) (lf 17475993353240) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 14910510607) (lf 13218612800558) (lf 14910510607) (lf 14910510607)) (node (lf 8600134121530564) (lf 16383600024618) (lf 8600134121530564) (lf 8600134121530564)) (lf 212253)) (node (node (lf 9857674860046344) (lf 34135363612) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 13919765) (lf 34143830088) (lf 13919765) (lf 13919765)) (node (lf 114383) (lf 6906325683415048) (lf 114383) (lf 114383)) (lf 212315))) (node (node (node (lf 9710085) (lf 34142516282) (lf 9710085) (lf 9710085)) (node (lf 5299825134215644166) (lf 7471889933956126) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632798268098) (lf 31730767884) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62248619) (lf 16237697968142) (lf 62248619) (lf 62248619))) (node (node (lf 10342375949) (lf 6345163505949712) (lf 10342375949) (lf 10342375949)) (node (lf 31587128971) (lf 6415536008748076) (lf 31587128971) (lf 31587128971)) (node (lf 6020121941324106766) (lf 14522132745252) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66973367) (lf 8388196517322790) (lf 66973367) (lf 66973367))) (node (node (lf 28093784717) (lf 17477872408600) (lf 28093784717) (lf 28093784717)) (node (lf 12118160657550) (lf 34150112302) (lf 12118160657550) (lf 12118160657550)) (node (lf 108231) (lf 32804528176) (lf 108231) (lf 108231)) (lf 204071)) (node (node (lf 49100435) (lf 14591904996380) (lf 49100435) (lf 49100435)) (node (lf 8470687271) (lf 17483253721160) (lf 8470687271) (lf 8470687271)) (node (lf 120549) (lf 16240112323592) (lf 120549) (lf 120549)) (lf 11841665259536))) (node (node (node (lf 37556871) (lf 14595960645708) (lf 37556871) (lf 37556871)) (node (lf 86569) (lf 34156395550) (lf 86569) (lf 86569)) (node (lf 5912387943877872708) (lf 14523737596942) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29138479) (lf 16789602846740) (lf 29138479) (lf 29138479))) (node (node (lf 14041896524420) (lf 14182019800080) (lf 14041896524420) (lf 14041896524420)) (node (lf 11815437) (lf 13218612276268) (lf 11815437) (lf 11815437)) (node (lf 10892382737) (lf 14522670142502) (lf 10892382737) (lf 10892382737)) (node (lf 34291445487) (lf 32811081776) (lf 34291445487) (lf 34291445487))) (node (node (lf 11422415381) (lf 14594338760728) (lf 11422415381) (lf 11422415381)) (node (lf 23802499729) (lf 34141726772) (lf 23802499729) (lf 23802499729)) (node (lf 56994457) (lf 32002333752) (lf 56994457) (lf 56994457)) (lf 207161)) (node (node (lf 15277104901262) (lf 14593515615260) (lf 15277104901262) (lf 15277104901262)) (node (lf 21448141328408) (lf 15343269451784) (lf 21448141328408) (lf 21448141328408)) (node (lf 27576901) (lf 16245749489672) (lf 27576901) (lf 27576901)) (lf 13770107686936))) (node (node (node (lf 4758337233296296964) (lf 7469551592681488) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14103628297) (lf 7049266491058216) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701662856) (lf 14523470733332) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 56881) (lf 11429461117988) (lf 56881) (lf 56881))) (node (node (lf 27829018247) (lf 34150096912) (lf 27829018247) (lf 27829018247)) (node (lf 89647) (lf 7473128763594796) (lf 89647) (lf 89647)) (node (lf 14390073069712) (lf 16383598976038) (lf 14390073069712) (lf 14390073069712)) (lf 199949)) (node (node (lf 8139287) (lf 14177439071260) (lf 8139287) (lf 8139287)) (node (lf 25146780339) (lf 33344810038) (lf 25146780339) (lf 25146780339)) (node (lf 128735) (lf 16386429344872) (lf 128735) (lf 128735)) (lf 214345)) (node (node (lf 15418974875792) (lf 30120388636) (lf 15418974875792) (lf 15418974875792)) (node (lf 30261) (lf 29966236680) (lf 30261) (lf 30261)) (node (lf 29150759) (lf 6906326220285964) (lf 29150759) (lf 29150759)) (lf 27431573532)))) (node (node (node (node (lf 99979) (lf 13425309676596) (lf 99979) (lf 99979)) (node (lf 30780246661) (lf 6345165384997918) (lf 30780246661) (lf 30780246661)) (node (lf 35395) (lf 15347297047564) (lf 35395) (lf 35395)) (node (lf 33481396905) (lf 8385581687526412) (lf 33481396905) (lf 33481396905))) (node (node (lf 11279883) (lf 7048438636105744) (lf 11279883) (lf 11279883)) (node (lf 87595) (lf 17481634713640) (lf 87595) (lf 87595)) (node (lf 29715958413) (lf 55394360) (lf 29715958413) (lf 29715958413)) (node (lf 17075377121460) (lf 16248978067492) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 21647138445) (lf 7048439709847576) (lf 21647138445) (lf 21647138445)) (node (lf 14914706959) (lf 7471892081439790) (lf 14914706959) (lf 14914706959)) (node (lf 8600133718083732) (lf 28366106672) (lf 8600133718083732) (lf 8600133718083732)) (lf 213279)) (node (node (lf 21649238665) (lf 12804923349020) (lf 21649238665) (lf 21649238665)) (node (lf 13912597) (lf 14596228294734) (lf 13912597) (lf 13912597)) (node (lf 30255981217) (lf 14315161690120) (lf 30255981217) (lf 30255981217)) (lf 205711))) (node (node (node (lf 43324037) (lf 27431632972) (lf 43324037) (lf 43324037)) (node (lf 23532490375) (lf 33336409118) (lf 23532490375) (lf 23532490375)) (node (lf 8036632797480068) (lf 32804509708) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65918635) (lf 11426508327950) (lf 65918635) (lf 65918635))) (node (node (lf 4830535838627795972) (lf 17478138747920) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8245948021818506) (lf 7189592200469548) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 32132931215) (lf 15348108648484) (lf 32132931215) (lf 32132931215)) (node (lf 17144231350488) (lf 16241463418922) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 28097979017) (lf 6556683130660888) (lf 28097979017) (lf 28097979017)) (node (lf 16378768215182) (lf 17066905070644) (lf 16378768215182) (lf 16378768215182)) (node (lf 126687) (lf 29977246770) (lf 126687) (lf 126687)) (lf 204075)) (node (node (lf 7612941) (lf 25817016348) (lf 7612941) (lf 7612941)) (node (lf 33199842983) (lf 15421670467660) (lf 33199842983) (lf 33199842983)) (node (lf 120551) (lf 7330599735944200) (lf 120551) (lf 120551)) (lf 26222862352))) (node (node (node (lf 39657095) (lf 33340098126) (lf 39657095) (lf 39657095)) (node (lf 14103629349) (lf 6556135522326568) (lf 14103629349) (lf 14103629349)) (node (lf 31327621831) (lf 29967809550) (lf 31327621831) (lf 31327621831)) (node (lf 34288291503) (lf 32787951636) (lf 34288291503) (lf 34288291503))) (node (node (lf 10615529999) (lf 7191375148781584) (lf 10615529999) (lf 10615529999)) (node (lf 23264578189) (lf 13219149149228) (lf 23264578189) (lf 23264578189)) (node (lf 21273105) (lf 14523743888422) (lf 21273105) (lf 21273105)) (node (lf 34290130142) (lf 31736254520) (lf 34290130142) (lf 34290130142))) (node (node (lf 28628560531) (lf 17069313658904) (lf 28628560531) (lf 28628560531)) (node (lf 25950509713) (lf 34150115380) (lf 25950509713) (lf 25950509713)) (node (lf 65385161) (lf 61980222) (lf 65385161) (lf 65385161)) (lf 207165)) (node (node (lf 25946308241) (lf 26893914140) (lf 25946308241) (lf 25946308241)) (node (lf 16545323) (lf 14521856968712) (lf 16545323) (lf 16545323)) (node (lf 64344805) (lf 16386946554888) (lf 64344805) (lf 64344805)) (lf 34142498840))) (node (node (node (lf 27017941639) (lf 11564209944592) (lf 27017941639) (lf 27017941639)) (node (lf 14107824649) (lf 6556822717099048) (lf 14107824649) (lf 14107824649)) (node (lf 61709003) (lf 28358769684) (lf 61709003) (lf 61709003)) (node (lf 25303558692912) (lf 11704337454116) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 7259957204161670) (lf 12802238986264) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14911036971) (lf 17070124211244) (lf 14911036971) (lf 14911036971)) (node (lf 43603) (lf 14523744937002) (lf 43603) (lf 43603)) (lf 213265)) (node (node (lf 41759383) (lf 11842310131740) (lf 41759383) (lf 41759383)) (node (lf 25146779283) (lf 14044591855674) (lf 25146779283) (lf 25146779283)) (node (lf 108187) (lf 32005799534) (lf 108187) (lf 108187)) (lf 216397)) (node (node (lf 26147) (lf 66699292) (lf 26147) (lf 26147)) (node (lf 27181) (lf 15352396292104) (lf 27181) (lf 27181)) (node (lf 61197991) (lf 5992632050796556) (lf 61197991) (lf 61197991)) (lf 66684444))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x261deea1009ec67ba89857c2c50a33d9ba97c1c36e1f65f033988f523a18699261c0162615eff2f48c957abcf4a3ad5dd7775858623b9b7a6eb858e7ab5efb17b83f61db846a1198bee02a9bb21999b21799c84221fc94221f4e9323b9b7a1009e661619dd6114808a16a9b11389cf523a44ddb3768e257bdcb022555e6b79a8e91799de666ed5ef3210887d7bbcbf23125e6b3d48eb1799de6679a9eeb1709bad7b9c0c21285ee33d58e897b7dbb26c881523345e8f2ff9ba979acbda289840211384521d387460229b326e19b7e6c4837e79a9e6f1ee9b9979ac3fe2028eb23718e927a3975d799cbda28984026dc83fa7999e6a11384521d387460229b326df9b121f09eb579adbae6dc8bda1009e6a1ed87c26df874679f801a1155e6b1759b127999b720fe8a2679a874e7ad9b31799db7223b9b7a79185fa79980c26c85e6b1759b126dc83fa2f68a26100845600480926cc9eb6799db7223b9b7a10085ee79185fe1288c0a6ec5ddb1009e65289ddda289829679b4a272899e6a1ed871a1009edd797cf523984a271c684020fe83fe6dc9b7e7b89b8679784321cd9b326ed829679f8d0615885661f387ca2895e5f1c684027975ee30fe9b721c684026eb8bd2170844d79ac71a79a84026eb8bd2115809279b5ecb100809a2f7845579ade6a776c89a6df4a233748e69261c402776489b1c79b85031ca2228a8a9223888460318986301889979ac71a1009e6a6cc80927769b8679a9b321c684027b29ed77b69de57b2ded66dc9e6a6cc829602484ae1c688ee1d89ee27b28e723718ea21eb83220b54c6b3198c6a2c35ecb23b9eca6de5ee36dc9b7a17d9b997b5de6a6cc82961c684027b59edf79f9bb57b5c4321f387ca15885667b59edb3419bb57b5c71a6ed8a271009de60a580925fd97fe125884a2c38a260b844972e9804a1258ba60128d720c687917b4c4022f68d06116801a1c35ecf3418d397b2de826c485d66eb5e8304e859215048ef1009e8223b871a7975e933999e633d58e7523bdb9a23b9e927985e8714084021919eca1148b6a2db9e857a4c5027a49e8210083fa0ff9b726df86467b284522da8b6e12786ee7ae5ecb00480161288b7e15e5ebb19185757a4de821009dd61135e636ed88ee1409e926cc9e826e184022f68452113801602287466c49b7e0df828a1ee87661b88e923718eb2202859e6eb9b7231b864615e575f0a286e13b2c61a5d79b7123bdb9a6ed8bda7a0840223b87b61ee9b7e1d19e6123bc4027a09b666e69eba6dc975e6e1876e0fd88ee7b2864e1929bb26c88bee02a8e9711d8e6a3748eca20748ef6d99e826e19b9a1db9bb62f683f67a49b32100801605484521169b2212b851e1d180aa6ea9b7e23b828a3a55ecb1009ec715e9ec331b9bad5d7c5ee18d86325d75ebf15e8c7a6ec5ebb7a09b866e69b661db9bb62f683f67a49b32100861a1ef9eb66c4808a114845a12b851e1d19baa6df8bea0a2846a3a5ce961b85eb70df813a167880a1509e9a3ac5eb31ea8e923d48ea17abdb727aacc6e3255ea71db9b997a8c8420268bde21d5e9f2e38c95385c8420268bde21e4dd73758e157a6cf5239c5e9731b8c997a4de8210080926eb8bd2116874e6ed4e973998f563a55e8f1d99b997a2c26a6cf5e87128895f0098579254c95e2b789517a0c5ce6eb4e0f1ef9b9937dcf3237d42b7018837e210813a0fe87c20a2854e39c8dc637a8e0e06082b62428a1221f4edf37c8f4a3b75e7f341871179ec4020268bde1145e773d28e5579ccc82057857d797de5e79bdb3279ac7366e15e672f69e6334187120068459797c092776c45a775cbda6ed575f6c89bb205491c331e8579329cb122a88b45327cc9e2db8ca538ecdfa081cf5e38e4203080802608151bf47089c226d91bd470d75e46f89a2470575f26f89b25d751d37769dd546fd1d226a91bd796c0a62fa846d795d4c630795e5776ccde7765e530578b0d793cd062ef8d35792c15231b8581522cc0a3188cd9314cc525224ef33d18ef1791db666de85f26dc4c533079419313cc522da8c4d790cb2a2808aa22a45e3f2ca8ab62d25e3b2ca89ca23e898d78dc14a16d8199232c66269448bb23288ba2a45a5331e8ccd693da526938a91615d8566168a9135dcc7e15e4d0b2a48b0e3428ba63668d7578cc7e278bcda63688ba578ac30a0eb836601248ef2fa8471238c8ee29888e1789c84228a8bd621f522717b81b64894c7731d8c722c34ac32b08349489d21e06f9225788cac20d35e1f3d68f15786ca1a0e09e173c69e133d38e31783cab22ca89ce7818ade2d05e0b0b38349781c8862ca89ce2635e033678db9335cb2a2768b162d04cd331e85811f5cb822e38d123338dc11f4ccd62df8cd10d4cc822c343430d48a6a0d043631f58b0a1f4430b0c283620eb5dff19a84a977ecbbe3105df70da83a577cd2b25b7879a5aa5def0bd838d053c1460538b0d77ac3fa18a87be1515de70a5870d778c3f21085ddf021819d) (ReplayFast.packedGroup 6 0x6e6885a6e1840e23b9b525ff87ce1cc94d65658e4e1bb8f5256b8e621db9f626d99576577895e6ec8dc218f8c0e7e9495f3028c7a25784a9408db9a2169b8610388ee5ff9f8652c84ae7c685327cd94d63938f523989f3256f90221ef9b727d89eba15c95767c880260058152205877a78a942d7ccdf8612b840e7cd94d63938f5239c9b8623b9f1a14c9baa2169b521aa9bae7cc9b721ef9dea55c9bb21898c0a6c880c27de9dfd7cccc6e7ae5f1b12b9f862169b8610388ee6d485126d9876e3b29f961ea54b37c69b9a2169b8610388ee6d483f252c84b613a9f926d99baa6dc9f5a6c8862604f9f361ef925e150879e39d8f563b1881d52cdb9a216840e52c9b727cd87be52f54b31039b9a7cc9f862169b8610394b27d88e623d48e4e53554b352c857215d8eca0098b7e1289b657c6df866e6840e7cd9f1a7e69b727e79f932169b8610388ee6d484b613a9b666ea8bfe7e45f9b1039f366e1885a23b9b520fc97f65ff87be52f84b613a9b666ea8bfe7d69b22189813e1508e763d58ec67e687622075f9b10384a600a80ce03295d21c58ac63438a917c6df9a1039f366e19b9a0c89f8621684ae1aa94d63938e523d48f563988e723a987a67c687621db9b726d987be77a95726ec86263029fa76c89fa303084a97e6c40e7cd9b9a7e1885a56f87be6dc9f9a12b9f9f5358e4e3948f523d58e623a99f197e6db86216840e7cd95be1ef9b7223b9b525309f9a12d85766d98b7e7e45f3723b9f366d45f9b23b9b5253095be12d87be6d986466dc5e9f2dc9e9d7e5c3f23a88eaa3d48f3e3988e5a11a84662d580021095f93191857200984a17c6c3227e1885a6e1840e7d8857215d80362e39f1a1c55f876e188ee6d4873a6cc9bb61039f857ddcbd634e5f6b31885e57d4c40e23b9b520fc9f76127802a0308b8230287166c89bb21ed813e316862e1545f1b1d887a5216c40e7d49b662169f5a6ea80c21949e8e7da9b721619b8623b9b521cc9f1a12a9f7b1d89f817c6c0c27a39b8623b9b521cc94d63938f5239c9f197ddde8e6e188ee6d487325358e4e3d48e7210384a27c6cc0a7c65f5b1948bfe1449ee57a3db8610388ee6d484ae13a9e8e128485b7da9b726c8885a1899b99216df6a6dc813e21654d723b9b520fc94d5216c58623b9b520fc9b9a1ef854239c8f522169f757d4df6a6dc9f5a6e14b5b02a861e0fc8b5a11b8b562d8841e7d49f792d6c3f23988e663d48f563938e761078b5a7de5f5b23b9b5212d85860fc9b9a1db87327d68f5239394d71069bb621f9bad533d4d253386ee5355f8f1d29bb53aecf3e3ae5f8b2fc8cc97e1c2961d29e7d7e0c3f22ec841e7dfc7aa3948f563a95f7b04f861e1525f2b1db9f297dddb121749bad7dccb1228d5f6f2af8c3e3625f6b16e9bad7d9c3f212d863611a5f6323b9b521919b666e684b67be5f4b0549f497d7cf5239384257d6ce6239c9f297d5c8ee6d485960fc9dea1509bb204f865a6c85f537a68e4d7d3c8ee16b9b517d2c64a15e5f477978e4d7d0c92e2518b0d7cfc2967cec0860b55f3323b9b5216b9f326c45f3716b85966c49b727ccdbae0528c6e7c95f2f02a84757cac61a1ef85461508b6200184757c9c5b615f4d7b17e813e35e5f231038b7e2e384aa00a8715383c13e3835f1b6ec9b9a77acc5a77a5e270df8dd1383c8ee6d48e0e35e48bb10385ee22e802600d84aa2e0871522ec5ee1039e2612a802a03087166c88b8e17e88b9789c5ee2df8c0a1609bb217f9b713b5c8ee6d4804e01c806e6e79b3228a82960b8487f2f288ee6d4804e01c806e0199b9e6cc9b122108a2a21f4dd304d821605e4dcb39c8e6215185422d8800611b4d7b0fc858a15048bb1609b71216c13a23b9b526e683f221687be150485b39e8dd23a6885a6d98e763728e6639388ee6d480666e688ee6d483f222e9de22d5846a1db9b8522ec8ee6d4889b12d9b85216ced639388ee6d480666e69e266ea8bfe2269b7e22e871a35e9de27c69bae6ed9b9e12b8d062ee883e312889e2168a123515f1f2ef8c497c6c71a23b9b526ed9b861ce9b320a59f170258a2a0b84d7b1c688ee6d48baa2ed9bb66e78d063518a2a6e1873a6cc48bb2ff840623b9b520fc97f65ff842a1068baa2ed84ae6ed9b9e3118c4a35e88ba1de80ca129489b39388ee6d480660fc87c6226842a2d786e67c4c7666e15f0b1c89b85789ce4e23b9b520198bb277884ea6e14e9303384a5364c0967894d833608a6636449873188c9523bc98623b9b7a7c28e91791c3720db8049775c3fa1ef9eb5289c09e01249873a484ae6e19b666e6876e28988ee2619b720fe9e46775846a371cdc63985ea7001854937bcf5637b5dd723b8b622619e466dc83fa7759ea638385457a9db867a98e9212b8a2639c8dc73718ea21ea5ea76e19ea66d95f0f3169bb17bac65e030857a2df84a97b1c2161a649876eb8e92261843a7ba9ea9261deea2618bc67aa9bad261c9863a488ee6de9baa14d86623399bb1)) (q (ReplayFast.packedGroup 6 0x19287727cb9b21031db9a15385ee0c29b661f581ae3938f5239c8e626e188ee6d480c66de84da0fc876e7be846a1199b722d89ea5153c8ee0c29b661f581ae3938f5239c8e626e19b520fc854e6dc9f2a6e6458b2af8d85153c54e1eb9b21153c30a6d9854e7e187d606b8e4e3d48e626e188ee6d480c66de84da10383f21818b5a02a9b7211b8bee6ec8cd205287aa6c4430b6e6854e1f581ae3948f563a28e4e3d48e726e188ee6d480c66de84da10383f2162876222e869a0c29b120859b221df866a1979bb26dc8c5a04e85491dfc0c21ce853a126430b1f5830a1df9b720319b7a153858a1d888ba1f581ae3938f5239c840e23b9b520fc87be7d4854214e813e1ce9b211f5c0c66de88ee1689b510c2c0c616287621f59b722169b2219a8309216c54e06b8e4e3d48e720319b7a22e8e0d1f5c54e1038859162c54e10387d617b858a6dc865e6c887aa6c4885b2089bad1eadb8623b9b520319b7a13687a9208cc6e05285c615f458b6e180c61629b791f5c0c66de877e6dc9b86162c8ee6d4858a136854e7e19f7e06b477f6e180c66de88ee6d484da1df87ae6c887d60529b121eac5a608581ae1ea86991f5c54e1039ec216047af153840e7929bad1eadee2394477f15380c66de840e184860e7b7454f6e188ee6d480c66de84da1039b9a1cc85a206b8e523d58ea61538602184860e6d99bb26c88c0a03087aa77f454f23b9b520319b7a1539b7216881ae3938f523989b861cc9b9a1ed84da1df9b66149876e7be94cd1dfc54e6dc877e6e188ee6d480c66de84da16881ae3948f563a29b9a1a6820e1ed8e4e3d48ec210397fe3028662232881e1d884aa004802603080ce6c8898e08588fa0679b111dfc8ee6d480c66de854e6dc85a206b8e523d58e8a6e19b9a136869a1cc8ea63938f5239887ce1f2840e5fd97fe6ec9bae3398c6e6ea8bba3248c967d085566c482166c8877e6d9873a1eac7621ea477f1db8bee7d9473b2ff9fa1153db860319b7a6e687b623b9b52136840e0fc858a17d854e06b8e4e3948f523d58e723b08dca3a285426d9869a04c813e302820e6c8866a0309dfe07d87620e18821153c0c60c2db7a33b9bb106bdb8623b9b520319b7a1368732535415b0568b0d031d0220319f4e6c488ee6d497f65ff85966eb9b721f287ce7d09e8a0319f4e6c4885a6e1840e23b9b520fc814a0688732013808e6eb9b9e31b8bb615e86467d89b6639884b67d741a7069801606b40c76e188ee6d48732408830a1bb87620319b9a2169b8610388ee6d4854e52d86aa55a8eca6d985127e09ba9153d0220c286ee1d887b66e6885a6e1840e23b9b520fc84b613a9b666ea9f5a6c8854e17b86466dc813e20785423b38f3e39f454f6e188ee6d484b66d9840e7a3956a009862618f9ebe6dc437b17b86467d59b710c2d0221ed885a0de84ae0c2854e1c694d61bfc80a7ab8e55153c6fe4cd430b031837a1b086aa4089b9a2169b8610397fe1539b121df86fe564915a55a876e05b881a6d9959e5699426367836a1ce870e00d830a7ba87dd1cec40e2e08d0e1f584aa23e80c2033898d1bfdb8610388ee1bf9b51153c54e031837a1b086aa12b90221ed9b9a2169b8610388ee6d483f278d819a6dc802600d81320509b22189956e150876e39e9b663d2851212a8e566ea8b822ec870e1c6841d153c0c60de86c212b90221ed885a23b9b520fc804e1ce871a1068e563d28eb6202877e1539b111cec01a1039eda1c3454f01380166e188ee6d483f2021808e0699b326e7890a1ce883e2ed841a3948e5e3d58f323a98ee221782a61ec437b03190221ed9b9a21686826e1840e5fe88ee5fc87ae52e876e6d98eb21c694d63938e563d48f4a39c8eb62029f8e6cc875e0df837a6c49b3e09a913208d8dfa6eb8f5e2f28f2a2b5854e00484a6317cb7e325454f23b9b520fc9e360669b7204c8c5e1534eb36e1840e23b9b521bf94b51ebc7b62169b8610388ee6d497f65ff84b613a9b666ea8bfe12784a619186b2004802600a80ce0329b721eb8e723d48eb2498870e2dc8d0e3128c462af8a91498c7b61c6880a0669b121dfc37e7e39b31031db9a2169b8610388ee6d497f65ff80c61df95ae530879e1db84ea4989b665769baa2b18bfe12980ce0328a9235595dd3b5cac60d247af6e1840e23b9b520fc84b613a9b666ea8bfe7d6849e6c885ee04f85411dfd02221686ee565877b6e188ee1cc9b51031d0221ed9b9a2169b8610388ee6d483f212b942e6dc80c66d9876e3b28dca3d48e4e56b86ee1cc88ee6d483f21068ed66ed40c712b942e6dc90221ed9b8610388ee6d483f21449baa2ec80c617b847a1959bb2316854639e8f4a395841e1c686ff1ce9ed66cc40c723b9b526ea8bb250b9b724089b9a2169b860fc97f65ff94b21d886fe1bb877a1df959655d873a189862a6cc9bb66c89bb23b580c61088e523d58ea61eb83220b754b36e6840e52c84aa3029bb218a957552cdb9a0309b22189957550bd022) (ReplayFast.packedGroup 6 0x15045470fe8545215c83e215441f0fc841d10ac3f210a496f2c8896d287c9fe2874a1727f8a150e6cb260e6438b2c983890e5cb260e549772c8897525acb2225a49732c88971109c3f2109441b0fc8419003cf4a0034edb3d58ed9384cf563844e533d58e513becf463bf4e073d18e05295cf4e2954ad73d68ad53aacf5a3be4de73cc8de5373cf3e3aa4ad73cb8ad5295cf26295400f373800d7cacbea11cc3f611c5f230bd838f2c9838d52ecb2a52e5e8f2b19e8d1c1c40e1c1473b10187397c6c40a7d25ee71019ee51ebc40a1eb5e4b1029e4979fc40e79f5ddb1d19dd97b4c7467b448cb30288c935dc40a35d5e032cc9e01334c40a334445b1008459115c402115486f210886d21ec84221e4d172828d15113c40211344531008451112c40211244a710184a512ac40612a457310285712d3cb2a2d34b4b2ca8b492d1cb2a2d14b432ca8b41128c406128449f101849d126c4061264a3f2808a3d28cca0228c4a3b2808a39241c84a2414873210887121dc84221d498f2cb898d2d4cb2a2d44583102858115dc40a15d457f102857d15ec40a15e49932cb8991262cb2e26249972cb8995266cb2e2664db32cc8db136ecb3236e471310387111c5c40e1c5470f103870d1c2c40e1c25de71039de50e8cb360e843a72cd83a50eacb360ea4dbf2cc8dbd7b5cab27b5482310288217c4c4067d65e731029e717a1c5b27a14cd72ac8cd57c3c01607e43af2cd83ad7c2c38a2b4896d7bec8fa2555eeb01d811d7b8c4626d75edf09e81297b6cb2e2218a91372c79e0bc8dc97b5cb2a2c589da2d14e2f38b8ef97b0cbc63125ebf0c183497aec2fe5325eaf23e9ea72c589ca252487f2ca83ba21f54cf2c982ee0e34eef10094cd3b4cf4e3bb4e373b48e357a3cd5e3635bf705b9bf511dcb3611d4a1b27f8a197a2c2a63725e6f57f89ce5795e2b3bb8f4e3805e1322088b177fcf0237e5df72b18d8577bc4021d55bb73638bfa2a45baf3558d856e1c7566e187591ddce423a787756eacbba2e943330bb83316e7d16a05b95f5154cb321545b9b27f829e2875b8702484513d7cb262069ded382ced23824f033d78f016dfc0760664eb31028eb156bcb2a0ee95ad6deca4629087756dcc16e269822d6d9ca6a2a38d856d4c1ce0fb54c32a694c13a0cf463a04a372808a35388c32e05b8e2278483816c8cb360c5836a0eb5b1305b83811e1cb2a15447831e08a8e1e157ff0a982ee37257fb2b88ae61f657f72ca95ad5fcc97e08055af2ae8b4932dccb6567cd6235a8ba53c2cf463c254c70378335530c2a60cc4f173c594c536dcb3636794c236d4a370b38a353a4de2e3a455971bb8759564ca0a2c34e931f687de1c08e9155dcbfe312556f3578d85535c0de0cb54cf2f1844d532cb3677d54c329f8a8e77d54bf2809f71392ced239254bb2c589e22d14e9f3d38e9d52dcf4e38854b33568d522e9542f2cc83a62c28db54cdcd9a3658ba5370cb323678dc14bfca022c68a35498ca0228d51c32ee8c9528bca0228b47070a5870504bc89a387412b04a801204b51332ee8c49408c6561e44f533068d8d3caccb632f8ba53c6cd1e34a8ba53c5d2fe5328ca61fe94bd3b8cd8e2ef8d453b3c6ee0d84ecb1bb87d93b1cac60d14ec33538d8d372ca9a27f8dc93accc6e15e4e9b08483813a5c6ee1e24e9315a8ba539fc88623a4e771ac883539ccc9e39ac16e6fe4e6322d8e573c58e2f3d68ee9383cf4e3c64dcb2878332343cf163d68e1d329cd9e304cd562eacb3236d4b5f0c1834522ec1ba08c489b3d68e2d21fc2fe77d485f2ca8ca5216cd56207cd2e1f5caaa361442301c84211ebc14a19891c11dfcc123038a911decc7a3324553367847735b8db50c2c4063048e9106bcb962df80b612840c723b9b5206b9b7a168877a0c281ae6de9b9a17b80c66df88ee6d49b861d984da5358e4e3d48ec2207441705281990decbbe311430b0319e6e6df41af6ed837a06b8baa6eb830a16e9ea90c2c37a06b9b9a17b80c66df88ee6d49b721f1830a6c886526d984761dc8e7a3d2841511ddb9a0319b7e1f185ee7d544172d78b560fc8e6a3a6846a10586e50c2db9a0319b7e6dc87c623b9b520de85ee0fc813e1548e7a39d8f4a3d59b8639a8ec60c2437b6e685ee0319b7e23b9b520fc8c562d8837a6d987721df9bb2193865a6dc9b226eb87c602a813e2f284763998f5639d85421eac586325477f3158c5a6dc9bae16e854f2f28c950dec6461959f0e6dc41af6e680c66df81ae7c49b9a17b80c66df88ee6d483f20de9bb219386561969b726d99b221f180aa04f855239e8f4a39a889a119437b2d99b9a17b80c66df88ee6d483f22fb9b6619186526dc9b221f1813e1548e7a3d28e9a7c286e506bc1ae6eb430b6e685ee0319b7e1d99f626dc87c620741af21f9b9a17b80c66df88ee6d483f21ee81ae1659b7219286466c89b6602a87723a541af0319b7e23b9b521ca9b9a1ee85ee0fc842a3938f523988e72151837a6dc9b66))) (q (q (ReplayFast.packedGroup 6 0x71c1c6072804955cc08a55c60bf05081fd32dcbaa32d8db90efc3be20c60bb0da83a982dc97e27c60b301d819d82bc8f625c60ab1558361829c36e1c35f8726d88f67e1608f2c5a08d81cc2f6220881a81c5fc77f18b4a825ca6629a942d7f1cae62b89fc62ea60932ac89e62d45e8b0bc9e89823c9e22d36073070a02f823839973ec85280b5c273668db1700de7637c4bfb2fe97216ffdbfe168859616b9c256ffdbfe700859e73e5bff16385aa6ff603b0a3831d79bc092798cbda11656f75bd9b9e59088125115b9f206880e51d4bfb20494a9234c0967bc48bf23488be2a44bf72fe8bf62a455cb26d8e6156fc91e38b8a1d55ccbd217584594d4c85228650071ad86aa35d50031f68d760d84eb31718eb13e7c5561f74f9b1ad85e93dbc5662e94ee37988e890b9d35223642df0b9801a0b74a172858ee23db96093dcc7021bb8d453dbd60632987fa5724ee34d08a1682495723db926e3e78f9a49a8d6e2ea8d962ad8ee13dbd342285a09255c83c60f58f6d3a6cab655b4e370bb83562a682a67d38a1e3c48f220818e363a683893dbcf6e400900650e880250994362ada0793dbcf723db87865858ab66e74f6f3db87fa5744f73459916a3298f6f0bb83562a682a62ad8d5e3618d8e2ef9f4e2878f123c8820638d838a82583820848baa36f8f6e3dca07555cd57249a926e2ada07155cc3c60f58a9a0a995be50e957250d55bf2a682a60bba0a645995be33595e60379f4d56fd1660bb835632781a657c816e26f95be80e9e6e71760a72ada0aa6e78a9a0a995733298d5655c8a1d6e7c2ee0d58a9a0a9a0a63279b9e06995f680e89be56f960271789ce57a60ab45a8ca61fe915d55ccf1208187fa50a95aa45783560bb838a06e9571829cb163358b4257a899e27280de5809fcf2209fcd828c08a066609f1b08829826c68e08c6093824960d7bfcc6e7bf60938248a150c6cbfe0c684a1825c7fa57560938248ca658460931fe95cd823dfb625d608b2b78b41821c6fa2e9535705285794d4c0827bc53472f68d353f4c1c20e24fcf0388231395ca622624a174d0935647e93520f192e60f59102285933a4d68fd23f38ab63578d863638bbe3068e564d18c2632e935d395ca9a0bb89c20378e56214934a2c58b4227295de4d34a174d691fa2a689fe4b98b264408ab64d78d56329933e0d79fe638f9e1e2b58d8e285a08a4d189c2037a085822ccd630f8c9e4d281a63c5890e1e79c4d821cab63558ca6363933e3069fe63958e422148ed24d288b22c588822d089ca4d3608330d8d813b8cd6e81e8ee26eb55c71a381b608c55738189fe655c95c681fccc236f607b3579bae3638baa36f8d2a81dcbf24cd60733e78f9a81bcd5681acbaa36f9bae3638d9a365a0672fc8bbe2e9606320681b60e5605f4cd8db1816c35e2058391815c08a1164c3b30b8c3a2e960532f2a04f3188ba5812c6aa20a604736787d97f8c1ba7f88971810cc3e363603f06e838932ed3362ea4cb332e8cb22e9603b26f88f606ea0370e28e3e3aa891d80cc04a0d981de0e8602f2858e2e2485feb7fa83897c3c0127c3602b2e08d39809cbd621b60230508199807c3060d3601b2218989805c666694430303e83023b560133548d15803c08e21c600b2a38345801c08e2f58879800c87a2f38955079c3ae076c1da07980497ffcd5636c5ffb30d8ba57fdcbde7bc5e4f1d49e4e1d75ff32a3834d7fbc2fe0d35feb294896d7f9c8120d79f217f8cad20e25fdf22189f17f6cc623265e1b2a89e197f5c0b614a5fd32c59e3d39cc1a639c4e632148e622865fcf0bb81ba0cb9fcb52d89817f1ca8e0e955df22081ba57789817d3df4e28755df3b488b1576cb0225653434d095d956fca9e21482a67e18ad23d253434d095de35587fa7ee95bd7f0c1227efc02a0b55fbb3678ba97edcf0a3915fb324e81a17ebc94a02388797eac0860665fa735986f23455fa30da83ad3d5c0360b54e5722d8e5628549833908f063d5490731d89822415f9f221898d7e6c2f21e683357e5cbca362430f0c6830d7e4cab62d05f8f0bb83560e25f872148a1a2458e2f3be8f1d22bc8ae38b89157e0c8527375f7f2f588757dec8fa2624d4b32b897534fcd4a2dc8d3d7dccab62d45f6731d8ccd7d8ca3e7d7dea21d75f5b35b8ba97d5cab22d05f532f088757d3cd0e0cb5f4b11e87917cdcb122a88b417ccc09a2f784597cbc742142878d7c9c6ee1e05e832aa8d8228b926230d9e817c2ca2e49882d221d5eb72a18d8d7a0c09621d5e5b2c58b41003c00e37c5e1b2c48b49782c07a0208a31775c31a5d7c0ba2a44f5b2188a2d0c3c30e012496b268891625a8f023bd42b71cb82b53d5cb227c24f4f13a9f810fec3fa7ad4f4b27f9e193d1c5f677544232ed84213cfc40a7c9495f102895d3ccc3fe5d74f2f1359e593c9c3fa7a04eff2ab9e090e4cb260e444670fd84651bac3fe1ba46e70ff86e51b8c3fe1b8446f0fd846d11ac3f611a454b0fe8549150c3fa) (ReplayFast.packedGroup 6 0x2cd991268698c208ec14208e5a1b2cb8b2a24e826627c58c333e9a1a6308b5a67659133188b2e2cc8c0a33144235b9800619c85861c68422171987a5eb8e8e61a8bb21078e4e797991260dda5660d86623365a572cb8b362fa846e02780aa60681521998209644cb2e2cc8b3617b948a60d8606606815264444235b986721089afe17ba1f1693cb2e2cd991302b8209620c25e6584423161871a1088e4e7979afe232cb2e2cc8c7a1f488ca33186662f998d287f99e9608d9e287f98c9108c3f2108841a107806e2ec982160fcc5a152423b08ea1b1608d9126ba56e733b8005119c0aa18e8bed001c466001a1ae1749abd3e6d8be19499cd119c006692413f02d8049001d4de2bc8aee2cc80061f787da15586ee11998463e696362cb8b32597993a690876e66ea19e33698aa69aa1ea258813d3e6cf9a690876e66ea19e33698aa18f9a693e6cb322cd94662cb8b322cd96e607098aa64e823e08044672cc85ba16d8466608950e3e696e1608cb322cd881a69c44672cc9a4d001c672537871a001983e16e85b66088e4e797988269585ee191864a60d981a02a8465695cb32695951e3e6970d695cb326958b3669cd41e3e69481695c816693d4e63e69651620cb322cd9b9e620944a63cc812591588316d864660d876e614583f00198461719a6104fc26e695400719c94de161871a2cb8b3260f984617799fa1ef98823939e5e7a69dea69a87d217b85461508b62001813e11b98aa19a99b9620c3f229e8a7e2a08a5e108841a693806e69c894236498f160fc6721c6a1ca6088e4e7a6983d617cb32539583f1619dea60f58230fc8586108841a107805a01b8bb287b9912174985e5eb98228739881644d80e6449b066b5a1cf28aa17d60fd83e1749a29872c67253785861c68b2e2cca1d2875a1ca6888bb21078e4e79787d219698a217b865687399b187fc0aa11b61cb161a1fe06c8b5a87c865687285d260d61ff2cb8b3687f85e66348242196820187fcb2e2cc85d2606865a1f461ef6ba85d261a61e30908201874c672874a1d761e85d26bf61d3161871a2cb8b323a387d2195865a68aa1cb6348b5a67a4673537982e874a1e219c99aa6688e8f2fc8b2e2cc8c6233146733a3997a2bc8aee2cc998e19c997e1a787de1ef951d19cccaa2cb8b361a0867a19c8142030a1ca07e4e8f65e8e8e65fa1f266a85fe87d4e8f3a3a1ee2a08a5e09a82620d3a1d53a3d97a2cb8b322cd8e8e1af86b608087d262499aa87ec62e50191353a3d97a1618b2e2ca8b3665f85de87c99aa31685fe3a38202624813e3b8821e85499913a3c5fe31685862cb8b3608381863b8869a001813e3a39892288820a03099722fbcbee11b61f72cc8b2a59b61f32cb8b321f461ef65e8b2e2cd8202624a1ea189998d87acb2e2cc8b36879d44a59781ba45f61e3537999a60ba1e233d997d878c5d266861df3228ba5876c14207e61d72ca8b360f89921874d4de60b85c666861cf02a8bea11b4cdb2cb8b3233661cb08f9921336cc7a3028cd9871c15233461c32ca952586fc34a0f854df10b8b322ca9561505cb362ca9415501cb2e2cd940606e94dd86ed3121fe951186dc21e45261b302b81f9452cb2a45261af29e8a7e2a08a5e61561ab04f85fa3b8cee21a661a73029ee5868c066106619f2cb8b3605480c20825a5b6969a9e69084e2661619b2b18d8d696e19a69684ea65f619b13684f6666619769299fa18a9a69747cc6e16e9f193b8cee21525cb71998579729dca672d873e7475ca71cb872a72961932ae83ce52e618f2ae83d20d1618b341870d841c07608ea105861c9a226a9765860cc62324617f2338bc20208879785ca1e7859b1173eca9673e5f972ee9f9585ecc6e2f485c232641ab16f808a06a617785d87961e6924d85dd2861e794f585cc64e15e5b6b1a888296d5db6a7499cf21339b556dae17212d84e66da61736e284ba755616f007803a0665d7b75e858e1689d0575edd161659d79740cc7a4d55c0f16785967035c3370c85ae740616b1d7a1670a58715858e16216785ae742616370e8596705615f0908272263615b00580360b66157762859e715615324e89f1853c33e047614b01fa1472f48451850c6b620a613f0ed83a584ec662127613705b823584cc6be20a53ab2728b41467cbda113510b442817605a919d442d10a05c93a984be12a20492f605a912984ad3b605a91a150fc812203943d053c14e7ea6127193a12331e8575847c0fa012611b1468449845c14e8318199844cbd2113610f02182e107acdba36f8d6a4cd41df07a81de012610b023a107050819d840c0920268a3183fcb862e48ccd83ecb6e33360f70d887da0dc857983cc40e102836240e4acb3918f0a3908b2606e88822958aca25b60ef3309e0183acbca34e60e72a88b12836ca2e8369261838c36a0f760df4988a2e0a5a0db02582d5835cae22b987dd834c77e12a60cf26f816e7115c2f0df9c2d832cb7e31060c7021808e28c60c35678dbd)) (q (ReplayFast.packedGroup 6 0x7a18bd23058ba564ad9722bb8af266187da666a1f20018c6e15e803e1be840a29e8a7e1b1992a2f4851e2e99e86305599b00193425f687466c15987001998565cc00665c9987108857631b9abd65cc0061b18d7a09d826a4d08af22bb8eca1f698121d097da31b857a0099872470853161cc4aa2da8c955f6d7da61c59332cb8b36878592b001985e4d04eb30528eb1648c59668a4c873218ba53cbd93a16899210fdc3f63cb59136af882268385966639903022a145630c58e63058f30528571636cbc6632c08a11457cb13984b65f258c36af882268358ab61485ae661588316a9a49617d82a16b9921611cbfe127582f6179846168982d617c5ae16a997d60dc35e53358232ca8b360f9810e0f8580f2f1980d604cb2a2a08b36297a1bd603c5225f9c07e114554f145954d5f6c5ae668514345099865f984ee6a757b32df8c99001c0065ec86a24524b5b157855a1248b5a12957c30189e25137c4de5f0997e13997d95f0c4f213697c1137da4266184de5f9580723581255ecc82a5ec44932e1849201257b30018af22bb8f9e2cc93ce1fe970d5b9cb32426564b2cc8b3659285c71719481592cb325b8554f2ff951f02d84a517eced278444232cc8b3617e842227c54df302849d522cdf63af541718b9a0d334c4ae6ab84ea1399af23349811501c4ae62d989213a84e66328cd25ec517345c863a18898a145cd89a18b99b1001c006452474b29f8a821e4462b0308499001c00620a45fb2cc970d001c0062cb8b322cd87d287d914a1af820263698d216e98a218a98bd001c0061d285fa1d289f13c9d64a06e91711d2c74a0018b2e2cc8f26683862e1879ac6673948a6af4f2716e9abd1d2c0062cb8b321d2863e18987d268c85ba6bf474b00189f217ec6be87a400700185fa20a89f1183cb322cd944a63c963517ec74a18385fa683474b692862667e4007001874a3c94ecb2bc8aee3b2514345084fe1399999450d80613a97c144dcbfe2d84f27696914244d9a4212d84e63c9514369684ae65f998613084f265c8cd25f0513712b84b213684de6718cd25f94f2712b9a5a66e8cd25f64ee302d84a13a3c0b6126474b00185c216c874a67a9a626a984ae13c84f660380b61288bfe6ba4cd302d88cb2ff84a11d2da621309aa5027c8ca0549a4e1494007452a14253780062bc8aee02787da1bb852e334837e640874a6b34cd35378aee2bc809e1f686ee14b87de1ed8006161871a2028eb679da1a266385c26af452f2cc8b3650794e6206950d027d4de17d914a2cb8b36027852e84c820244d940662f452f17d8b322cd852e62f941e2cb81b6070a132450452f2cb8b3608081521af8cd214b9ac517dcb326179416205951d027d4de4528b2e2cc8b3602786be08087d217d985e184c612628863e68c461318a862663645f72cd8b2e0809a0e62fa1fa6b1409f537800605985862cb8b3617685e23b885f6683809e3a3820e501820262f409f2cb8b3217f85f20279ac517dcb2e2cc985e17d860218499b25229a313b8cb2e2cc9a4a67e985e186a19652299b93a3c69a3a19e9a29f8a5e683813a3b88f2631687c26b19a7e3a387421d19902362837e4ca54df6da9149119df461194547537852f14b8612151452f14b9a49537d8da6b1860e69a514b2cc8b2a5d54d7b2ca8b360f94b631288b5b00c8ba527ccb3259448cb197a19d19cc0a62fb45c7204970d151c5ee18f863662aa19e66e452f17b861618298be86799cd108c81652043f330284a108ecb2e2cd824e08040c71db8469027d48a673400719c94de161871a2cb8b3200186825b980c6016841a3938e527979e9a3a2809e08e85ea61e8e8e61a983617b87d108ec58600196e6031871a19c805a1068e4e7978e523a294de7a6809e171823a17b8b2e2cc87d20fc441f02984710fcc58600196e6031871a19c805a1068e4e7978e523a294de7a6809e1719afd08ec69a2cb8b36083821a08e82021999afd08ec8ca636409f03586820fc858617785da08e841e2d684223a3852e0278c623a38b2e2cc8b2a3318be66088f2e33e99da24e992a09b89f1027ce8e0358b2e29e8b2a297809e452819208f824623a9952861954d027c20e08a8b362cb814207e809e3188b322ca8cc62f9846e676893a82d442367c80a611b8b6210885452d6cb2e2cd8b5a05080c207e820e1a64b5b64498da35e84231ef9ac5107cb2e2cc9a323a39a223cb99b2522866a628821a1a6423b2cb8b3617b823a050820a08080c208f992a17c9931031d6e6001868219c94de1c6842217780c6176423b17b8b2e2cc823a522841e62885f2626441f17e860666c423b68c85fa63640c716180c668c9812620858608e98da2d699f201d8b2e2ca841e6bc8cfa8549add107c0b61458126235a1b66b7423b2cb8b3608e40c72cb8b363a380c66889806107823a632441f3a38b5a64499e1031cbb21078e4e7a698c25f480c65ec8d7a1ef97ed031cb2e2cc8b2a33e87d2031893a091a0b5630cb2e) (ReplayFast.packedGroup 6 0x302a1394eacb164ea57ef0bfa13d5f4cc7a85c41ab05281a95f2c07e84656e72ad9bad257c66225743eb2a883e95b6c3c67f1565f1d39e6d592cc0633356470c1a18d121c6ee10e843612149070f49e19055cb0e055890525ac8f625a55d71d787523418d35505c0de826540728188462b18d562a45173210884a7a9514b2a88b1228b4d172128b922118b862758d162635143210884a2c589e2252513721088462e18b762ac89e623688de0458c453e0c1763e05037355a1993e6c8422e68b762ab8a3228b82ce34e4f3f278894d3cbc84a2e48b9a281804600f837635ecdaa2c34d170758cca2624cdb3328999334c0222dd8c9b146845131cccae40d4c677039c312fec9ba73e49f32cc8a062118d6e27c4a831479b8529fc51e6364a7b2aa8a31297cac6281884635789f30c18a911ebc2fe3b1474b18b8ba51bcc3161e446b716e8c99151c546419462f43590da32990661fe8ff5189cabe81046130c78a91183cac66eb45f71478d81151cca6436452f11686b6115452741f885242244df42d90a621490d1122c14a3cf44871e084861229e4678b87d9120e1823248c6636c44232a782a67e143eb2c48a3109de03a0a380120b5425f30a9ff908ecbf231c8ba503ccab681b409f0548c7a72d400700181ae20a400706b80064d0823a60b809e14b8f2e09784dd027c1ae001934208e982e03c809e87041070238bce79940f306b80064d0823a60b810665f859667e80f2698410706b80064d0823a60b8106163997a03c99a1041c006168934103cceca208409f06b80064d0823a3cb81ae001934208e80f202781066088a822978d7a0d341072ca8b360fa8f2d03cd64a09d409f02785f61be86f603c840e08e81ae2bc8aee1f7814a15a96e60128422041848214944230128ba602181061d78bbe14e409f08e800606b8af22bb87de27c9d02027854503cc23a001934206b8af22bb80f2149847e030827610889f21f787ae151452f08e80064d081ae35e8f2d09dd98e1689a4908ec27614b823a608981108ec74218380064d08af22bb8a7e2a087e217d878a592823a68345f7001934206b85f5183c74e1d0827610e8402001934206b860e184857e31b9b05184ca7e2bb8d162a0803e0529b0631b85762e984821e3964a6209859183caee1d08af21f6452f06b80064d0852e65a874617dcaf22bb87da29f8a821e2964a6309a4909dc0064d081ae09d8452022809201f981214bd93a16a982909dcbd22f69b0508ec59e61641af08e81ae0018af22bb8b322ca914a1aa852e09d87de644961109dda8e1aa80062cc8b2a19199ce09d956114bc1ae452823a001852e1aa86b22cb8b322cd9a0e616859e3c5943a45a960206e8f9a09d9a8d14bc6aa1ac8b2e2cc8b36192864662f99ce6a38276454955606e941d09dc4d212d84ce6ad998e60397ed08ed14a06b86b208e8af22bb82763b287de19286462cb8b322ca8b3652a91ee5e596f206e989a1db98b509dc6b22cb8b322ca8b3652a91ee2fe97965bc81ba1d2865219198a108ecaf22bb8b322ca853e1f7820b1ef972106bc0062cb8af22bb8b3209d852e57587de108860e1d2820a06b86c214087d2184823a87a8596624423b2cb8b321f4861287a98a106bc00614b8af22bb82761f78422183874a082840629f8a821e286f257585f608e94061899a0665e84e664884ea5f49a2206b8bba44d46272bc8aee1f786262cc87be591423b14b8af22bb82761f785f6001860e1d28a7e2a0878a5758a7a1d1823a1148bd26c1423b022807e08e862e33484fe1679851334c59e5eb462f167986908ed7d268884fe681420b2cb8b3608e82021b085f60829ee67c48b6a1149141183cb322cd860e64a9b9e20596d9082cb2e2cd8012005820914bc52e2cb8b3662f8202095994514bc52e09d800687da1f25059a32187859e16599f261e99aa6bf8502640452f09d80062cc958e06c8a7e2cc8a5e87c852e18b91726818cd23639615334cbfe1448a7a1288f1665e80b613997d114bda3218799f214b8a7a14499aa3348f1529ecbfe1408bc61148012128452f2cb8a7e2cd8a5e36395fe070943509dc0062bb8cda7478c6e87c857683d857a3b286fa009801600f814a29e827666398be6b1985a16b852e18e9872673452f2cc958d09dc006336a1f231b85762bba0f61be857a005803e29e814a74795d609d989216b981909dccda87c800631b857a05285762bba0f61be801600f8a7a575852e18f827514bd87a16b99a909dd5d60018cda87c8c6e15d8aee83d86fa15e801600f8a7a05280263b2988a2cb8b3287a965e8278962617852e12682760a098aa5f2999129ecbd229e97db1478451336d7da6af98d287d863e18c9afe33699e95f6dabe575988a0018b2e2cd81527c6820208299322dba09e00484525f655d70018b3256380062cc8b3650e80062cc881620695d63b295b964acb322cd860e6e79465622c00665c992a74099326519962622863e27c4a7b31b840a29e8a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x865c0ce12851df03c91dd748ca7629683496d4cbba360418b062819601251c70e99b520eb51473558dbd43bc65e2ff9ee5321ca062828af62be8c852dfcb7e45180e603691c52dfd0ee4ae44672ae8b510c2cb7e31240cb0c284a60328a91109c4661095cbb26689ed1cbc5c2603472b1cb873e1ca9cb91cbdcae1cb9d21861c026005811d860c02600584a2156845185ccbb2109441f1da841d842c4b61096107842a106237616b2c283ad853c3c28245f572799f55531ca9e53148af33788ad7e7c3d25fd4f033c082060d59f9d60ac9d660a42b30a282b1648e14e64889f9222c88a239615300f8022068614f2af8ab627e61477b284562f188e5107de5e389841e2d986e9150c5427a4846950bc3b60bf8d5650b5b431009b42115613f01f8bc6115613b05485710b8ca0e28082e182bcd061c25a4b1d39a490fdcbae0fd9c172158eda3994a5382b9c15291ca4629488b128dcaae28d40c713080c576ccc7e15f5d2f74b9d221cc9db174bc71e1ca9d2d654d94e6548b0d7d2cd5e7d2611b35b8aaa81a6117118864183dc98a264889607d60b73518a7a34e417b018837e05e40ab02a860611b5d137449d261329ce982bc5a216b9c49705dd1a16a9c156dccc7e15d497323d89a606f897277f9b71505c2920b54ad72808a0a3514a4b2709415259ca4a2598ad560ac1d260a83c22b78ae62638a8a0e8603723d89a606e816e0d5a035827c8a62154c8332085794d1d3461d6609b2ad8b4a2b88c11681c1a639a4d671e08b823599a0561cc306357987181bcc3230993357f2cf020819fc97f1c1ba0818f0236f8caa7f1402f00b803a07d4f5b3498aaa3d6582b0f098294d4ca964d44b5b1018b59121c4021216063280a1150adc59e0ad4acb26b8ac9810cd6e32e5f4f2a69f4d76dddb6253603b30f88e580ac746803cd063515eb72989eb5596c1ba06d9659392c1ba3928971802d93a1f660033028ccd7fecbda35155373568d8d451d14603795357fdcc263635ff32f28d457fad14e037953964eca0e282870d548c8fa64e54db53681c2548433703683357f8caaa4bf43371e783357f7c03200f884607d898d65ac08a65a5fd720596c562fc90205853474d18751219c40e62f41ef2198a31078c1e207b5fcb06e9fc77f88a5225d5fa706d9415271c8fa271a019564cba678b95917e7c8f606e9fe97dfc81a0d59f217ddca667fc5f630a98a1d7d4c01e01082d5243c90e27f5ef32f39ef17d1c0920b853972149395720c6a67205ea71bba0a979bc4421765e6b1318671799c40e1028361794c0c21295e272f38bca28b47770bd881a3d784621dd5deb02182d9392cf0e392838976dcbce3255d8310b85561775cdb2e58c95352c8823524d233489fa572dcc9e7365c9f02b8049720c5561765c3305b88523d25c0f800894d0d0c10a0b183416e7c9368035abf38e82310e4dabe0e45b432dd804910acbb210a51fb47e842e47d5b07831819d6bfcd6e1e45afb2728b456bccaba2d1486321891496baca327dd92616b7c556835596b16f996921bcbce21b527306d81ba49c58b72ac98b552fcaa252f5ad72ac888627388dd6b3cdfa08c5ac72209fc90b9c9ce2218ab20b98e7d378cdee3785abf38e822d6adccb236c496f2c988f606e89a625b838a2928ad638f58b72738b41310cbba31055d71d78bca57549a326881c262d5aaf26881c20e69fb662d5aa704588e96a7c08a6515a8f2daa02969fc73e74b59bb2da99b935ecb9a2e4884a35e5a732e184a1336cb862118b922128cd969ad6f2206966d698c51a6645a5b16e8c9d492c0ae07d50ef49280e243b5a570269ff5693cb6e2df8c45692c0921155a43024997168ce16a1d55a2b05081f5688c2961c45a1b126849e032877d683caa252f9f7e0fa5a0712880ca1e259fb100840a17659136448b4967cc8c27d459eb0a587d9678cd9e1f759db06d868e08b59cf2f48455671cc6e32459bb2df8c9166cc6a220959ab2998a6a1e2488f223810223959a302b811d663d98e736599b2db8b8e34d59932f685ca632598f727832a6d0598779a880965fcd6e36f45d31748c9d634cd06634597b31b857565ccbd2116596b05281a1658c5621f759472f6845564ec89626641ef07b804964ad92a14e5933205983564adfd604859232399fde23859132999fb9634cbda34e58c32cc8d9e79487dd2a9d2622a99f6162fc4021d458b732ba0ad62ac01200581f539fcab22738e7d25bc8f606e838a7ed896d628d43a58081ba45a589b746859675f58936b98ce66be588b71e859672047bf1ef9d8a1f09db51efc7be1ee9d81063c8462818a91061c1860638049620c65636c587b299a00961cc40e101878d61aca7228287121e3585f23a88de616cbc27bc49ff27f8ad5614c75e1d48d061c549d307589d27e7582f35b8d621c3582b2758b462988a6a2638b060e84b631018b61572ca965724e632a58e611adcc6e1ad44931018491608c07a853581b0bda061501cb325015813) (ReplayFast.packedGroup 6 0x49a8ab257996da50d882a1a095fe26a934e56d879e3c586c21aa916638880de32b9acd4d3ca6a2999f5a65f87923668656800502709d86de20a8b4a2c5935a32795f2409916682486c273852e72c59f9d49bc16e6f1525f0f58835496c9d6119516b8409e61457c6de7cd8a162d3515b2a7902b03795dd3b9dace57f4e632ae93a909dd3421b78e6209d83d27e789062c58ee658295f64d786de327902645aa09257aa0267e050270839a053b9c6de22fc3d282643930d581b60e442771b7827682686de2ad82762d28b167dc899e786935e49b95f65828a9a7d88f1e3be88be45a9e1605b8ad224748bf1b79e1a58282a62a68ab62d28b1657d9f7282489d657a9f8658042773988a1634b8ee609d935e20095a509dca1634b8d1a34986de7cd8b1228083c62ad8b2a3558d8e09d88be0079f5268348bf1b78a1634b8b2a0f18a022c49f363498d1a2ad8d56363827603c804600882d6683427735588be2308c2682d9f5209d828e81080220b54ee71b78a167cd899e3988d2e0f183d62ad8cd64ea9422329902640a8ee656687ee5704ee71b78ab63558d8e3068a9e0378ee64b9934e0bb95dd40acca645687ee4575027329925a1fb925d3b9c6de2ad8d563638c1a3b9902640a80f13b9ca9e7848ee67f194261fa9429508d35e49b916a50e95a657a96022a780de0a89fcd398c6de2ad96e63a68d824d795ba3068e6230f95ea508926e0bc8a9e57283d60f18a1645a943a2c49e8227080de577a1c9572c6de2ad9f727868b4a5828b160a995f6572842203796022759169508c6de5b98d823988c3e57a83d27e789067dc8b16582899e50895f5398c6de5b98ab63618d5a3608c1a3a695ba6d98f16573960a57883d27e7a18e7dc834e2c5829e26780d623595f639895e9578c6de2ad926e1e78a162d28b1672d55cf7cd914a2f088c231247e7192a1390d4c3521f946df1b7961156ce1661c5875e00697d92a0ca821d555a301e9fc1562ce3a29251030f2910104bc12e53054df01795890e4c68e05b83911b7c6de583503328c902f34b82d51e5c032011831e06346df1b78d561f587965379341408caaa3634cbb037888206f89ae08c9dfe25d46df40c902e355902232e8b6a2e095a23518aaa3638c2a2fc8dc284686dd568d34234b8796537ca1620b4cbb40c902e35594de34a8cb9537cca656887ee573543375584e275147975838d56866902e40c9df62ef91611b7cf1656c95ce38895a282b876211887961b794de75352672778955458cd56451a0762ea5023408903240b960e35599e1408d16235b997e563934240c960e846a19e2858a6a4088835458d02e40c95b249982f24d0960e3298d565739146867a07e32a8abe2aa95fa5788a16825883650c86b20d788128049161537cb32537a1b268643370bc8335127c49e5378c0e36f61cf03982a63985ce33139e567385acf06e9fca6b361cb4ea9601870c6560fc441f0a2841d80cc122734c026066557714495754f7e0326fe52071659cd1326c07e32650eb0ca90e343a817205d90e143ad0ea05a9205475d1d605a81724f760331679cd1475d1d605d91150aec2ba735c586327434716181a50aec5860ae83430699bf90aedcd21649cd503ec2fe0d0957a0d3834627b80fa0aea03186fc69e176601b2ac89ce822a019291c3d220b439727095c606d8dfa38082063b48a460e561b722089ae25d61b32be9ffd845da3e68e876a66d4a1b0a98a197c2c3d678f564b2c48aa234b914a5929f0956fcad256f5e170a98a9a7855fe334b9fe182ec0760488026067609f2c589ca253606f0a9838167cd9f236044670f38465788c65a1b454233609df63069421042c10a0d24a3734b8a356adc3621f7836e8625a4b0a79b1138acf0238a59e32b1a19d073c1ce82e587b2af8d566eb8d8e34a8d1e81b9ab5592cbc235f563b2f69a4a0d8a0d61d18d067b2a0b558bcbda69247071d08705563c40e1018781562cbae82755870da99e1560cb6611c557f3578ac67a38d862efa00d55ec11a788556b1a1a115508d87a7dd829e0358e614ccde7231b815a15f5257103840a1f9515746d868e5934edf1499075060cede0604c5f2da8c5d1dcd63a510881258b461b1f1861a1dc962931dca9231d9649388d586388925656383d24d04e235618e224d04ec3357881d388c32256383d60f18a1645594224cc9f360bb957a562956a0c8958e2859f3626793320f194220d582ee0f591562ad8a9e0378ec22728e2255f556b4cc83225638a160a782a252f8d2e55a4ec345580de2a782ee560a03e5778aca3068ec155ed57a27389da560a03655f558f562a09a56343a309a82420e85cbf006871569fda7e72f61af1478eed80bc51e31259630129e46658601322089ae06ea02d7aee19a2ef860d6bec9b27f243b30ec9eb9479c3ba11951e32e98c4678b8d1e1bea0110eac3c60ea51df35787893e2cb166be4f874788f8a3e191de479619f36f9bae2ea8d8e32f8bbe4cd4e973578e95)) (q (ReplayFast.packedGroup 6 0x509c59668954232808a0e77a52ab63f832a5fa526f63b832a5f5441f1078ddd471dc4a1679d7d45cc5a666751432f28ad544dcb6a2db8cc9437ce3a57150d300c803e07d439326f839100ac02a00d81f5433ccca1de9f693efda7e1cd873272b4e6339883d919ccc5a18886727a48549089c05208980e9143c50e3ef50a376a8cde7694c730daa045293c69231c49673678cb50fdca4e259405f01783f5286ca9a286506f3559eb9406ca0e406506b1709efd414cc62470504b2a69f61405c84a4054cdb336818d345cd160634a7f1728a7d320c5d6640415f0578c813d6cb1a3d6502b45c818d125d58e1254d7b2818d79408c372630501b29d9869405dfde063500b3568bfe8664fff2da8b823568c2a4088d453fec2ee40a448f12387913fcca523f4c5ea09d40ef0ca80ed3efc0b68704fa319aa1a5135dd261359ce907bcb1a07b4f033e88f0274484c21349d153e8cfa250c84da13a9d493e8dcea73984f673c4f0312c84be3c04f93199a1c53e0c69e7604f7705a8f813dacaba0f64c7305a822d241d7ee2b99f9d11eca2e1d38a31108c36a7ee8a8e47141cf241902d063c18e073842211e900a3299019063cc720638fd2426418f31c8422329862e3da82ea0bd818e4124f6b31c8422329862e3ff8ff23da9f0a7e78f923ef902e38d90d13dac8422e48b762c48b1642d8c9280d8f920f5a0921379cdd39ac3d68244c7311e906e18b842211e905207388be3f88fa24aa902e2b8905e7c28e363dd45472a68e3e7879f61073c1ce108862e15196da3e485462dd8b920f19e3e2c58c92008803e06796da3fe8e6a3ff454711e8c71073c42211e854611e81ce31cd09a3299051073c3c22dd8b922ad94ba324847a3fc88422e196da41b8cc68248f6a0738c727734ffb42d96da41f4fd3329842125dc23233989753f0cc1e7844f8f2c68a79108c4223e38fbb18b8f9b210884a2e48b7627891422c58fc2253442318b84223e383ce44d90a242c88422e48b763e68c927e090cd3e5c2ee0d58fd1108cff23e3862e3fe8fba42c909244d90a210890a64334f8f42490d600c803e3e381fa5b690dd3e3cff211e906a3e390d649b8f963ee8ffa0ea90160bb83560e28e463c2a03643790b23359e024288caa86d526f06c81ba40583ab0da83a93e5c62e3fc926e405803200f81fa50994223fe8f8e008803e3e590b1509c3d2424526f11e906a21f90d53e5c19e3e550a70f59e1911ec47a1fe8ff93fbc3d68234fc30648c953dac3c28239e1a1374e4b0fa965e452447711d831685a4b230378b222af90752c8c84221180d6037a03a41d49ff858827511ec62e392847a27f9f9e2c588be42d49ff11e9f9e2b997ee2ca8a5e3fc8b2223d8f6a22f8ffe0d689fe38f901a7f990493e5c1ba49b4f6b24188be434447b11e8f6a1fe8fc13dace4a5b687fa3ff4e4b1fe8fe911ecff211e8fee39287fa3e54e4b42988f650982ee0d783862ad8b2a35592aa1e58ae265f8b4232a899e3928f69509c35e25b8f91429d02e0e183d67c2a0922b892aa4298fbd4aacab62ca8d567d68795429cffe43484224294fef0d78faa25b8f7e1ed909a3558baa36f8ae232a902e7d592aa422496f0bb896d11ec35e0e187b63fc803e00c942608381ba07e8fee11e8faa0bb89b280f8e463c28e06335942911ecb162ad8b2a2e48a06011803e2e18b76335837635e8d561e5997e363a0fe31286aa850847a15f866d509d4263fbc7fa3fb54272ad8b1650d94263df54372c59e3e0f58f6b1fe8f6950ad07622080de25d8cee08c54272788b41508cb165fd503321080220118aaa2c6903228b502f210802201183ea40b9149063cd5e06353bf2aa8d2e28e4ef734b8ef542fcaae28c4f9b2c48f993fccff242f4ef72ab8ef5063cb2a2ad818d481c52284f50c32e68b76351860d415d2067334ff33fc90c21fe9055430cca6430535f2e88b762e48b861d24aef2be8aee2a4534f5d18cae594515b0bb91594aac96a4ef934e4aa496b220885225a534f10887fa5be526b2f6a029459c5b23264efb2728b4d246cefa246515f77b9b85409ddd6782811d3c0c4b6767497b25e87d13bdc2ce28e4ee70b39fe12b3c65a1b34a570bba0351b7c3167d2427709d86dd260c0de06e95de2608c1a3638d4e2b28a562b3a03d38ac35638a9b11388ca9e53546df58586de4d0491f23d89a63c0816e3bd891d1b7ce2209d86de3b991660f5a08e72d4ee709d86de5b694363888ee62c59f9e457926a27295fe4098cd6579502706e82ee2709ac65314ee708382763888c9e57c935a069816e7134e231b790260f48a167cd899e20a83d61a096da09d94364d6916649a934e38886aa3c5879e03695b635b997e81f8caa3b9534f0bb83561b781b60e28e463818a4a67695e605b8cd657c502720a86de5b68276786960650d90262998ab22ae9fba579926a574835e4d3a07e38888160e6916682386c257c935a3c59e5626da1cd0e6c2ee06d958a0e6534f09d86de4098aba) (ReplayFast.packedGroup 6 0x1bb895e16485aa0ac45932828a0681945432828a0e29c8a7684887160fec6621e442b314a8f023c5421f0fe840e087859214f868205982b21ec84a233d99090acc54205988720fe840e087853e1a087460ac842e17884a20df9af62968a7236284f64ca48730fe840e087853e1a081660ac85e21288cf66a64543164853e1504067019806263840832808a6e296808121bc4f666040837bc886e02088e91b6c9126b445431a0816650c43fb0fe871a63d8f4669e421f0fe85421c68f4669e871a3d1859204e9a8a6b0821e39e9e7611c998a1d19ac9150c13a16499160878e7a79d83fa63d871a63e8472638874664643fb14f8afe2be86da1f087e20fe854217cccee64545431f08afe0598afa14f86da1f883fa63e88661d6859204e868221c8be62fc8c0a64298e613d85f21da854121cc7221ecc5e209d43fb164813a14f8682059871a0df933e176842e4c383fa1a1817a52288091c8ca0a281a0511baca7229d87891b9c4ca66545ff111827511cc06613684190acc59209d421f17f983d015cbda002cd8e3504003002997621c91fa002997621c8b5663a99fe1c8800212b9a021b988721c680ee67d800a65d84020ca97ce50d8506148989e66b9a1e1da8dc619a40031c884ae08798ea67f828a68088721c6805666b876a1e98ea23a99e5e3898e121ba82b22d9800211c40571c884ae08799fe63a9a0221c871a002997614197ce01582b23758eae1ec472300299761c886e53ccc7661ee99863cc421f1b9800a65d821e1c8cc82689421f002997621c842e63a8afa2bf87e267f9a021b98a7629682761fc87221da99ae141850a5f3834a68789620ca821e4a6472321c84ae680871a7ac8f311b9c00a65d919e03b99f621c8a7229d9a021c886e613099ae553878a2d5c74668d46e74d6983a21c800a65d8afe2be86e663a837e68d874667f87e22d5930d1b9c00a65d919e01f86e51c8c00a65d919e01f8a02283872203b99f66809a1e13d935a60e8a7229698ea0df8d8e4ca535b46780ee67d983a16a8872002997629c8a5a10b8506148943a63a837e53187463629359531d9ae6808a7229d99fe1e3876a4ce543b66b9a02002997629c8a76296874e1d08d8a67f878e1da95b550ac42e09d519f21c800a65d919e47ec74e68d519f5f380ee67d9a0213c983a16a8872002997629d8a5a63a834a0df86170ca91f9182c61618284c67c05053130876a540424b09299a1377c4f286e49632808a6e29688e623a8936695473b2808a0e7d1441f2bf8afa1f740ef0029976258873a5f3800a65d8afe2be8a762969a3659798ea03b9992467983a1d1837e67f87e2680834a0ca8b5647f40ef1ce97ce002997668d965e63a805612b850214799ae6809a1e0298bea1079a1222980ee3779e5e11c87621da9ed267f441f029800a65d965e63a80562808e167cc889e1c6874603b841e67f4b571ee9a091cec00a65d873a258c5ce689473b00299763268bda68d466b2fa80a9185c60a79a45172b68a5a2d044a32fc84a1101cada296827209a8b45087ca02414405f229805d01bc2822d0405b09a83ed002da02104800a66b84062d5896267d85a2136942a2ff805a3968e523738e8a01b869a17b821e627861668b943a128ca0a2818bba813421f2ff8a021ce9ee61d885161e997ce0c8832a63a992e50885da285406f67d821e62780c201b866a33b9a2d087c20e085821a087983a5f39a1601d80b6145980501bcbfe12884aa14587625f387a608883220ca806e60e405b25899f613685a22d5805a106542b25899f6168841250a943b177827550ad42a6875433176827550ac96267d800a66b84062828a063399a2e68d8c0a814496300299ae1018a0a281896268b8c0a6898c622e98bca68d54273188ccd258ccaa00299ae2bd8a6e258899a7c49425258d42a32a896200299ae2be8a722968db250c8ee22ff9a1e36384ea559543332a8afa29c8db225897ce139955632b94e550ac00a66b8512509ccde687496325886b21a88afe2be800a66b8a7619483ae6278a6e2bd86562669a2e29c988262885ae509983a33a9a16174c93a174496300299ae2bf8afa29d86520eb989e29b8af6195899a68b8a7262094825d1992e25881ba685828246e505322788a622a9a126e79a152d5c71a21cda364509a251c8c2da0cf992d1b8ca02283807a50a445f2bd8a022b69c0e21c406f50898e9002c4b61178a0229c8a761e486e20028e66394806e2ed8bb26849a26687810660ea1a21618c9e414893268b8cea685406f0028e663948a7229d845e1e486e2842805b013805a01b97ce63a86e750c992d002ca7229d845e1e486e2682876e12d8a020028e2639386e67ca84726878b5684280720169a1285f97cd1b9c4b62808002029a10a85c97ce2ed9a1e85f9a111b8c71a1c8993a67f400b682876e29c8a76117879212d8afe2be8a0a28387321f7871667f87ba1b886e6002958150dc0762818a0e0509c9d50cca02283942b0cf82d9))) (q (q (ReplayFast.packedGroup 5 0x25544731028a0a2818c6e2f48ba50fecbfe0fe84f213e9a990fecbfe0fe980213d97e10fecbfe2da84ae087800201f84521709ae613d9aa10acc2b22ff990a13d98f90acc21e00082b212b83fa5ed84f263e43fb1028a06283807e02d804a8608bd264342b31028a0a28198e2138990a2ff990e031cc6e6ea40ab03180aa63e40c70ac837e031821e000840a1a0809e0598f9217a84a202a806616187b616483fa180871a20284723ad460312c86e50fec71a0fe996e1bf8419164cc0a1c8875d0fec4ae3e886010acc37e0fe8592031821e0008682059866a17a82b119ac40a128875e1c88c0a180d96e13899dd164c5aa031806602a871a62c8dd237c847379da1a266043fb02a80c601985aa087800210283fa12c871a1068e523a2887262c43fb16a8682059988e3748df228883fa66584ca19a43fb1288fd1031c0aa63e821e000868228085aa0df80c6027934262c8826085910228540c71709aa102ac5aa02a821e0008c7a1028a0a28180c630286622e9843a1118bda604959684840c702a821e0008c7a1028a0a28180c62e9843a1118bc611b8f15031c0aa08780021c683fa1ed80c6639895e0df80623af8df6374989602785c267940c70fe8bf202a827611b821e000840a1c68a0628385c210b8442158855601280c602b847214ac37e64344732968a760d2930247d86024aa40c71ed990e181837e3af930237d860203143fb08780023e48bf22f98b6a02a840a2828a062838a7229d87921c583fa10ba1223ca847266f99ca1d987ba56a44732828a0e1c584721db95b911cda7a63f876a0df93390feca7229d879211b821e000871a3c585c211084726ae8f161028a06283876e18094d20fe855a28944732828a0e29c8a761e4871666f99ca1d987ba53f446f13084f667743fb29d8afe0eb8a0211b8e6639b9e5e37b8dce3a180c61db869a4c295061e98e3650340c763f97c262e40ab087800231e840a1a0816628382b2161875e17a85921c88be6302852a3c080c661483fa02a40c71d4871a1ed86ee0318472638996e662837e1db9309031ce4e3969e5e3ae895e031860663f40c718080c5257d8e6181c37e20240ab1a0821e000840a31e875e16482b205985ea1c88c0a3c0852a2f98586019871a2838f92614876218184723938e5e7978df625780aa374837e639495f3d398c5181d8e2623996e0df86064c043fb29c8a760fe48731819ec5150ca761e442b3087800231e840a1a087521d78542) (ReplayFast.packedGroup 4 0x17c871a0038136019813e0a2841a3968eba02887b618140a31c6821e00080aa003813e04d80660a2841a3939e5e3968eba3948e8a0288c6e3978df6792858204c82b208581790acc0aa33b98d5028c2762828a0e17b85567b18cf633b98d66bb865e028837e67b9ac22f9880a11a87ba1d887166a1428b04d80aa33b99a504fc1360878002161917204f8bba7aa413f04d80aa16999a6339999504dc13e02a8136624413f0598136164800e16a813e64386da0df9ad20ac85220a242b36029d221859aa104fc00e04d85aa0598ada2bd8592256813d0a2ca024c888526b688d64c5413f14a931a10b934904dc21e018d06a000400f08780020188136031800e12c84c2660413700384c26a8406300384c26a8858600384c612c84c212b998285297e1003c5aa00399e6018821e00080c71708275018c00e65b84da670400f087800200380622ff80a203184da6a840c72ff999e028c40a2828a060314063003806221b9995018c4da1389a99003c21e00083fa0ac84ae00385aa11c840a17fa1826028a06283807e04f400f11c84ae13c84fa6ac837e16a8062059874669d9a9a0ff828a43b859262c9a9204d80a2374883e00345932bd8a022b69a5638588c2)) (ReplayFast.packedGroup 0 0x28c6da6b6400f04d813e1a081663f480aa))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,114357),(2,2273371579292720408756),(3,14524141822477),(10,11978433962127),(11,11979107934351),(21,2273371579291108731045),(22,7894517286252685),(23,3699591022661129),(24,31864998442),(25,14521860102661),(27,7931631042380433),(32,8354667478227141),(39,32123213455),(40,8318039591262733),(49,31854512684),(50,2273100658525699920039),(59,28366427178),(60,17556945863842),(62,267901344633604298373859193488),(65,31865277069),(66,7611458537465989),(74,13766483845257),(75,10033394724647446),(83,2309849960698873192589),(85,2310156276534588028047),(86,4511425704497862283),(87,27291900075),(96,5857356555278881796),(97,3500891359399975558),(98,3699789372880132742),(99,105667),(105,27425579149),(106,27425327757),(107,58550961),(113,3500961728144154244),(115,17141404632769),(118,3500961729889246852),(119,3735817413582200452),(120,3735818307338051204),(121,1792492405704369972356),(122,17555470255266),(123,14872049166469),(128,14179607584911),(129,211743),(130,17484860653099),(137,4758656093816885766),(142,4530145099213014178),(146,5922058785329796),(151,4494115958587740834),(157,88108),(173,2106482312537493481997),(174,7189729393057837),(183,28501422229),(184,28367202948),(185,4187377981426866377),(192,17133872687239),(194,16180409634984),(195,6838365632402564),(198,8210557758951063),(204,9857679023157780),(205,9857678891561489),(208,8317553713684492),(209,27418237485),(212,2310084218940545655962),(216,49112234),(222,17075374771368),(226,19657937923086),(227,19662099985430),(228,2713463574772241),(229,1876070171072537096),(230,1317235756244677137),(232,6238580965450381),(233,21516596374),(234,15487835389582),(235,21381065870),(236,25140474513),(239,25950240401),(250,30254925972),(252,16447352950406),(253,28670940712474),(257,15490248680077),(261,11842739051140),(263,55408298),(264,4601566138550009496),(265,1025597568283200200196),(266,10281059185871364),(274,12392635386500),(275,15692245061797),(276,15691170269828),(277,15692244011652),(278,15692245060228),(279,7438223057164420),(281,30253593233),(283,8177296429310505),(284,16317441463973),(285,34273574542),(286,7755433906367141),(288,17556546373836),(289,6838643336762021),(290,16105368540813),(291,16936043634326),(292,8139638313653380),(293,2236279437563089458308),(294,12530342776454),(295,17547939893415),(296,16455825729186),(297,15829951401606),(298,15829952974470),(309,4185192337487710217),(311,8951426472576581),(323,32124522121),(325,59090640),(329,7473131878912581),(330,16246155262477),(331,8035323900938884),(336,33072967334),(337,38542785049),(338,10492233332577802),(339,32945591468),(340,66942647),(348,12805221734026),(349,16105367754923),(350,16103756617354),(351,16105367230090),(352,16105367754378),(354,33484826825),(356,8319551822711436),(369,8950049656045111),(372,31864480397),(381,17143945319077),(382,7587727005261271560),(383,30783392300),(386,3908838472032265),(387,34290919577),(388,595841864647957296680346758),(390,3357093644141876775),(393,33484804777),(394,12530342776463),(395,114883),(412,2001149307240846345),(429,16317171196587),(439,17135757513375),(440,28362222217),(442,55406258),(444,33065618591),(449,12806297307797),(450,16655125670067),(451,16654588274322),(452,16655125145234),(453,16655125669522),(458,16791486146613),(459,16317833628297),(462,28367211157),(466,8530729333014690),(476,3465321337369165358),(477,2127673134846066202),(478,17486885510315),(479,8142874722520726),(480,48063654),(481,34284598967),(485,4439367833563511960),(490,31871060013),(491,17132666303124),(492,16241463466028),(495,31722132539),(500,34154060974),(501,33484826837),(505,12805624387215),(519,33484810933),(520,31858448013),(533,11406618723912196),(534,34290903733),(535,30254932128),(536,16798347274957),(537,47531668),(541,15695473642116),(542,15696547383940),(543,30248091289),(546,8178677567555720),(547,8177644760814215),(550,213789),(555,1025382383210832628804),(558,4902736579635454472),(559,17556945863321),(562,16035036089990),(564,15696548432533),(568,15970888681608),(571,14315832778760),(577,30249664153),(579,7515317360938726413),(582,14958866050091020),(583,5439181568529),(596,16245767637132),(600,8177301155289736),(601,8987709010697890),(602,7570571696713),(603,2784860962304529),(604,1984368699292531217),(605,1579781056804517501475848),(606,17486880018094),(608,158090122471261836142235707780113),(609,32140282028),(610,16383207118022),(611,14321487285390),(612,16383207117966),(613,16383207115918),(614,16383071587470),(616,22962928639519),(625,31998188233),(628,14252096446097),(636,17552508808857),(639,16240926607500),(646,23376048437785),(647,45657139732),(651,16797136956100),(652,15147331848340),(653,17140733536921),(654,16796599290004),(655,16797136160916),(657,59081369),(658,9575172044759566),(659,9575652813709838),(660,16241461893165),(661,2784860963090961),(663,17140997254809),(670,17140733544596),(671,31319214733),(672,2254708166344273385634),(681,8600133716503188),(688,13833189533832),(690,2649236575264828042257),(691,8422282870464655),(693,32943220404),(699,17281662946454),(712,4492459398247227913),(720,30256771280),(721,15491466895520),(722,30256771232),(723,30256767136),(724,30255718560),(726,586198478063903916389377156),(727,14868010840724),(728,4367733418490417319),(735,3826100923738925065),(746,66974966),(763,10351839440555526),(765,8213862748890262),(766,5851509432844),(772,66974969),(782,4367733621030212258),(784,17074301029576),(787,33347178664),(788,8739490763428382),(791,62246572),(793,7330053753970733),(794,8354875116201114),(796,34274632863),(797,595922200399177536163624086),(800,31853726349),(801,4295746193206367394),(806,15691842407049),(807,62232748),(809,66974395),(812,4602202692574348450),(813,8989225404423842),(814,1984368424414622225),(820,13424099674761),(821,59087561),(822,34142510222),(834,41280851924197894279029089185571615894),(835,174873),(837,34150385297),(840,17212540022453),(847,33350330548),(850,11757088458169870),(857,16723441441960),(861,17271987721866),(862,8952115813512346),(864,65399016),(868,32936921749),(876,34291182830),(877,34274623647),(878,66974958),(879,66972910),(880,34290130107),(882,5848548258324),(886,221977),(887,6768203827274249),(888,137993),(889,207625),(897,217873),(898,221969),(899,215893),(901,28506688165),(904,9856644067895313),(906,1443936741721647121),(907,174925),(909,5845323887121),(910,147217),(914,15490522110117),(917,16384415342282),(920,4060536942960655504),(922,30251778705),(924,3681000022397434385),(925,25949978769),(927,15973171958408),(928,217903),(931,12530342776457),(932,2125489689980095513754),(933,17136296487574),(934,33484292791),(935,215863),(938,213837),(940,31855302285),(944,33476144821),(945,17132664728724),(946,29979668149),(947,25146780330),(948,215881),(949,17131724417160),(950,201541),(951,7473132550848581),(952,15828877659785),(953,17139791915673),(955,16035842445477),(956,217929),(957,17139789556377),(958,15491464534688),(959,14661582138504),(962,217935),(966,4494221511301360290),(969,3717733468922723855),(970,4602202692570930850),(971,8952115813512350),(972,1136916195575871509),(975,4060994341149155980),(978,1588262417285523468),(980,33484812393),(981,12389946037892),(982,33480354509),(983,19661164658202),(986,7931421658528912),(987,2236207379969595496098),(988,8635867705732787),(989,7191031543249421),(992,8316386694486697),(993,28491950096),(994,15490927663776),(995,17139791923348),(996,32126883471),(997,10068165572442649),(998,30252828305),(999,17205013863066),(1000,32122162831),(1006,53839505),(1007,32792193077),(1008,5911824444034404872),(1011,4902736167321215502),(1019,30252827281),(1020,31721605260),(1022,960818779090142900753),(1023,17144093698217),(1024,6591733046523018),(1025,8844564054758026),(1026,33480855193),(1029,14319869312144),(1030,14524822153382),(1032,17553049613963),(1033,305071053644831502460243746953),(1034,31734471363),(1035,17141404632728),(1036,17139791922840),(1037,34290913433),(1042,45656324633),(1044,3465179622076604967),(1045,16240656597037),(1050,62215845),(1051,34290911897),(1064,16386971754544),(1065,30254924433),(1071,15146924716692),(1072,8989154537728153),(1075,4584082115216623756),(1076,13423693340815),(1079,10103418664002056),(1080,7188076605747213),(1082,1884311154564451801609),(1090,7190413071374861),(1100,16317849112744),(1101,34154072750),(1104,32945579700),(1105,66974446),(1106,32808217284),(1109,17068245721137),(1110,1876317633397928465),(1111,8600679170529448),(1112,8989157364958370),(1113,15691842144905),(1114,4421283068725254309),(1135,14183645126737),(1136,31871062700),(1137,8315629294608429),(1140,32811636968),(1141,17069848418829),(1143,33468277910),(1144,1107186954023134884614306),(1145,30253596313),(1153,31320001161),(1161,3716535675418321423),(1170,6132957785691273),(1173,33603536538),(1174,30253331089),(1175,30249672849),(1176,16797136956052),(1177,4259152724754768524),(1178,32939009701),(1179,3807240723739467801),(1180,3717098623224259087),(1209,30252827289),(1215,16796599294612),(1228,2310120247737564354731),(1229,8989294401258658),(1233,8742382893098132),(1235,17482446363759),(1236,23376050819604),(1237,16103756617357),(1239,63553731),(1253,3681346702626024476),(1258,30255718093),(1263,17139789556372),(1271,16240655538221),(1281,17556937978518),(1285,12390349482628),(1288,28359862925),(1289,16455824940206),(1290,24337795628),(1291,17556937457305),(1293,14521590422153),(1295,3248724678598749748),(1324,8777913827689634),(1325,215833),(1326,15490927116433),(1327,32808217236),(1328,9857472864203286),(1330,25140739734),(1331,19662099985433),(1334,3717733472142376463),(1335,22279223282185),(1351,15829951401609),(1352,16383072345223),(1357,33481150168),(1363,31320526473),(1370,2787442124183145030158),(1371,33484288183),(1372,31856872077),(1373,16042292241063),(1374,13835339641494),(1375,8775501788309145),(1377,34274628767),(1379,93859),(1380,566865534806481813436712090),(1383,8989020060222626),(1384,7049264363806857),(1387,30256742041),(1388,591100765820317763216695980),(1391,1588263248361957388),(1393,9575653082669576),(1395,8601029356923560),(1397,8742039295707284),(1398,8847524772546700),(1419,32927468181),(1422,16861415166117),(1425,15487834337940),(1426,4494256074919088309),(1430,8739903852257807),(1431,32928516757),(1462,34284602015),(1465,34290919649),(1469,4584395751982447679),(1495,4439367835568378503),(1516,16317580155052),(1522,12393307523721),(1524,16447756654218),(1529,15691170269833),(1531,25945781401),(1532,8423450695245967),(1533,30256742553),(1534,58029746),(1535,5848679856665),(1539,31317904009),(1542,19661164658193),(1544,5922058382938758),(1546,30253334161),(1547,17556665624210),(1549,19662107328025),(1553,16036111405223),(1556,6556824489765010),(1557,4439155484329540620),(1558,16040145816196),(1559,1996074744839839223940),(1564,33468270233),(1566,4602446780528421538),(1570,8315216172964366),(1574,8315629300899885),(1578,11978433175173),(1581,30256766665),(1583,7224499296082059),(1586,15691170269837),(1588,17075360851621),(1590,16034767653517),(1596,12805221734029),(1604,17553723324064),(1608,2300806873320189403272),(1610,2143431396337335214212),(1612,19661701529113),(1617,16860475116164),(1620,4511354510035203152),(1624,2309344393912365157508),(1626,14041767813261),(1628,16310720350852),(1630,16311526185131),(1631,66968759),(1635,16239310213145),(1636,16860072462989),(1638,33350342356),(1640,5921439236297348),(1642,56979122),(1644,25949985440),(1646,62246604),(1649,31869474987),(1651,16310719302276),(1654,9575653082669580),(1658,17205008345747),(1660,8777704307526276),(1662,23667754636),(1670,4006810749039628455),(1672,16655125145237),(1674,6132957785692806),(1676,8601641915345572),(1680,16310720350869),(1682,10002611217642513),(1683,33347719848),(1684,16454879108267),(1685,28507736741),(1686,31863169707),(1688,16860071664265),(1690,8952248146624031),(1692,13423695974022),(1699,33350340276),(1703,16860475116173),(1705,4186954599251923601),(1707,1425850945823847446),(1709,8812954440525994),(1711,10103418794548232),(1717,15489718126728),(1719,29711228589),(1722,4476100595728869524),(1724,15491464773785),(1726,28395928567313),(1727,34273578134),(1729,3970782161124006538),(1736,25146769038),(1744,3248514064563375236),(1748,33484298981),(1749,8174203805159465),(1753,65398935),(1754,50683565),(1756,17273598859435),(1758,10913279717174822),(1759,11839114384521),(1766,45673132117),(1771,34290919640),(1773,4494256488447059094),(1789,3752634020990827025),(1791,12117487982637),(1792,150285),(1795,2032968233056112547972),(1797,10386271933336068),(1801,34290130155),(1803,5990972314368533),(1804,813190677333598021649),(1824,6591526751773324),(1833,12254117392437),(1838,2198934745580054323342),(1839,16655125669509),(1844,11839114382980),(1845,62232621),(1846,31869458595),(1854,5851913163276),(1856,16447354001037),(1863,31856088719),(1864,28360124552),(1867,32795871285),(1886,8174891812573229),(1900,17273598334602),(1901,2190162296868879030412),(1910,16861283309733),(1911,14038809516682),(1912,10280714513697284),(1913,16654588274325),(1914,14588969297037),(1915,32796664995),(1916,8738942892453945),(1917,33484826777),(1918,17075374771400),(1920,66968763),(1921,15489718391438),(1922,15147331818117),(1923,30253355662),(1925,2995966926402065),(1926,59091616),(1927,213845),(1928,8422282869416079),(1929,16317309628629),(1930,168721),(1931,8847113526539938),(1932,2125489689979423114394),(1933,12186336434820),(1934,15489719176334),(1935,33479309472),(1936,16935246204054),(1937,6838640511356036),(1939,8741764417800340),(1940,15829951401615),(1942,30255718605),(1944,16860476164740),(1945,95907),(1947,6380489240287365),(1948,27295045803),(1949,203557),(1950,26486067365),(1951,16861283575442),(1953,23801450149),(1954,5848686148121),(1955,33481125529),(1957,16317171194027),(1958,199467),(1959,63822508),(1960,27432946341),(1961,12875151531693),(1963,16248049867460),(1965,65392839),(1967,14868009003144),(1968,16042560671909),(1970,26488164517),(1971,17075373435059),(1972,16860746438821),(1973,30252831392),(1974,8670227180917398),(1975,7367300252774537),(1976,2995179082863104520),(1977,15828877659791),(1978,5921439235773062),(1979,16455287541928),(1981,8847524773337740),(1982,8318658069502604),(1985,33603544211),(1986,17141406466705),(1987,14177456430725),(1988,31319215759),(1989,16862759955090),(1990,16104159270543),(1991,16867604926632),(1992,19662106279450),(1993,25146780326),(1995,2273153327120027823253),(1996,26488166565),(1997,59091664),(1998,12389946041485),(1999,12393570708109),(2000,4511953607518925965),(2001,14592731589266),(2003,5844516743176),(2005,30256763537),(2006,66974903),(2007,8599032458209940),(2009,2208537054542600690842),(2011,17144231334569),(2012,33479303328),(2013,33193800328),(2014,16383207119558),(2015,19661164658205),(2018,17486886589102),(2019,19657938711054),(2020,33479309520),(2021,17144229513944),(2022,9857678894707208),(2023,30256759449),(2024,25140472974),(2025,4902736167184380433),(2026,11839786261130),(2027,1116585389422719347036301),(2028,4276777819628180612),(2029,171807),(2030,66972859),(2031,12389946035844),(2033,7448935515048132113),(2034,14538715573272081),(2036,33479301792),(2037,3465321322443726367),(2038,16455824414892),(2041,38401764895),(2042,4474619268979241481),(2043,14864923570824),(2044,16868814727348),(2045,17144227934409),(2046,16868808157349),(2047,34291184366),(2049,16864778488461),(2050,8810617978316954),(2051,16866929109171),(2052,1015996634260212034577),(2053,16454879106703),(2054,32002907849),(2055,14868010840712),(2056,11839114910340),(2059,8213794830508709),(2060,3608941878620525188),(2061,2784860963089425),(2063,10068163423644689),(2066,50683561),(2069,15692245060237),(2070,19661701529102),(2071,4602343361617167522),(2072,2309849961116699009165),(2074,8989159106643106),(2075,9998206727893516),(2076,1016014860524095028762),(2078,4602447398061304482),(2079,34290114223),(2080,33484294825),(2081,2162420403674759390882),(2082,30255718603),(2083,30252810385),(2084,30251761809),(2086,34290909856),(2087,7930736219359372),(2088,11841933744778),(2089,8527493062551195),(2090,25145466541),(2092,14038137640073),(2093,4422057950488651924),(2094,7191376240384649),(2095,7259957204163206),(2096,8988401584932002),(2097,15147331820165),(2098,17074032593096),(2099,3753196970533992977),(2100,2051487103508289498246),(2101,58029738),(2102,4403268670215762066),(2103,4403268670215775896),(2104,7894171539812496),(2105,8600477307580562),(2106,17075377134260),(2107,34279880367),(2108,24201950260),(2109,2198916836731160961162),(2110,16454885153966),(2113,1996002546301737705101),(2115,14592727393421),(2116,16310720352421),(2117,7436158243466800),(2118,8989154671685282),(2119,1792384318899919327876),(2120,16448965138603),(2121,16448965925035),(2122,8738525443283469),(2123,2290752512297612892685),(2124,50682513),(2125,4902736442195976712),(2126,12805221734031),(2128,50682537),(2129,1995876232958808756356),(2131,30251761297),(2132,14044990873741),(2133,16240650255405),(2134,28494080651),(2135,7297072978272909),(2139,23128252557),(2141,8738116372296247),(2142,31863166629),(2143,31328406153),(2145,11565311006345),(2146,16860746704530),(2148,30252806801),(2149,15832234676391),(2150,33484820633),(2154,1911253305676275727),(2155,16035843758245),(2157,11759150042456590),(2158,25818648616),(2159,6169176446421132),(2166,7258857692535430),(2167,2236333553466789681826),(2169,4582917180491848719)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25420,get4 s25420 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25420 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc8b20f58e75295ca565284b676fda0ba6cf4b57355a07d2b2c8b21fe905a417971a03c971529ec3d620b44833559f96120435b0d5835a51b4a0709d8c9e069869271249f35998f965e449832c08b061f649771fe971125cc1ce7d6425f25c92e625d90ca431825e5e7497725c92e65e6497325d88b22c59fd225c99125e8497325d88b28238f867f48cd65e896da25c48b328988b125dc98225d8a7a0938a0525dc98227c8a7a2c58cd60f583c63e194862818ca67e4899e25d4a073359769260c98227c8a7a09393aa2999fba5e8498327c8a7a0f18a0632994a229e8b162819f922678ab627c8ca60f58f865e489824b54a0729e83c652792d229e89f25e893f20d58a0529ec9f2289d79e3299799260c2ee2a78b262208981288c9c22a780de06e8a2245649f322c83d63e183c627c8cd62c597a20939f9226794a225dd2d65db979225d8a9e03781ba288ccde08c49f322c83d63e183c63358972093818e27c824e0638d562ad8a223eda069288cb167e4899e0938cd606383d63e18a2242780f1288c18e3558ab63638c1a45690ba03c49735c592d24fc976a5278a9e037898a28896ea25c8e4252d87f20cd82768509559288cd6e65fa07e32a978e06e823122cca225c44233270888286d8f063c38ed238288b233d8231288c7fa4fb4a1734a916111ac2f611a4a070bb83d63e18ca63678baa3358a66353976a4ea8a9e11a978d204c81259949f340480f2528498b5da881259849774b5976e5e4915a52849232b1987227c892125cd6ea7f9949d257c1c235249232b1a07a10a48ab55f878921cc99a063486f1528f8282a8c8e322a085065c19679b455f322855e178483f2da8f7236048275df882652397325b69785209d73220992c65e083d220f48275e097322098f860f5883f8269785209d3da20996565cc9b6a20195ed209d73242b90aa06d88125e19f8e5d88e46381880220196b657ba14255080da5e095c661e89b25de481327081b67e9880b38e9f8d1fbdc6216b9d3d17ac4be6d745db17a85da78999c51eeca9e0398fc11edd04e1fe8fe50abc3ea24d9f350aac2ae0aa92011ebc7fe5a087fa4df47a71428bfe7944773211884a262818d1dbc2761d8c762746858e742476316898991bfc6fe09d46f71bd9f051c8dc421689c09109cbb6109404300780420b6886504bc3560bb812e81b46ff471858e16a9c391b9c9b621489211b6d16a28b469b3579b661e4465f3189f89185c036006819901ec07a0b546072f6a055166c55609d454b32f8d6a3704367037941107fc0ae08081fe0d997ee86142e71f491360b9445f32b8971115c0926888b72115442b35581ce2ea43f754587fa4c9425f40d906e458424f2ad93a9090c57a05785760dc8b0d089c772089880e2069469089dfd6517417f0978d8103bc3ba1eb40832f485ce326893203b40672a4861619782562a4824e0208066025834e2808605019ca02096824e0908af62b6895601980ef1738e1679e851e23a40670958ada090825a2bd89567478002242824e08380ee7c4817e019813a655991e16683f62ec84ee778417f019813a5ef9802166817e37c9e7610a871a450981503bc25609397ba01982562b682420968af62559d1e000813a242820e152869a117889e64980a6095825a083994e64780ee12e82251a6c066747800204e890a00784a264980a6653991e03b995612e88aa089c17e3788225152c90a03b9926019813a05f8dea7a6854a657408319782562a4825a090824e2809a561a6801e1b697ba647995a74780820009f12128813a649995e12e86711b6ca0269580ef647859a03b9d1e656469b280985e117454b3168622152465f095825a2a4865e653466b2da97b1197ca9218582420968af62b6894e09388de0958b465ee994a22889125d946170908256609460728382d9180cbc680b45f32af88dd169cd3249845473658d9a3caa0c112cd43e12c944d13ee17659f44e33ef9a2274b44db808801282f44b32048816586446b2b2a03d106c0127ef43f7700817d0abc2ae0a892ad0acc0163d541cf0ac87fa1068d9e5a081ce51496da5a541cf11a8d9e106968235582b22b883561369f9e2ad9f0a073927e46196760bb83f620684b2587969281f854680f968d0fdcd9e2b89f9e49f82ee2d083560fd968a80d83925a3a07e58743f75338e463818f0a38f82ee26789da4ea96865a38a9e037a01206e83f625d8ff9136cd9e106969512ccd9e40f903a84696762b88d562aa84b2365881a4518f2a58744b30fe8d2635f446b367969a106c8020ac43ff1fb93a50acc3fe10687ee11a41cf5638d963a680f20ac81ce351446b36793b23f78fe203c441b4e083fe3f68fd603c43ff4e18d9e1fb93b50aac2aa4f0428b0a2956d0fecbc22ef8a2d0e9c842501833a29e439b20583990bfc8160e442b33558ab65b9828b2ef8d8d087c2fe0ee83a5085c5da05edbfe09d413f2f48bca3ef413776d8c9d04cc9ca23e9fae7be40ab2b1956d) (ReplayFast.packedGroup 6 0x2e9e410cbca9a0a9832d22ec9b222e50271e796dd404c4e65364ffb2dba0c9171c5c65b84e2b2808e293f9ccae25a4fe30ee8aba7fb49bb46d972a26e97353e7cf9e03680e24af4f9f47280e643d4f0f7fa924d2eccdf254f4a8b2a28bb1170c5c279e4ee32a38ed5303cee230380b62328f9e3c3461f187805d3f7c6160dd4fdb2198f192d8c8462128b61050c5d60509fb13f5cbca6d44fd3006831d3edc8d67b7466330286621de4f9f7a3900a12a4f730049cd13dbc14a16fa0a13d5ced62a3a1991b3c5861b3421b086a1a93d3c0b25d7485701f9945029c5860664053029805102bc07e21588d627d812602b95213d1cc9a6038f2b2f68d813c0c15e1f4877a0278f013c9cae27bd4f172b895d91f1c2aa4a047671d987c65b14f0f3638abe04a4f072f19eed3adc8a27808eb521ccb9a212883621c4f03301898d01ac13a01a4ebf1e892b13aede026dc8db93adddb236e49ff17989fd393cbf21de4d1b34687d51a1d3664c48686443444b636844a1148d2a3604577161857514ece4e14e4eaf4ba8e664414ea73238a624ea40eb022809a256405301480e91bfca622998c1681745e317886fd2fbcab636340bf02f81f921cc84621c4bb731885ba193997a0908d9e44d8c9507fc27e196897e07f86d1228c64e31e8ea101ccbb601c84ba02988a27058bed3a8c5b64d540af02b8ea5215c8d63a841832f485ce326406b01a81822154ea709481253a8cbf21489ec13a2c97e8054e8746c869654946d716186d539ed3661a3910d2d9cab22d94e775e58cae59b43670d9922203892190d9c0da0d94e7339c8f2606d81c246b4e73449947a06f944139bce6644481c24414e6706d81ba4da4e5f4de8cae4fa4e5b4f888524f54e532af956d36ad11a05c93e131fcc7e36a42d70b5941667a49832609e7101dc07680c4e4f01d992938ade261df4e271618a526ff9e267a54df778b8df5384d736276972935cc16e462448f35c848d10cc43209d41a70698b1a8184c470fe8c45382d2fe7a84dff787884e2864db70f08db537dcf6e1f74df303780e249449a72698e2937bc23e808428b3578289115c742115425b1d198d1043c65a09697f103ec10e03e470b56c870926bc9ae4564d233688d21240c372240959137adf323924de3596944606f9495375cd32218423703789ae08d4dd31f28b0d1aec6ba09d4cb7211884a21c45471518cb5373c36282987dd372ca02409436b0da92560794b63263818d1dfcc6a325410f0439fed072c6ee3b3878266a86ea159877e2d841c707281c606184427204dc71189d51343d6f2558846259b41332c58131339c9be2a580e2307885284d9e2a22d4cbf6e68751323c9ca7de4be70c18e952a4ca922ecc77e86545fb17e8e012c7c42e155a1bd2b2cb16179895a25589da3854a570da8f9d289cd867c78d8d27ccbba55d48ab357830622a498b2a59c3125dcc8e877410b0b18109257c9aa257496f7ee9e0235a9a51241cb162729ef922fd4c23438a191bccd6e1bc476f7ee8a8e7e845df177876d22cc2a63724837330818e3ca48334cd9ffd204ccb208047bb26a87b9055cb1e05546bf2789e59087d5ae2b9821d0f2c9ae5cf43bf1a3845d0e2c25e5d2435b2689fb63e5425f097835a4fd838a09788be4fb435b09793f10d0c462759425f0e2825e2918a25097c38a09789065e6942e5e7425f0d0835a09788260e283be3e1816e1fe946e58f89be0e499da2068dfe5b3889a5c49a4a59143bf0e2839b0f2882d0d0c9762ec838a0f4825e2098f8605b99b20d0438b0ef88b20e296da4fd438b0ef838a4eb83be4fd83be32993f10e2c39a0ef92f20d7920a0bb88b209788260e283d61ac936e2059aae1af439b204838b0ef92f23e1835e0978826482896e4f982ee22c89be0e693d22ac98b627388868068ade26381b20e28e4638193f6330936e62a95c6035985d0e6c3be4bc920a0e688324db439b0d7839920cc25e20983be4bc835e482896e4f993f22d593f5204d25e22c46bf4f989d67dc93f10d0cc9e0d043bf09788260ef8f8605b86be2b288b20f194ca29a88122d288328359a5a16d9bf9204cf8639c88250efcaca22c86be0f194ca29a83aa2d4825a0ef46bf1af8aca4b48ca64b546bf09788261af8f8605b8aca26f8812262880a20d498b5988ca6599481309788261af8f8626f881205b8aca22c89f25db8a565e489ce62d9ade2624b672738b51202c1b620299d9281c81a0e4498b0978c9e0699c5d204c25e20986be3e18aca22c889e26e80de2048a062d989ee83b97a278f8ae22b98f9e39c48132278812329898a5274a071af8f86037825e20989ba227816e6da8f860978c9e0698a067179b161aa9edd27ccca6780949e330891e5e3481320494a11afcaca22c83d61af89f2824976d27cc8b20f58ca6824976920dd49e32994a11afc8b20f58aca0978bb21af97a27dc899e2759792528966627c9fb625746bf0f588267ee883629986be2d48276327827205d9bf9)) (q (ReplayFast.packedGroup 6 0x686435f118882a1a09b5e04aa1862718cd6526845e52443331e7912e0cc825e2809a1a3b2917d0d0cab60f183d22ca90fa48b927a4a4831320a81b6092881a18a98ba686424b11881b62069c7e62a9d6209285ce1bc41d76da882e05583c60f480be07592de52b830747c80da20f9671075c82e02f81560f483c60759b6a2909fba780882a1278a6635a83060c580da0c494620cdc83e58c43131e79b6a20b81560f183d202f9e8a0978b120c48c466d79b966e2849612f9b4d0c5c79245e9192118903a20691290c4df362c4812a27188c63359426694847a82c85e50c1d22a49d928e20684620c1834212586f10c1c12a2718cd634941d707588025b041d76da8a423679fba780882a35a8d6237385ba69489c60758306036880213e9b8d0c1c8024a141d743d87920fc9db9055c15620b81d60f7830611d835e02f415720b81d60f783060559b6a0c5430720b80be07583de05583060d7842a216825e34c87fa22c929d0c1cca66da83124b6966e5bc880212696bd055c0be35980be20b81d60f79b6a20a880243597a605596b9075c1d620b83b602f97a60cd835e02a8be66da88aa1d583050cddb6a0cd435f1fe97210cdc1d620b83b652a80be07583925bc41d702f8336329860e40d81d61fe8ca64189066285433720b83b602f91ea0cd855235943376da96ee59a94a606d9f7e2068e463a0956a32a9e0235940bf20b868a0f4838e485835e2ad83363578d8e306828a6da83c644680da4be882a02f812a55d9eee1e084461e8938a1bb93ba4de93d62058395111db826d79b9218d937902fc82e0d7838e1a283366da83d248583c64be911a0368cbe2ad828a3a68cd602f93ba4de88161a840bf16d958e4be921644680da1d58ab63578d8e2ca87020c69e2e37d938a35184422b987a21118dca62d80be39b9b1d1a8d3ba4de93e260d81b626f9abd0cdc82e1a283c60f4838e20a86a20cd91191a2d3fe0e3c35e20b8d566da838e0f18ab6363886a0d78d560e38ab636396e620b83c60f48b32190c796190438f20b835e0e3892211d83dd0e3c35e3299b6a0e393b2127920e4dc939a1e788c90e3db6a0d7882e41b90361838ac6355842a30491463478afa3669eee2fc8cce7b6833a21987490d7c35e50043370cd93a10d7c82e2a493fa0f483c66da868a7d680ce4ed92122b88a6a0ba8b42267911603693764bd88160d790de0e3468b4fe9b6a1a2882d2a4c5526da93fa1a2c49e0f483c6484939e4dd92f62068689271c12a4929e0d25cc0da20f964121acab60a29f5a25c997e3d48b027bb818e4349e05072c8025b081ca38d825d207cd2e2078d8235695cd20fc2ee06d9f8e3908e4652d8e060cb8ad257147931e791910c5cb360c584463578792477883e6c8468b1e78dc516dcd5a2af9ff5055c3b62cda0e25618d9e7ee9e661bd9e021db856625b85b616e85b229c8d6a5678e8a0778f32055886a25443f33d78ece2068802460431b3a5831a7c94337485937a4be8e0a1e7881a6068e4252d8e9e6de8335033df5a3668b022be997e35b8b326bf8fa20fc8c0a2a480ce3338b3e263464310a8a1621680410e4c68a47b966e3439a6a0e481b6606978a3918e063a0864232a8e7627197723bfc9c23bf4f5f200911d3b3c80245b4cdb454950e33694e53b2c4622069d51386cd9e79187dd290cd9e110477751c83563869f2239094b64a896420cd8a421dd4e1b5b5881a5904e0b4de84624e84d671fe971d34cc7fa5b441d720087fa5a541c7075818e071468b1a2869645d4d274b290f64b3891e48a4cbf1a2869644143330a98a9a0d58332386820632f4d23486923248d8a064904cdb28195490d0c81a0d04aab20094f9110c03e009801600d844128ee0de7c1a0d90c1c7020c19e661118d5e3498af21e4900a37d47574348cd91c0c702359456353d8c1e5ac449716c9639111cd5e2aa8791110de6665842d31d08e0a28e42c306381d621c41cb1bb8782072803269c41cb3b3856615886ee34881ca1d487560b482c234c8495072cece1588eca7998442111830e0724eff1a58fcd21ccb7621c4cbf4658f5e45f4aaf103840232f410b2ab8efe042a11d3f0c0e23f0509f2e18b923328771417c2ce2194ee70b38d2e3bd8ee67d7505b1039ded232c80e371483f0309ee6232883d413c7fa5c24fdf1fe96c53cccd320b4875d051c1463f7444b02284491c9c7263cc4eb716d8eb5050c2460504d1b3548d19240c03a2404ce71a58ce50d4cda60d4503f3569bb5020c0826954fff3ff9a8d076c1f206381d9126c4621e79e8a7578d2e097431318a849a0c49fa1293c1c22934d2b34aa0811bcdd5273b84e66d8447711d86f12aaca022aa8a9111dd97e3e8847540ec49e7544eb70528eb53d4d58e81e4e3b8488eb91e6c79a4e84ad32679f36097491b3c78ad22464a132798465230d14a2308d811f1ca120a987c5293c95e7eda05926ccf5226b468f0d581ba80f8e3a29340bb1a38cae32e40b32a89e0a04880b2) (ReplayFast.packedGroup 6 0x2de840e32587bd011cb6a83e403f16b9d0500cda324579cbe114402300888422e48b9a2e8803e2e18b7604880be325874a2a890a62c48e4a40a9b0607d4023008803204990b218b8f9a01196da048412718b8b922dd909a42d80be3259029008c0324248b762428b923248b9a00c8d360638022212884600f80be09d812615e9d9a163859e76b9c6a85781a1049cb762428b92324862e2e881260b08d15049c0be2428b76008a1520d081f5048c03242440470638b9a2e888462dd8c8e78e883600b403300c8fba18b80320638b922dd89d63458b621dc8c923559f727ee823e0958f9217840330d281263ea834a3df80323fa829e21082a60a8908a4ef904500cc0320088126048811e0d28b922e68ba22e18b7640780da01141230d28126063802200c83a60488abe30f8156273908d0e9c34a2e48b9a2e88b862dd8b22011c74a0d281260638842008804640b9ad60b690766cb89c214989ca6cc434b04988420088b9200f8b7602f819a0d2842e15e909e127902e40c8c9227e85e21b28c3e6488cd20e9449f2dd80be008849e04980460b6825e0d2842e427899e1d58b9200f857a06682760638c961788c9a137824e0f18b666638fb23eb90e273e44df0d290d9127cb9202f8b7632583a702f83a510bc0be2e48b7610b8c960e9442f02f80222dd83410e9c02200f819a07d434b00f80be329818e2d58572008819a2e48b7632585e207d8d561b2851e3638ab618b43438128451049c5e604983420d280be2b1818e2e48b862dd8f8a20e8ca22d981f63d186027dda1990d2c34202f82762018ff50d0c3422008fe90d0c1261798ac62108b922e68ba22e18b763df8fea4118ef61d2818e2108b922dd8f8a41f8c9205b89be7179c5a2738edd049c62a04983d218b412704983e507dc2762e4803e27f8a520d08579049c5e62b1818e2cb8a5e2128b92211803e2e18b7600c860e04981f6405899a7818b3a332940635583a60cea19a28990c2324834a180842e15e85e10d2c0467ee9851049c5e61838b922dd86422ce8c9206385e619089ce2b18022011803e2e18032127834227f860204984de6d08d8e3608a8e1d38349137c0222dd869e360a19a116874e3b8412700880321468125127c5e617886421838ba21278872137855609d85b67128f763fa44df0638b2e3cb449f0638b2e011803e25f914612785560dd8d79127c18e2738842008827612785b639284de76846431838b922dd8b621dc86661968c92178460f0638842212a09d179cac6063802200f819a06780be18385e618acb9a0ee935d183c02200f8ac6067818e3e2862d179d3aa0f945b71a48f7d127c39209d449b24e9e59125d7025be88525bf44771238e91118cb163be444753a84464c4445f75c84ba6ee44471fa9511105dc7a16b9be10fcdcce16b9bf90e5ca5263c87610e4ca5210587610b4c7460b4438f79e84790d7df321b64343193864a32d43372ec91510ccde1e226a06e2438a1902fe13202f43232c589550c6dca61cc87361c79ca10c5ceae39981be4bb431356f9e150c1d45a4a28e364e2402f00b90d220441d730a9535072cd523614157211884223640cf465912e206917d02fe14205580be20b80ce0f483c607281d63578ab63639b6a21a8aaa207825e494941e38d9151075c1ca033815602f95661e187fa54641cb03380be3f18fca07280f24cb41cb02f9329055c0be20b80ce0f181d607281566da941e45483225398cda20f8cd62ec41d7072882e03383c62ca81560c880be6da835e45394e2506950a20f8a067fa8cd655141cb20b80ce0f1815602f930a4b890fe6da930206d981a3918f0a3818a4a4c58cd64c689be26895c64c780d62738e7e7839ad67cd98aa616415702f882e03383d20f191f6439921a48d9b6a48c8d226068cd6391923e3c2895e491824e49340cf02f83f65588ca655740bf20b80be05581d66da80ce0f183d20c481ca0c187fa51d430703383060c680da2008e360978ec20c5431b1fe91a5072c82e02f81560f181d66da80ce07294ae2ad8d5e363831a2009459072c1d60559b6a20b80be0f480ce0c481ca2ad8d5e363831a200918e036831720f9625072c0be20b81560f481d66da80ce0c481ca47c43130c487fa4a943136da92de2ad8d5e363831a2009289033c3c60f485520338a6a0c483160e383321fe91a10ccc7fa25c43171fe92a10c4cd6e21a8d8d092d0f63d980f1075db6a20b80be05581d609283160f183d20cc831252b833647c43176da83d20d092dd092c1d620b815602f824a6da83c60f48b2a0d783c60f483160cd838f1fe94710cdc0da0cd879e1fe87750c5c3c60c5424b0559b6a20b83c60f48b2a092835f2ad8d565b98642363424b43d928e48a882a127824a49d41d76da882e05583c602f81d632983420c483334659466036883e58d431320b80be05583422ad83c62ca879e0cc831251288025ff825e20796250c4cb2a2ad83421e780da0e383c60f483120d7438f30397e2))) (q (q (ReplayFast.packedGroup 6 0x7cf8fbd06fc03e06f84ea1658dc906fce3a16781be13f9b0d38ecdca13f9b4904dcc3a318942623e81351d2c74a2c34e2f74c85ae7154e2b15c87ee13a84fe6d64e2708480cd047cf4e0474d4b6a884d26794b8f15f8b6e2e38031290ca422c34cd329d8a6e2838cd1179ccbe179812a23585261348d49179ccbe12d85e5386dd8e1659d35382dc5e1679d8d37dd05602f4def165991d37acbd20248451378dd921679c61354c3d60d1403f00f859e3544dcb73f85ae70a4dc70d19cd63664dc376585967504d9b71985ae7504d7b61b85ae6674d772ca8a022c48159359dbd21659bc9354c5967044bb368c81cd28fcbb23118baa3238a72408457371385ae74a41bf70a8596701415b0578a3e056857100fc03e70d41b706d81be5154d4b13a9cf534edd8a1659d3112cc58612c94522069675183c4b618346e74d48e2e1b9458716180be5884587161936102ccb1202c483f148883d138c71a1384317083831526ac9aa3f0438f0e3835d2abcaae0484d3326a8d49344c98202f444b11280bd31fcd1231f44771028475050c08a05040430108121349d05e04845234168121103c40e341868902bc52202b4a834168a81348cde2476912a0709179345c002343c58e6974d0b41393c933fd52a40992b10f2c3ca5c94cdb48992724874cd303480490a5cfbe74b82de0a5a0e532fdd861659d2931fc7ce31f4cb70578c8e83d4cb32d08f6a2d34c9f32796a9265c9962648a628224ca35ea97ae2c344772fc8475327cebe54a4c9b0cf83ed030c0c28344c971bc8dc1324cbd21ea4c8b32293c5199c8061994c8f31e8579322c7fa5c14c5f2f48985254c9522538bd223f87a9199c7f64e945871618665066c586066442f161842d00cc58600c4987161898507dc58607d462b16186290e3c5860e3435f161835d0e4c5860e4427782a8275062c18a09d4443110827502fc0be09d40771618075311c58638e4c3b1618c5d307c5866df4c131618e29303c5863c04be71618f452ecc5863ae4ba7161a16d2e8c5863dc4b9f16197e52e6c58663241471618145260c5862604b931619e9d112c5861124b871619fa9069c5860694b771618de92c7cb1e09d4acb2b282751e4c79209d477f161877d295ca5609d41c70718275157c55e09d419706582751e1c78609d466b1618669053c5860534b631618e49181c5861814b5b161a0a1090c586090461716186152d5c5864cc4b3716191c12cbc58663c47e716187e52c8d0ce09d4b1b1618ded04dc58604d44db16184d92b4c5863bb4acf1619fd92aac5863264a931619f312a0c5862a0470b161870929ac5862b34a5f161a1ad294c5868154a431619db128fc5866dc4a17161a139057c58605749c71619e61153c58615349a3161900125fdc8209d49776b7827525ccf8209d49677a98275257c58665c49231619a41245c58665e41870618275243c586603490316198d923ccb5a09d48cb1619d0122dc586849409f161809d22cc58680848ab16197c9226c5868444873161965d21bc5867c6486b1619e79219c58679c485b1619dd9212c5867b448471618d75210cc8a09d45d71758275173c5ce09d445b161845916fc5be09d45cb172827516cc5b209d45bb16e8275159c56609d455b1568275113c586113445316184511b1c5861b146cb16186c915cc58615c46a71a9827515fc58615f457b16185790b2df36786914a52f83da0b299f1176ce261768275064c19209d47231c8a17a715419b3dc819a1d2814a1f7483f1dd8d8920ec7f64a847f302f82765c787f24fe48333e78f0d207dbee6fa9b0a0179bf1204ddae16a9c6911dcc7a1a240230088475078c022078418b0088189077c022077410b00881091f5c0223f646ff00886fd07ac02207a479700889010dac0220da479300889751e1c02221b477700894b105fc02205f41e700881e5151c02215140fb00880f91dcc022259476300891e1121c02212147570089591061c022061430f008830d08ec02208e40f300880f11d2c02279147330088c391c7c02232c47030088f191bcc02256746db00893351acc02278b46a30088d091a7c02278c468b0088ba5012c022012462f18b80be199c80609d46434af8c1e493462f39a90a6097839a4858a9a49786c24cb86b21a083d64f580e63078fee4f88e5a26d88b63ba8ed23aa8f422458cfe23c8caa39789d63958b5118acb7a736460f74a85e773d84ce6d644b71799b8e12d9b6d179c4e612e9d5916dc0be09d97a64fe9fba1fc971d155ca5a29d834d149dd3e1659d91137c022386449f74f85a2769439702f839609d442f09d89fe5f48a5110acd8e5d443a72b18d890d2cb1a3e3a0ea28f43431f59df60b742c31729e790a8c5ca14098c907dc0223178c962e58c6220c41a374385ae70f419f02f83f209d418f74d85ae717415702f8c9d048c1560488402103904274b8b9e2de842a34e417b06789fd055c1224254127102840267e8179048c0be09d87fe83c80be2e5840a) (ReplayFast.packedGroup 6 0x1d180f6156818268e8bda01a84022bf8a6e29c8a762e7890e14199b61e3a1162b39a6630584721a7800206587c2188943619d9629156c0f60aa8bda1568aaa697455b03d855a00085b2697455b01582aa03d942a1d184466649a5d14ac0be4e944472bf8afa14f87e202f81fe6a087c24e940f70aa84022838682111852a000855a1748d0e03d8056000874618187c26a0460701580021a08d0e50a80be2be8afe1d187e2544869646645d316385d5156cafa2bf80560aa874614a87e20008446003868201a984a17881961f0815650a95121ba827914ac446015800e0aa8bda01a8a6e29c81aa61b8472031872e2e7850613dcace3054447015800e01a844606aa17a61b44472be8afe01582aa1d187e20008a762b0800e2bd8ada163942a111984a613981e32887c213c832a48e444701582aa2be8afe1d187e2000858e175942a16380be22c42ab11182aa06a800269b858e1759b01111c2aa01a8a6e2968a7e17288e6098834510cc4022838a6e29688de236890e03d41ab01a81a90fdcc1632140f703d81850aaca5a29b83f62398bc6015806a0aa9a6e61f9b02107c6b6173859e00043f70159b020609a6e0aac00e61f427b003984e13d84c2619954e60c41ff14a986d015c3f607f82aa01f8056271895e20442532bf8af628380f6094816201240570aa92062828a0229c8a5a01583f61ce80be0aa920601f806a2808a72296827a673811a0458d8a0e2841e4df969e1f18d72607427b0fd81fe1ce9a6e02f82aa01f840228385e209e811a04480fe012855a1a1991a0df987d09ec1fe0fd85e269b80be29b8a5a0aa9206236807e1008a0e29c995a09e8d7e10c888e012855a45542ab11180be0aa44472968a6e2398bc607f83f601a8a0a2808ad20658c3e0008d4285e88110aaca5a29b88e62f18ad61ce82aa4df841f64687366ac42ab6c0873a29d8ac22968a6e23980c6000841e0aa850a30f901a77c9ab10aaca0a2808a0e1c484460aa92825a896820a987c263d42ab28087ea0aa92961e898f907fca022839f4629b8a5a07f88e62f18a5e1479d2202f8a0a2808a722968d4636184333279ab107fca6e296807e481818222a851a23680be09f81fe668995a2bf8a760eb83d907fc07e146818221583f62bf88aa16c8a6e296920623684022bd8a0e03f804a05881fe47443f755c808a29b8a5a0fd88e68518bc630f8a022828d426c043f755c806a29b8a5a48188da09983460fd84322b59b010fdd5726a79b0101ac06a0fd85d255c86066c045d30fd806a2bd8a6e2b68a5a256895e01f88e629786910fdc06a17489da2778af629b8ada29683f6187895a1e288e606086911e2c4022be8a0229c8a7624384a21a4851e1b5906a0978db2000859e324981e69393fe3b582a64b646930658061187c06a17489de24e861e240851e1a4461f174893a01a89de29b8a5a239861e1a4cf6e345461f6989b010ffceb65e943f701a85d227689de2bf8afa2808a0e29b8a7229d8a5a02487420b683fe1f8861e2e8893a3458a7e239811a2aa8b6a1e284a60fd8d4a6b9461f0ff80021d0806a21c8af629b8ada296895a0658bd20608a8223943ff283809228082da01a85d22778af629b8ada2968f6e2568dea11c811a30b88e50d3ca7229d878e613984261298321da86924644197167858e61040af362975101acaf62b6861e2568a02282806a7fc83fe659406b0ff8af62b6861e25685ce1008a0a1e480c602f85d227689de2278a6e29d8a5a06580ae5d48ec6309806a23940af2808a0e29c8a7629682da1d3834e02b83a70e997511c9c4f686e43ff2bd8ada187895a1008a0a1e480be17489da2778a6e29683fe32688e630997510ffc5d227780be27683e62bd8ada187895a173840228287922108bd22be8a021c99ff269b883e39e937e29583fd20fc8025a9472702f8a02296942a5d48c2620f926a3a198ee68e984268f9a460df8725187c4022838a76062861e03f8ac202f85be17285d62bf8afa2808a0e843874250a8c1f1f89a5e22cdaa23779809187c5d602f85d227689de0fb995901ac3ee6528a02283807e02b82da65598de2eb861e01a85d6656406b652890a2bd8ada256982603180020df8069187c07208445d32bd8a6e2b68a5a252894e23788da24385d5168c25e4ab443f10f84362b59965153c51e36342132808a6e296982616785aa656800264d8bd2020916674797ba6218212153851e1b5454f5ee994a29b8a5a65588e622991a901cca020d1890a01c808a3db995a22c80020418bd2621994a163993629f81820a899565ee861e6494073647995a37b800216899360d1893a28081062428afe2be8af62b68eb2052864e17b864630797ba654994a647995e01c9925082ca5a2b685d22d08a720828c6e1538d8616d420b29c8afa2ea8afe00087de165820a66245af0808d22359859e16b9c7538ec59e72c4dcb1938779068c1a2167859670642cf0b390bd158cdca77a9eea1d788e21584dcb1c69d2e)) (q (ReplayFast.packedGroup 6 0x21a8a0a1e48932041806a7b280be29b8a7629688ea1288bfe309813a02b8ac24d18cfe1bb8d0902bca7229d87421e38221020c04a01a805621a80be0268a026958afe2be8af62838ada020893606480ae85f80c603d82da0fb995263797ba64d993e08a832a13c90e503dc05628080ae85f804a21a808216f806a7b280be2bf8afa748874230740c70158a023359a5502bc056012886a0208a026958402283818a06480be25880fe6568cd60fb4083015804a21a80be2809a562bd8a722b68a5a499859225588c6276808258b80ad020c04a015886a02f8a762b0825101ac05621a80be0268a026958bde1008afe2bd8a0e29b8ada29680820b0821216c926616488c61b4806a195865232198be124406b2bf806a19698be334406b29b8a720fd404b015809a2809a562f784022828a6e29c8a5a09182660128082147851a031896223a89da03d942a01a40f72828a6e29c86ce1568002192864e3348c1615b8689012c246015809a2809a561008af62838ada09f82b603d811614d88c604089560528049045c0560998a026958c3e04542b709f80562808bde282942a3519b0109fc0562809a562f78402282893209f942a2108d461cc9a6e6bd8cfa6b8427f015906a03d42670158a026958a72335862616d424728080566958a6e2968502142850625888ea24c826609180bd099ca020159a5629b8a5a142850623a89da0268a720999d220b8874e0e9426728080566958a6e296850a14188ea27680c6094c3ee094406b3518069094ca020159a5629b8a5a23a8932656421b68e98ee6109a6631682b5084ca026958af629b8ada2968082172895506adaf25d441973628117335975103dca020008d160418195031ca6e29689de6a940b70f6821101adf6e5d4405701580f61d086ea015811602f80f61d08afe2be80b600087e201a85d66a89a821d99ab902dc1aa015811617f942a02f80f61d080920319a5e6a89a8202d905267940b72828a0e29b8a5a23c98463a388e501ac1aa015811650a80f61d0874e024806a100853e1ec826608680b612887a619e984502dca6e29688e6236825202d982264f421b100806a01580f61d38742045942a06a826614f87b217f8a6e296827e08688e666e951d086cafa2bf853e1f880be1008a0a2ff87a6553868a315821a1f0951213c9815086d7de62b84f2086427f01580f61d381aa69b426702f8a722968266362827e0d3846e54a427f29c8a5a3628afa2bf853e1f89a3e6a69a7667087c21329519099c53e1ec80be12882222359ab22be8afe14f87e20d3826609f98310d3cafa2bf853e1f882bb68ea1161f08fde4e3427f2be8afe14f87e209999be67499d61f089125bf4267130a1b9088c22204ed84e68f99c25f89aaa04e84c619c422302f82660889849099cafa2bf853e1f887c254496c6845876a13c97c5088da3a5f799be6a1822218241ab015811617f942a02f80f61d0809201a84022bf8afa29c8a7617285b217380021f881aa099878e6a89a8261b99e61f0876a5b294fe02884ce2359809099ca022838a6e2968bfe321865614386d261188de0a0a01e0b641ab04585ce0998a6e29688da239827e01580f60458afe16c85ca50a80be02484022bd8a0e02d804a05886521b4411701580f61d0874e29b8a5a04582aa239818201580f61d3874204582aa06a82661569e8600042ab2f18a81099c05603d9aa21d09a82679876a29c8a761e3874e29b8a5a2398d8a6b9851a3529509045c1aa03d811637a8247099986d045ca72296805603d874e0918d8a29b88e606a8196000874201a843a04585060d3826613d8471099c5aa697424701581aa065800203d87421d3809201a8a0a2808a0e29c8a762438bc611d84527db9f2e0b6957a09183d216d42472be8a725d48fe236c81960008afe2be87da1719a4616a872106ac0f6024806a1008a6e29681aa0aa8d1665a814a10c82460998cd2239850a24042ab01a8a6e2968a7e23988da099834506ac0f629b8a5a37a81aa147818223941ab03d806a29b8a5a06a88e623686e2099996a0ae41ab03d8dea015874201a84022bf8afa29b8a7229d8a5a2439f2e128850a237a17a05080021f886761639a3a69999b684598a61f0863a58a40f70158afe2be8a6e29d8a5a0aa8bda1d180f614a88e62b0837e11181aa29f8b9a00087e268f9a3a30f926e1f092a1111c37e03d806a1118196000a17a69744470df82aa14a8a5a29b88de2398bda01a851e11186d60a098261079959111ca5a29b852a2378afe015837e0aa874601a8afa05584461f6986e1fd9109156c59e61b44470558282656437f015942a02f82aa29d852a2b080f61d18afe2be837e06a999200087e268f9a3a49b87c24a5437f03d837e16c80c6697437f2bf80560aa8a7614a8ac203d87462be80021f8837e17384450dfda3e63b9a3a610926e1f0837e47f452b03d80560aa87462bf8afa156818263b9a3a17480c617580021f898421f0837e14a45d301582aa) (ReplayFast.packedGroup 6 0x222830e695806609680621ef9109019c34627f8aa61c191d6018cd226f59bce1869bd1016dfba02f8b4a2d48ae236c805a017c0be22d81564f7405b09c8345015cbda151401f00780f1012c12a0bc82ee01283266f0404b448803b0d99b35007cab6100840a00e8cd612089fe177801e09aa09100ec40a1008ab600e8126177849a120403b00e96da32987b500ec1223558ab601590720168f7a270801e4ea804a0178ee6421401f1028402007803a1208179017d0722a58f7a4038d564209fc63c48aad016cab6048805641c840a100801e2de8d561af848221d964a41e89fe42189b6214827277240570488b96102840200e8b8a2de8d5602f9bae07d8a261f589fe1b08b85012cf7a420900e3e989b241c400f44f941206e9531002d0fa3d8824a43c4003280800a097804a172800214682621b5400301285ca000800e0209d21003c04a5088a7e000800a280800e3859ad26a89ae6602990e229832a4ae404b002804a2808a722968d8e0e2404b280800e385800a0008a5a2b680562bd895a209804a01689ee0a08b49016cafa0158a020038e1600280022f1851e7bb8c4e7ff86022bd8ada256882601284022bf8a0e29b8a76275899a1b4864a07c81e21f7848e01f80921719d222df97e9015ca020038e1600280022bd8ada25688260128aea29b8a7229d8a5a27e89ea019899a01a8a722968429012c0a261b40032b68a5a015804a00081160188b45000ca7229d85ce0128dea14089221d0878e02481821008afa2ba8a6e29680ae0318002026806629a80f636c80fd012c0561738bd2280800e3858af62b6806e016805e613804a1078f3e1b5405f06097e2280800e3859a9201585ce2f4800a29f82a201884066a699c26a586ce3e185ee26f805d01bc182748800a28085a1016c05606085ce1008af62838a6e016808a01884061b3806e01c81e226340730028a0201584063e1800e0f2406f641832a23b405b01585ce2f48a020038e162bd8ada01286d601682822538ace19a841e61d86026198ce2618405b2f48a5a52e841e609404b012818274880561008aea29b8a7229d8a5a140843601b8066016809a52ea17901bc5ce1b380b614081821008afa2838a760da81da077404b01585ce2f484022bf8afa29d804a116843e1eb805a1b38022802405b2b68a5a01b40575d485ce0038a722968d8e30e8601002c056041800a29f80620168a5a29c8d8e0558a5a12687f1018c5ce2f4800e2bd8a6e24e82720508ace72e405b041800a0158bd20a88c821738afe29c8a76018885a1e3851601680720e886ae0899941016c05606081027488059018c056002957204181022828a0e1d6871629c80562f482a2150400b041805617386660648ada04180561738a020038e162bd8156253828200283c6272819606a813a01841ab06085ce2f484022828a0229c8a5a06a851e1408d8e3508436077c0c602641ab2f4800e2828a0229c8a5a34d8c3a28941971738bd208086aa7c38451002c1922b68a020038e162bd80560408afe055894e0a081060609d221738bd21008a0a2838a7229d8a5a0f789f60eb81de07c87e61b2800210d851e0028139064c82e015810619985cd041c0561738bd228284020418c6230e8689041c056041808a41a80561738bd22808afe2be8a0a29c8a5a00087e204e87463508a5e363413b167987d041c0561738bd22bf8afa29b8a72114851e1408c1611c87dd040c0560608a0228380920408106045ca7217389221d08dea29688721478d8a0248afe2be942209a834678d87e219992e61fc410301585ce02481820458c5e04041172808a0e041c5560b6410329c80561738dea140851e29b8a5a29d8aea100818202480ae031809a019800224887421e388723628afa36c80f603f86aa5bd8a0228383b60b640ff2bf8a0e29d86ce07985c503dca6e29c8a76296859e615409b2bf8af602640c7140851e1738a6e29c847222d8c1502bc5ce24887422bf8afa41a87e1026c16233440570158a0249a9b01015da826a88a020038e166b48af62b680562568a7229d809a0009e861e399e61da80ae07f93964e440af02085b1026da82280800e3859ad22bd8ada2568afe2be853e15687c21f880be125406b1478f05015c056172806a020c8726c0406b01a800229f8a020038e160209d226b49aa26439a826b9980a229832a1f09299020c5ca698875a22a406b172808a1009e86052848a1f98b6e2aa8cd1015cafe2be87d9012c89a173400f015809a2809a5629c8a5a012886a02f808224c80ae233800e58b8d8a2808a0e0b68ada0cf81a9003c05602b88ce2809a56100804a21a8a0a020879202685c2041806a7b280be2f78a7229680f630280c60008afe2be87e2086800e613872661940f7015804a7b2806a2808082041886a2bf80ae170800202f8afa29c8a7603d87e21e382ba09ea1b903dca722808056695804a21a80ae2339eca02f8a5a031c74606540af012805602085c20008a026958402)))) (q (q (q (ReplayFast.packedGroup 6 0xe183da0b280aa3498a3601b82be0ce8cd64ea8f5a24c89360d08d1a40f8d821c387763129d2e147835e15785e21f482024d38e7215985c672240b762d8cd65d1891e5ce40af5d68d2e028c8025ab409f7ce82ad026ca9e03785fa08d40933359eae2729f3680140831a591b901fde6636786f61528b3202f8966295897616682761f786fa2bf9e0220d85fe01f86a6071897e19b818609b847e020801e35583e22b180c9020c0be7ee8a662d0975101fdfba02f8d9e29583e60f69e023678a5602f897632c8a8e0078cc232a896601f899e46d93ca5d0947e5b7952a7f282f606e8dfa80d8efe384407f7998d9e11086f650a89722c787860429dde575407346c91ba00791b501bd6aa00796ad002c33600291ce03692c1019db5a1659b75002c33637c80e600240633578bed016cbc63ca4057761859e7134053014864611784ee12f9b6d014c596104852613b9b75011c4d213f9b45010cbea30888a63cd8f3a3b68de65378172014402f5b680be00780422998d6235a8d6e29e802e055849a79693aa24c80465099e02245805616b8bca2c5884a21c8b624d1a0b5015c02e01180be0108a6605593aa35a94267808916007849a29e96da14880562f481e9015c5ae02f40470108d6a00b801e0558cd63108b164b98a661268a7a35b8d6229c80be2cc882a18a86aa151812a2f28bd201c8bb67808bb236e402f29e804235b96da007804600b8a4620a80560168d9e7999e021dc864e6ad87de8358065016c04600b8056007882a0108d6a1aa837a29e80be01689fe1fb840a219864e1518dba2f58ae22568cde37140571008055016c82a1aa8a7a0108a6635b8d6a29c96da02f8b323ad83462e881462c59e5a4ea84a624aa1da2c38dae19f402f0118a7a0108a6635b8d6a2a18a722a396da02f801e2cc806e00b8ba60d18ba205192e62c58cd679684aa01d9dfa24a86a220a8bda14c86c900bc01e02f8042358804601b807e29e8a6635b8d6a5b685e227f84022f6884a1b6805a2c4838e1408dba855871e00b806284ba12a58c8816518407f2cb8d76016406f0118a7a0108a865b680be0078d9e780882e20a806e3ad815e28f809e5fe8b3a096898e024406f20a9e662919e02367804629e80422998d6e35896da02f801e2cc9ab61f7a0d60268b0627f807e0698d35011ca7a0108d6e3588a7202f8b32011806e0208d9e7808a4602889fe8358dce053875d028cd9e28f8c8e2c497fa00da15a1d7870d020c06e0118a7a0108d6e3588a865b680be0079a32138839612c80822198a163ad88b626680933488415020cd3a02f406f011804235b8d6202f801e291882a1aa806e68c84e20738dba22d84fa32f406f20a8a4614885460118a7a0108d6e35896da0078d9e780864e1f7a0d637380672c1807d011c52229e80422998a8602492e63358046151882a2f78bc61aa812a0078081011c0be0248b162cc804229c8522028815a5b68a7a29993aa0808cd635b8d6a007882a1b2850201980467d98b0605180ea256a15614b8e160b4806d028c0be3678a3e026c82a7808d9e29e804235b8d622a18a8e29996da02f8dce8358b4204386ca140851a10d80d2137409302f8a7a0d1801e02440832398081022c6ca02f406707a8dba10e81cd016d99a34d85762f689fd010ca7a00780be01080660168a462ea96da20a8dbe2b88b02073807e2f68bde10e808a0d180934759c69022ccd63c58076020c8326f0407f2db8b6a02f89fe0d186163358dd677a875e7938bd6149894a2728cce1aa86561798c52190914e5548a2254e406b4b98345016c05a019c06620a405b0108bca055886233592e62ee8bd22f380be007805a0859d7a2e8861624e853a158405b0108bd22ee8bca05588623358b164b99fba5b680be007806a01686aa04a807306f88064ca406b05580be2cc861624b820a0519dea2c395d6073405b0558b160108b6e2da80be36f8cce2728135010c0be016804218a840210280be2e989fd010c39a4298041017ccda002405b20a8dbe02f805e2aa805a2c592e601a9fba5b6801e2ea8d9601c88361c7882e29483d600b8b5a01f8aa27cd893611e407f02f8d368568d226ca883a71b832a7214073007805a335805e02f806a36f89062c580667ee96da2c08b0a36586da3c98f1603a883620ba1563018c0a278810e3858a922cf9e4205882d20c3806f01887be84a405f01980be01a805e27f406b1ea8986709405f0168cd64b980be2ea8dbe20b854636586da08e83d630286ca01d8531016c06602f815601689fe354882d016c0660178059019dfba02f88b636f405f02f8b9a1b08345016c05a2a89fba02f801e0178db265f8d9634d81ce00c851e14086fd017c01e0168ab205580be7ee96da01991d60178b3e2ea8546365871e00b91be3489bdd019c0be0f593dd016c1567ee96da02f801e2cc805a0f583462ea8dbe1518c4627f8ae22be8b022c28d9607386da08e86ca8558aaa2d0871e00b843630289ee31d8162) (ReplayFast.packedGroup 6 0x2c480be2dd809e2418cd627f802e18b80960088a020f483c62ca831a463928a02e9a8e3ff8d5a1b2811e3638646306860e555940a26b94ed02ec0be00b862e0398b122a88b7602583c600e80ee1fb957631287821aa80e1027c0e60f4802e18b80be185809e0d140970e4a0c63fc402300e80e602f802e18b83d2839861652f828e0a482b245280962a88b128378b7628081222ca8c120e489fe02e89820a5857228e89a20d480221d5900640f84f9039c0e6014c05200e80be1139ffa34f8d022ad854e20a405300b803a02f844e20a85f601440f30a9816a202881d039c3d209783c600b862e03c829603940f30f482de09783c600e802e18ba00e0c680e70c1918d038c5860808e2e10581b6033409344e816a4c1405b31b87a900ec02e00e805302f87fe5b0403b016803a3f5803a2f2815621892e60b7813e012c02e5b0403b2dc802e18b80be0148bc22ef914a097882e0f183d20b7809205986160d18b163359eae01d80e23a68c367e4870e267872a4e2928a0a9918e00e804a04b868e555879e59e40e3097802e18b94ae4b791f238d9401024c0522ef8bc2452882e0f483c6097802e18b829602494ae4b7938638d91f1024c0522ef882e0f48ff20a580be27f802e18b8c3630c86ca04a864618394f9014cb6e00b80be18b80f60d18b6a03c809233180e60f48cd601d86167ce8bd601485261278ea21aa86460389b56862831a53e405302f8cf633790a23709dce7319d426ef8ea222980521cf86aa53b40f72da80f503ccb6a02f8be203c802e18b80be02383460e49e3624d8e1a33c8525039cb6a00b862e02f80e62f880f60d1893e24d8b4d03dc0f202f40e72da80be03980f31fb80ef27f8ff200b80be37280eb3378d99039de1a00b862e02f83467f48d3d038e04a03980e20f48b7200b862e02f8b122a89aea0fe841a0ac8b866088e2a55940e303880e72ad8289038c0be20b83d234f82962019385035cb722e08c49034c8fe03a40c75d580c63298081031c01e3298c8902ec866290408302f88061fd808102bc8221f39f41028cb0a2bc8afe2b987ca2d540432eb8041011db5613a8045020d3b64ec801e4ee4043229804101bd7565d68ab601b974e02091ba1af973a0288a12279a14e4ad94822c983560bb80ae02e81b20cc8e1e0cb80d603b816605d86a60a140bb01b808246e975a2ad86be028a14e52083562c9974e28492b602e973902bc06e02091ba5d68ab61af80a202b8a124ada14e52082ee5d382a67d58ada279973a2ca87d24d380c603980d603b816605d82861ae80d22139a5628688be3c482067e380e236494da1399ca9038cab627980ee05981760a186ba1af8d823a68c3261180e1034c5f22a280d103bc35681b8e323839049039c2ee0a99f4d038c2ee0a982861b180d22139a5623488be71c9caa4049b39034c2ee03494da03980e222f9d6a1339ba5039c12e70884ce6c640e32449dd275b9bb217384ba74e40d37249c8e2449be5031c3562c981b202edf8e02dc33238f40af7d58ade824a01a78389d208f82560b9865e39385e1028d75a2ad808246e86be5ce806e5d3972e2a58852028925a275982a4ad8b4252082a62868ade0d582ee3c48f223d28206376816605d9f8e0cb81b2035898e0a189922249eb61a986022c840a301b974e5d68ab602091ba1af973a21489b62a5974625a88f622088ad020c06e5d380824ad80a238d9481028c06e5d380824ad82a65d68ab6028973a33593aa5cb974603780ba594904a7d38f1e0bc8ef25b887ba1b7952d028c06e5d380824ad82a626f80c5020d75a2ad80a2425808202b83ba56b91e62c580f902bd75a2ad806e5d380a202081d634a9096520835602d972e2708a96034829e0b180ae21e973a2c593aa5d188060388e9a77d96e23538469038c1ba1c08a1e23f88423c48f1e2569afa381816633b822d034c06e5d3948202d972e2a5975a2ad80e203580e65d193aa0349739039c9c206e823233b8cde17e88b9038d75a020830252080b65cb89c22ad806e5d380a207590967af8ed60ba82fa6d9870234780d25ce93aa23f97461a3942a1e4818a2b2856661440d305b8bf902dc0825d680d230f811a3d54083083975a2ad952e02080f203b9482038972e33580b65ce8ade247974678189ce221a01a8419e2283340e3083808201b974e5d68ab62a580e233980e503cc20e54b808201b974e5d68ab60a7821e52080d25cb8a9603880ae039d73a4ea974626a9e2a22e40d301b80a20b1829e5d68ab6335973a26997462d989ce221833e61740cb05b898a4d4885224640c705b8a9a0c440af05b86e502ac1a2337803d01bcb125d68ab602b8a2e7cd9e1a01b9f561af828209b9ea2176406f5d68ab62c480ae4988a2e0259f3601b93aa67c406f786975a02b806e52083ba4ad91ba2c48ab628b92627cd974602a972e27b80de02e89325949bc220187fa568812a25c970d02ad75a7cd80ae230406f2c48ab628b92627cd9e1a2808b2a)) (q (ReplayFast.packedGroup 6 0x370401700b8041004c0060008df6003c00202f80120d1800600383d20fc400f000800602f80120d183f2001801200080be0d18ff20f1801600b800e2ca8d7a006842e1988dca22d8c0e3018c0200980367c98b3e184401b00080be0d18ff21b280ea1fb851238b802e366880636a937a18d9c1d005c00202f83463fc802e19186aa193882e37180ea33a87ee01e818d004c00e00b8b2a001800202f92e62c58cd6004814a00588ca2cb815e2118ea620b83c62e184da0ab875209787ca2c398ce017990d005c82a052800e1c6800600080be22886461aa864a002812a029804e0239b5a12d9ba26db9bbe1099b25004c02e33592e6001800202f8ff200486461aa812a0184013241800200b80be1f480ea1fb80123fe9fd20f1820238b8416879863e36640132c580be057895a000802e24187d203a87ee2f08ff21b28b2a15d886e15e83aa105879630a8d21001c00202f815600180c600392e6004801631b804a016857a1d78862856401705580be00b80020058c623a98022068401730e8b3633280a9004c00200180c6055882a02f8c3a00b8cd64b986aa44c801200f80aa33c8c6233189ca31940133358c3a44c812a31b864600480465594007001801a028400720b801a020800200180ba055894225180be005875e5758bca28082ce838877d005c01a00580ba02f8ba62e880860268081006c156000893a25180be00392e67e49f36575861677a4017055800202f814a2e180162ca800e1268752296809d005c0ba0ff8829004cfd61ea400302f80ce000808232980ad000c0820338ab620b83c60f4801620a9e8600a809606b800210080be7c9801a15a80322f187621148bf60048fd100ccd823638d5a1c0401b00a808a20a401703380ba00c80ce00a80be2f48452006801630e8c92055882e2ca83c62ad8b1633591322898d8229c8c6a58e837500cc0ce02e802a00c963a020403302f802a0338ab620b83d211285e20258be601584023608d8600c8bc60aa877683584521d080d26f080d60ca9cc9035d0e271a40cf20b80c602f802a21a8b6209783c60f4802e47c940252b92de05a83560a982ee0e08e3252d832e0369565026c4de5e9409700380a1010d1f25dd80de4b7402b81280c6020840202f8b2a003802e10e8436121882e20a83c6000851e00a8b1a3db8b5a0d1819a0d8a0d60dc8cd63698da21d0884a1df817e0ab81321f480d500ac00e20a851a147882e0f1843602f80960808e7e039815600a80f60548cb500ac00e20b83d20f1809600a843602f843a080882a147851a39f80e621d8b620b6815614084ae5fc80426ee9c6276f90ea73040433379bbe7739c660109d75025c00e20a8502146851e20b83c60f48082121802e02f8096055890a2c58cd63178ea602683621d0884a17d94be0978e1625480e226780ce50094ae03c92dd025c00e20a8502146851e000882e0f183d2020848610d843a00b8b2a10080be03b899e2cf8b3a0258362855884a03385f650094ae4b7816a2029671025c0be057809603e897a1de8c8e31e8c0200982420c78aed03ec0fa266889222586b21d240fb03e8cde7199c9a7718e266ef40fb7259d72770863287940ef00b80be03d8c0e05789960c880ed03dce0a33c8de103bdf3669588e200b80be46f9c5e2018da9039cb164ea89ca23e8aa2703405f01782a60c59119038c0e23489bd9038ce3a1679c2e50040d73489c963379c99031c0ba02f88064fe40bb0208ca602f80af20193fd028c0be1ff88064e0403317d8d820aa845600c409f02880ad026cbd2016406b3258581002c0be0d1806a00b8cd6002406b01a80bd00cc09e0268ad21d68bc600c9576035869a1c240330268ad22f18abe39481ca00c409f0268ad22f1845200585e22e38d5e1628bc6026845200585e20c2857d026c51e20440470119b5602685ea6d3409b13b84d5024c0c65d4405301b93cd012cbca016400f00b862e003804a7f4805202f8346055819d014c00e7868051012c04a1ff80bd00ecb162d3400f02f80e62dd83d20f1803a00b862e7cd809e00381562e489860168cd63a9893206882160d28cde10682b200f81fa27c867e008c806397400f0398b1202f8b760279f362a883d227f8092003801a0088b0224988660b58a31008c09200380be0398b762c4809e27f8022280802e2ca895a28a80ba31f829a2c3409700d815e05688460db8b0d024c0be0398b7600b862e2c48aa2025803a027857227f9f360088a020f481222ca80921aa8ffe057815a03b86b21fb8b0e14487ca1e088064e2879a485409302f89fe00b83d218b86ca19386463718cde1fb807b3ed806318388064cb400f02f80e62dd803a2c4809e27f802e18b8aa202586827cd899e00883d20f18cd624180e27c5841a0ac807a25681fa344815e1058d067b39de61aa8646018860e306800e49487fe463809202694f1038c0be0398b762c4809e27f9f360088a0200b8b2a0fa892602e8c7e3749e7d02ec0e62a881ee) (ReplayFast.packedGroup 5 0x1801e0008051002c00200991b6005800e51f9752279800a5d6400f000802e008800e5938cae000802e008800e59393ca0d58016267802646d801a2798012293a07200f401700080165d680024f285524134017000802646d8036006802a51f83c2217974a00e801600c8036000801a00991b600aa14e51f402b00092b200b8022003964e4f2802a0d6801500ac002003964e4f292b200b80223e58e463c281c20068d3200a4037000802646d80360f3800500dc00600096de00991b6217a1925d2801600c811200d8fe251f4037000802e008800e59393ca0d582f62069aad00cc00200b8022003964e3f9801100bc00200991b600689d600c93ca00b947e0d58b2611992b200d801602d80024f2800e5939f7e64c803d00dc9d62c588fa1189e5a298898e06c823e7e3894e37f8e3d00cc0025d2801a000802646d89d67cd402f000802646d982a5d4402700180024f2806e00093ca003964e00980220ef801600b947e335800900bc0024f2800e593802600883be0058cae00b8356335801281c8a4e00d4027000800e59393ca00c947e00980160bf8a0600fd75a00dd70a15496dd009c0020838026398803300093ca01b800200b820e00993ca0028cd6005816e783800200391560028cd622189ce2ac964e841839e6189c527119eda1b38d6e5b7880e5c2958616e9c5d00bc9be270801600accd60044027000820e003964e4f29e1a5d2802600884622d9801600489ba032829e0a9975a4ac800a2ae8b5e51f8a065b74027000820e003964e00980162c59ed645597f60048cae32e92b1009c0024f2800e0ef964d003c0024f2800e41340230009741006c0025d4400f000975a0038806006400f367859a1f7836e83582767ee8006299800e60b401b00093c9002c002001801e4f287fa00240170009735002c00200680220019fba007958600280024f2964e2018599002c0022a395867e8815206c8d6e29c8a6601c887e0079e6631c8b3200485ee03093ca4ac96de2018a9e03782f2159800a2928e0252d8e227e6832e0a796aa0058389002c0020028cfe04a9ee1008c0220008db60ec8422561876e074896d008c002006d7060079709005caa20b48b1252f85a6103806a1bc8bf202c8531004c00200180520079729002c006000800a54b400f01f8b49002c01e54a400702480030318a7a031802e001800202f800e27f85de00483d20f183462e88d3a3358076019800a1aa9a2a622801609387d2879863e))) (ReplayFast.packedGroup 0 0xa)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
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
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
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
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  intro h16 h30 h56 h62 h64 h78 h92 h94 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u61 := (R u64 (R u62 (R u30 (zu 61 0 [60,63,29] (by decide)) 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 (zu 61 0 [63,57,29] (by decide)) 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 (zu 61 0 [63,53,29] (by decide)) 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 (zu 61 0 [63,45,29] (by decide)) 30) 62) 64)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25420 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [14,21] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u62 (R u30 Z1538 30) 62),(zp false [3,51] [40] 1 0 (by decide)),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z177,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z177,Z177⟩,⟨Z1016,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1016,Z1016⟩,⟨bk109.1.1.2.1.2,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z350,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z350,Z350⟩,⟨Z1153,(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),Z1153,Z1153⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zb 7 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1293,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),Z1293,Z1293⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [53,57] [40] 1 0 (by decide)) u54 54) u58 58),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z926,(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),Z926,Z926⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2675 u120 120),(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,19,38] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1063,(zp true [19,37,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1988,(R (R (zp false [15,30] [40] 1 0 (by decide)) u16 16) u95 95),Z1988,Z1988⟩,⟨Z2996,(R (zp false [17,53,54] [] 0 0 (by decide)) u54 54),Z2996,Z2996⟩⟩,⟨⟨Z382,(zp true [11,19,37] [] 0 0 (by decide)),Z382,Z382⟩,⟨Z1173,(R (zp true [22,28,59] [] 0 0 (by decide)) u60 60),Z1173,Z1173⟩,⟨bk43.2.1.1.1.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1341,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60),Z1341,Z1341⟩,⟨(R Z2482 u128 128),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u54 54),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z969,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z969,Z969⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,57] [46] 0 1 (by decide)) u58 58),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,20,53] [] 0 0 (by decide)) u54 54),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z272,(zp true [7,25,26] [] 0 0 (by decide)),Z272,Z272⟩,⟨Z1094,(zp true [21,22,38] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z2038,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2038,Z2038⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [20,24,53] [] 0 0 (by decide)) u54 54),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z399,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z399,Z399⟩,⟨Z1201,(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),Z1201,Z1201⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [24,53] [40] 1 0 (by decide)) u54 54),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (zp true [37,41,59] [] 0 0 (by decide)) u60 60),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zp true [7,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z994,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z994,Z994⟩,⟨Z1875,(zp false [6,39] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2833,(R (zp false [9,51,53] [] 0 0 (by decide)) u54 54),Z2833,Z2833⟩⟩,⟨⟨Z320,(zp true [7,35,38] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1128,(zp true [21,28,35] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R u56 Z2068 56),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3263 u95 95),(R (R (zp false [30,51,53] [] 0 0 (by decide)) u54 54) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z495,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z495,Z495⟩,⟨Z1244,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1244,Z1244⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 30 0 (by decide))⟩,⟨⟨Z812,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z812,Z812⟩,⟨(R u30 Z1471 30),(zp false [3,17] [46] 0 1 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [3,53,57] [] 0 0 (by decide)) u54 54) u58 58),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [14,41] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z883,(zp true [14,19,35] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1584,(zp false [3,54] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z185,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z185,Z185⟩,⟨Z1022,(R (zp true [19,28,31] [] 0 0 (by decide)) u32 32),Z1022,Z1022⟩,⟨Z1956,(R (zp false [9,53] [46] 0 1 (by decide)) u54 54),Z1956,Z1956⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z354,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),Z354,Z354⟩,⟨Z1157,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1157,Z1157⟩,⟨Z2155,(zp false [20,33] [40] 1 0 (by decide)),Z2155,Z2155⟩,(zb 9 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1305,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),Z1305,Z1305⟩,⟨bk109.2.2.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z932,(zp true [14,25,28] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1742,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1742,Z1742⟩,⟨(R Z2680 u120 120),(R (zp false [5,30,39] [] 0 0 (by decide)) u95 95),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1068,(R (zp true [19,38,59] [] 0 0 (by decide)) u60 60),Z1068,Z1068⟩,⟨Z1992,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1992,Z1992⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z386,(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),Z386,Z386⟩,⟨Z1180,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1180,Z1180⟩,⟨bk43.1.2.1.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u60 60),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2486 u128 128),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z981,(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),Z981,Z981⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [6,39,54] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z289,(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),Z289,Z289⟩,⟨Z1098,(zp true [21,25,26] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2046,(zp false [17,39] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [20,51,53] [] 0 0 (by decide)) u54 54),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1217 56),(zp true [25,28,41] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2241 107),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63)⟩⟩,⟨⟨⟨Z139,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),Z139,Z139⟩,⟨Z998,(zp true [19,22,26] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1880,(R (zp false [6,53] [46] 0 1 (by decide)) u54 54),Z1880,Z1880⟩,⟨(R Z2837 u120 120),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u54 54),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z335,(zp true [7,37,38] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1137,(R (zp true [21,28,59] [] 0 0 (by decide)) u60 60),Z1137,Z1137⟩,⟨Z2082,(zp false [18,33] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z3322,(R (zp false [39,53,54] [] 0 0 (by decide)) u54 54),Z3322,Z3322⟩⟩,⟨⟨Z505,(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),Z505,Z505⟩,⟨(R Z1252 u120 120),(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨bk45.1.2.1.2.1,(R (zp false [33,53] [40] 1 0 (by decide)) u54 54),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z822,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z822,Z822⟩,⟨(R (R Z1513 u94 94) u95 95),(zp false [3,20] [46] 0 1 (by decide)),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z906,(zp true [14,21,22] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R Z1598 u63 63),(zp false [5,9] [46] 0 1 (by decide)),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R Z2652 u60 60),(zp false [5,18,54] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z189,(zp true [7,14,26] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1031,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1031,Z1031⟩,⟨(R (R Z1969 u46 46) u54 54),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,⟨Z2982,(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),Z2982,Z2982⟩⟩,⟨⟨Z365,(zp true [11,14,35] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1161,(R (zp true [22,25,31] [] 0 0 (by decide)) u32 32),Z1161,Z1161⟩,⟨Z2197,(zp false [20,51] [46] 0 1 (by decide)),Z2197,Z2197⟩,(zb 11 2 (by decide))⟩,⟨⟨Z565,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1309,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1309,Z1309⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z941,(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),Z941,Z941⟩,⟨Z1774,(zp false [5,39] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u54 54),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),Z244,Z244⟩,⟨Z1076,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1076,Z1076⟩,⟨Z2006,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z2006,Z2006⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [18,30,53] [] 0 0 (by decide)) u54 54) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z391,(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),Z391,Z391⟩,⟨Z1187,(R (zp true [22,41,59] [] 0 0 (by decide)) u60 60),Z1187,Z1187⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [23,53] [46] 0 1 (by decide)) u54 54),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 18 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1360,(zp true [35,37,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zp true [7,11] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [35,59] [32] 0 1 (by decide)) u60 60),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z985,(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),Z985,Z985⟩,⟨Z1850,(zp false [6,20] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R Z2785 u126 126),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z296,(R (zp true [7,28,59] [] 0 0 (by decide)) u60 60),Z296,Z296⟩,⟨(R u30 Z1106 30),(R (zp true [21,25,47] [] 0 0 (by decide)) u48 48),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u56 Z2052 56),(R (zp false [17,53] [46] 0 1 (by decide)) u54 54),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [23,33,53] [] 0 0 (by decide)) u54 54),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z471,(R (zp true [11,28,59] [] 0 0 (by decide)) u60 60),Z471,Z471⟩,⟨Z1229,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1229,Z1229⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [27,53] [40] 1 0 (by decide)) u54 54) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 27 0 (by decide))⟩,⟨⟨Z772,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),Z772,Z772⟩,⟨Z1427,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1427,Z1427⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,33,53] [] 0 0 (by decide)) u54 54),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z160,Z160⟩,⟨Z1002,(R (zp true [19,22,59] [] 0 0 (by decide)) u60 60),Z1002,Z1002⟩,⟨Z1886,(zp false [9,17] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2846 56),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z342,(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),Z342,Z342⟩,⟨(R Z1145 u94 94),(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2090,(zp false [18,51] [46] 0 1 (by decide)),Z2090,Z2090⟩,(zb 3 1 (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1275,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1275,Z1275⟩,⟨bk109.2.1.1.1.1,(R (zp false [39,57] [40] 1 0 (by decide)) u58 58),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z826 u78 78),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1517 u94 94),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2574,(R (zp false [5,6,53] [] 0 0 (by decide)) u54 54),Z2574,Z2574⟩,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z922,(R (zp true [14,21,47] [] 0 0 (by decide)) u48 48),Z922,Z922⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),(zp false [5,18] [40] 1 0 (by decide)),(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨Z2668,(zp false [5,20,39] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z194,(zp true [7,19,21] [] 0 0 (by decide)),Z194,Z194⟩,⟨(R Z1039 u92 92),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1981,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1981,Z1981⟩,⟨Z2992,(R (R (zp false [17,30,53] [] 0 0 (by decide)) u54 54) u95 95),Z2992,Z2992⟩⟩,⟨⟨(R Z378 u16 16),(zp true [11,19,22] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1165,(R (zp true [22,26,59] [] 0 0 (by decide)) u60 60),Z1165,Z1165⟩,⟨Z2203,(zp false [20,54] [46] 0 1 (by decide)),Z2203,Z2203⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1318 30),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(R (zp true [14,28,59] [] 0 0 (by decide)) u60 60),Z960,Z960⟩,⟨Z1779,(R (zp false [5,53] [46] 0 1 (by decide)) u54 54),Z1779,Z1779⟩,⟨bk113.2.2.2.1.1,(zp false [6,9,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z263,(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),Z263,Z263⟩,⟨Z1089,(zp true [21,22,28] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z2020,(zp false [17,18] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,51,53] [] 0 0 (by decide)) u54 54),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z395,(zp true [11,22,38] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R Z1196 u95 95),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [23,57] [46] 0 1 (by decide)) u58 58),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1371,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1371,Z1371⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zp true [7,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [37,59] [32] 0 1 (by decide)) u60 60),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z990,(zp true [19,21,22] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1862,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1862,Z1862⟩,⟨Z2827,(R (zp false [9,20,30] [] 0 0 (by decide)) u95 95),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z300,Z300⟩,⟨Z1122,(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),Z1122,Z1122⟩,⟨(R u56 Z2059 56),(zp false [18,20] [46] 0 1 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3258 u128 128),(R (R (zp false [24,27,57] [] 0 0 (by decide)) u58 58) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z480,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z480,Z480⟩,⟨Z1235,(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),Z1235,Z1235⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [27,57] [40] 1 0 (by decide)) u58 58) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 29 0 (by decide))⟩,⟨⟨Z808,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),Z808,Z808⟩,⟨(R (R Z1439 u32 32) u60 60),(zp false [3,6] [46] 0 1 (by decide)),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zp true [11,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),Z173,Z173⟩,⟨Z1006,(zp true [19,25,38] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1890,(zp false [9,23] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [17,18,51] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z346,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z346,Z346⟩,⟨Z1149,(R (zp true [21,37,59] [] 0 0 (by decide)) u60 60),Z1149,Z1149⟩,⟨(R Z2099 u120 120),(zp false [18,54] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(zb 5 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1284,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1284,Z1284⟩,⟨bk109.2.1.1.1.2,(zp false [51,54] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u30 Z1527 30),(zp false [3,39] [40] 0 0 (by decide)),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [14,21] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,19,22] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u62 (R u30 Z1539 30) 62),(zp false [3,51] [46] 0 1 (by decide)),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z179,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z179,Z179⟩,⟨Z1018,(zp true [19,26,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1939,(zp false [9,39] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z351,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z351,Z351⟩,⟨Z1154,(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),Z1154,Z1154⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zb 7 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1301,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1301,Z1301⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [53,57] [46] 0 1 (by decide)) u54 54) u58 58),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z927,(R (zp true [14,22,59] [] 0 0 (by decide)) u60 60),Z927,Z927⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,23] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2676 u120 120),(zp false [5,23,39] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1064,(R (zp true [19,37,59] [] 0 0 (by decide)) u60 60),Z1064,Z1064⟩,⟨Z1989,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u95 95),Z1989,Z1989⟩,⟨(R Z2997 u126 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z383,(zp true [11,19,38] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1175,(R (zp true [22,28,62] [] 0 0 (by decide)) u63 63),Z1175,Z1175⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1342,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u63 63),Z1342,Z1342⟩,⟨Z2483,(zp false [3,17,18] [] 0 0 (by decide)),Z2483,Z2483⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z970,(zp true [14,35,41] [] 0 0 (by decide)),Z970,Z970⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2731,(R (R (zp false [6,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z276,(zp true [7,25,28] [] 0 0 (by decide)),Z276,Z276⟩,⟨Z1095,(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),Z1095,Z1095⟩,⟨Z2041,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2041,Z2041⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z402,(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),Z402,Z402⟩,⟨Z1207,(zp true [25,28,35] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨bk107.1.2.1.2.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z724,Z724⟩,⟨(R (R Z1408 u92 92) u95 95),(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zp true [7,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z995,(R (zp true [19,21,59] [] 0 0 (by decide)) u60 60),Z995,Z995⟩,⟨Z1876,(zp false [6,51] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2834 u120 120),(R (zp false [9,53,54] [] 0 0 (by decide)) u54 54),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z329,(zp true [7,35,41] [] 0 0 (by decide)),Z329,Z329⟩,⟨Z1131,(zp true [21,28,38] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2076,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2076,Z2076⟩,⟨Z3318,(R (R (zp false [30,53,54] [] 0 0 (by decide)) u54 54) u95 95),Z3318,Z3318⟩⟩,⟨⟨Z499,(zp true [11,37,41] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R Z1249 u120 120),(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨bk107.2.2.1.1.1,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 30 1 (by decide))⟩,⟨⟨Z813,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u48 48) u78 78),Z813,Z813⟩,⟨Z1477,(zp false [3,18] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [14,59] [32] 0 1 (by decide)) u60 60),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z898,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z898,Z898⟩,⟨Z1586,(R (zp false [3,57] [40] 1 0 (by decide)) u58 58),Z1586,Z1586⟩,⟨Z2626,(R (zp false [5,17,53] [] 0 0 (by decide)) u54 54),Z2626,Z2626⟩⟩,⟨⟨Z186,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),Z186,Z186⟩,⟨Z1025,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1025,Z1025⟩,⟨(R (R Z1964 u46 46) u54 54),(zp false [9,54] [40] 1 0 (by decide)),(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,⟨Z2942,(zp false [17,23,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z356,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z356,Z356⟩,⟨Z1158,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1158,Z1158⟩,⟨(R (R Z2176 u46 46) u58 58),(zp false [20,39] [40] 1 0 (by decide)),(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,(zb 9 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1306,(R (zp true [28,41,59] [] 0 0 (by decide)) u60 60),Z1306,Z1306⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u54 54),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [28,38] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z933,(zp true [14,25,38] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1754,(R (zp false [5,30] [40] 1 0 (by decide)) u95 95),Z1754,Z1754⟩,⟨Z2681,(R (R (zp false [5,30,53] [] 0 0 (by decide)) u54 54) u95 95),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,21,22] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1070,(R (zp true [19,38,62] [] 0 0 (by decide)) u63 63),Z1070,Z1070⟩,⟨Z1993,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1993,Z1993⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z387,(zp true [11,21,22] [] 0 0 (by decide)),Z387,Z387⟩,⟨Z1181,(zp true [22,37,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u43 Z2225 43),(zp false [23,39] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 17 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48) u63 63),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u63 63),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z982,(R (zp true [14,38,59] [] 0 0 (by decide)) u60 60),Z982,Z982⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,18] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,51,53] [] 0 0 (by decide)) u54 54),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z292,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),Z292,Z292⟩,⟨(R u30 Z1100 30),(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2047,(zp false [17,51] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,53,54] [] 0 0 (by decide)) u54 54),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1220 56),(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1415,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1415,Z1415⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u58 58) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u60 60),Z141,Z141⟩,⟨Z999,(zp true [19,22,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1882,(zp false [6,54] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2838 u120 120),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u54 54),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z336,(R (zp true [7,37,59] [] 0 0 (by decide)) u60 60),Z336,Z336⟩,⟨Z1140,(R (zp true [21,28,62] [] 0 0 (by decide)) u63 63),Z1140,Z1140⟩,⟨Z2084,(zp false [18,39] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨Z3326,(R (R (zp false [51,53,57] [] 0 0 (by decide)) u54 54) u58 58),Z3326,Z3326⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1253 u120 120),(R (zp true [26,28,59] [] 0 0 (by decide)) u60 60),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (zp false [33,53] [46] 0 1 (by decide)) u54 54),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,(zb 33 0 (by decide))⟩,⟨⟨Z823,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),Z823,Z823⟩,⟨(R (R Z1514 u94 94) u95 95),(zp false [3,23] [40] 1 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk113.2.1.1.1.1,(zp false [5,6,24] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [21,38] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z907,(zp true [14,21,25] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨Z2662,(zp false [5,20,23] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z190,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z190,Z190⟩,⟨(R Z1036 u92 92),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1970,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1970,Z1970⟩,⟨Z2986,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z366,(zp true [11,14,38] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1162,(R (zp true [22,25,62] [] 0 0 (by decide)) u63 63),Z1162,Z1162⟩,⟨Z2200,(R (zp false [20,53] [40] 1 0 (by decide)) u54 54),Z2200,Z2200⟩,(zb 11 5 (by decide))⟩,⟨⟨Z567,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78),Z567,Z567⟩,⟨Z1310,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1310,Z1310⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,6,53] [] 0 0 (by decide)) u54 54),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z957,(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),Z957,Z957⟩,⟨Z1775,(zp false [5,51] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,53,54] [] 0 0 (by decide)) u54 54),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z247,(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),Z247,Z247⟩,⟨Z1077,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1077,Z1077⟩,⟨Z2008,(R (R (zp false [15,57] [40] 1 0 (by decide)) u16 16) u58 58),Z2008,Z2008⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [18,30,57] [] 0 0 (by decide)) u58 58) u95 95),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z392,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z392,Z392⟩,⟨Z1190,(R (zp true [22,41,62] [] 0 0 (by decide)) u63 63),Z1190,Z1190⟩,⟨bk107.2.1.1.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 18 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1361,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z1361,Z1361⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [35,62] [32] 0 1 (by decide)) u63 63),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z986,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z986,Z986⟩,⟨Z1853,(zp false [6,23] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1107,(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),Z1107,Z1107⟩,⟨Z2053,(zp false [17,54] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,51,53] [] 0 0 (by decide)) u54 54),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z472,(R (zp true [11,28,62] [] 0 0 (by decide)) u63 63),Z472,Z472⟩,⟨Z1230,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1230,Z1230⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [27,53] [46] 0 1 (by decide)) u54 54) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R Z773 u95 95),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1434 u32 32),(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u60 60) u63 63),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2521 113),(zp false [3,33,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z161,(zp true [7,11,19] [] 0 0 (by decide)),Z161,Z161⟩,⟨Z1003,(R (zp true [19,22,62] [] 0 0 (by decide)) u63 63),Z1003,Z1003⟩,⟨Z1887,(zp false [9,18] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2847 56),(zp false [17,18,23] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z343,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z343,Z343⟩,⟨(R Z1146 u94 94),(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2093,(R (zp false [18,53] [40] 1 0 (by decide)) u54 54),Z2093,Z2093⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1276,(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),Z1276,Z1276⟩,⟨bk109.1.2.2.1.2,(R (zp false [51,53] [40] 1 0 (by decide)) u54 54),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 35 0 (by decide))⟩,⟨⟨(R Z827 u78 78),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1518 u95 95),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2575,(zp false [5,6,54] [] 0 0 (by decide)),Z2575,Z2575⟩,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [22,62] [32] 0 1 (by decide)) u63 63),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z923,(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),Z923,Z923⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(zp false [5,18] [46] 0 1 (by decide)),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨Z2669,(zp false [5,20,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,19,22] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1040 u92 92),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1982,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1982,Z1982⟩,⟨(R Z2993 u126 126),(R (zp false [17,39,53] [] 0 0 (by decide)) u54 54),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [11,19,26] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1166,(R (zp true [22,26,62] [] 0 0 (by decide)) u63 63),Z1166,Z1166⟩,⟨Z2204,(R (zp false [20,57] [40] 1 0 (by decide)) u58 58),Z2204,Z2204⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1319 30),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u60 60),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,9,53] [] 0 0 (by decide)) u54 54),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z962,(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),Z962,Z962⟩,⟨Z1780,(zp false [5,54] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z267,(R (zp true [7,22,47] [] 0 0 (by decide)) u48 48),Z267,Z267⟩,⟨Z1090,(R (zp true [21,22,31] [] 0 0 (by decide)) u32 32),Z1090,Z1090⟩,⟨Z2021,(zp false [17,20] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z3047,(R (zp false [18,53,54] [] 0 0 (by decide)) u54 54),Z3047,Z3047⟩⟩,⟨⟨Z396,(R (zp true [11,22,59] [] 0 0 (by decide)) u60 60),Z396,Z396⟩,⟨Z1197,(zp true [25,26,28] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk107.1.2.2.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1385,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1385,Z1385⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,20,53] [] 0 0 (by decide)) u54 54),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zp true [7,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [37,62] [32] 0 1 (by decide)) u63 63),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z991,(zp true [19,21,25] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1863,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1863,Z1863⟩,⟨Z2828,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z308,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z308,Z308⟩,⟨Z1124,(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),Z1124,Z1124⟩,⟨(R u56 Z2061 56),(zp false [18,23] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (zp false [24,30,53] [] 0 0 (by decide)) u54 54) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z484,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z484,Z484⟩,⟨Z1238,(zp true [25,37,41] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 29 2 (by decide))⟩,⟨⟨Z809,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78),Z809,Z809⟩,⟨Z1466,(zp false [3,9] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),Z174,Z174⟩,⟨Z1007,(R (zp true [19,25,59] [] 0 0 (by decide)) u60 60),Z1007,Z1007⟩,⟨bk45.1.1.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [17,18,53] [] 0 0 (by decide)) u54 54),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z347,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z347,Z347⟩,⟨Z1150,(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),Z1150,Z1150⟩,⟨(R Z2100 u120 120),(zp false [20,23] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(zb 5 4 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1286,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1286,Z1286⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [51,57] [40] 1 0 (by decide)) u58 58),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 37 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u62 (R u30 Z1528 30) 62),(zp false [3,39] [40] 1 0 (by decide)),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,19,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u30 Z1540 30) u32 32),(R (zp false [3,53] [40] 1 0 (by decide)) u54 54),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z181,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z181,Z181⟩,⟨Z1019,(R (zp true [19,26,59] [] 0 0 (by decide)) u60 60),Z1019,Z1019⟩,⟨Z1943,(zp false [9,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u54 54),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z352,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z352,Z352⟩,⟨Z1155,(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zb 7 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1302,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1302,Z1302⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [26,62] [32] 0 1 (by decide)) u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R (zp true [14,22,62] [] 0 0 (by decide)) u63 63),Z930,Z930⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2677 u120 120),(R (zp false [5,23,53] [] 0 0 (by decide)) u54 54),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1065,(R (zp true [19,37,62] [] 0 0 (by decide)) u63 63),Z1065,Z1065⟩,⟨Z1990,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨(R Z2998 u126 126),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z384,(zp true [11,19,41] [] 0 0 (by decide)),Z384,Z384⟩,⟨Z1177,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z1177,Z1177⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1343,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60),Z1343,Z1343⟩,⟨(R Z2484 u128 128),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z971,(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),Z971,Z971⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2770,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),Z2770,Z2770⟩⟩,⟨⟨Z283,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),Z283,Z283⟩,⟨Z1096,(R (zp true [21,22,59] [] 0 0 (by decide)) u60 60),Z1096,Z1096⟩,⟨Z2043,(R (zp false [17,30] [40] 1 0 (by decide)) u95 95),Z2043,Z2043⟩,⟨(R Z3102 u92 92),(R (R (zp false [20,30,53] [] 0 0 (by decide)) u54 54) u95 95),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1208 56),(zp true [25,28,37] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [27,30] [40] 1 0 (by decide)) u92 92) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zp true [7,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z996,(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),Z996,Z996⟩,⟨Z1877,(zp false [6,51] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨(R Z2835 u120 120),(R (R (zp false [9,53,57] [] 0 0 (by decide)) u54 54) u58 58),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z332,(R (zp true [7,35,59] [] 0 0 (by decide)) u60 60),Z332,Z332⟩,⟨Z1133,(zp true [21,28,41] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z2077,(R (zp false [18,30] [40] 1 0 (by decide)) u95 95),Z2077,Z2077⟩,⟨Z3320,(R (zp false [33,39,53] [] 0 0 (by decide)) u54 54),Z3320,Z3320⟩⟩,⟨⟨Z500,(R (zp true [11,37,59] [] 0 0 (by decide)) u60 60),Z500,Z500⟩,⟨(R Z1250 u120 120),(zp true [26,28,37] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [30,57] [40] 1 0 (by decide)) u58 58) u95 95),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 30 2 (by decide))⟩,⟨⟨Z820,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78),Z820,Z820⟩,⟨Z1509,(zp false [3,18] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [14,62] [32] 0 1 (by decide)) u63 63),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z904,(R (zp true [14,19,59] [] 0 0 (by decide)) u60 60),Z904,Z904⟩,⟨Z1589,(zp false [5,6] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨Z2628,(zp false [5,17,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z187,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z187,Z187⟩,⟨Z1027,(R (zp true [19,28,59] [] 0 0 (by decide)) u60 60),Z1027,Z1027⟩,⟨(R Z1965 u46 46),(R (zp false [9,57] [40] 1 0 (by decide)) u58 58),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2975,(R (zp false [17,23,53] [] 0 0 (by decide)) u54 54),Z2975,Z2975⟩⟩,⟨⟨Z359,(zp true [11,14,19] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1159,(zp true [22,25,26] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R Z2177 u46 46),(zp false [20,39] [46] 0 1 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(zb 11 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1307,(R (zp true [28,41,62] [] 0 0 (by decide)) u63 63),Z1307,Z1307⟩,⟨bk109.2.1.2.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [28,41] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z934,(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),Z934,Z934⟩,⟨Z1755,(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),Z1755,Z1755⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u54 54),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,21,25] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1071,(R (zp true [19,41,59] [] 0 0 (by decide)) u60 60),Z1071,Z1071⟩,⟨Z1994,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u54 54),Z1994,Z1994⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u54 54) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z389,(zp true [11,21,25] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1184,(R (zp true [22,38,59] [] 0 0 (by decide)) u60 60),Z1184,Z1184⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u60 60) u63 63),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,17,53] [] 0 0 (by decide)) u54 54),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u63 63),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z983,(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),Z983,Z983⟩,⟨Z1833,(zp false [6,18] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R Z2783 u120 120),(R (zp false [6,53,54] [] 0 0 (by decide)) u54 54),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,28,31] [] 0 0 (by decide)) u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1101,(zp true [21,25,35] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2048,(zp false [17,51] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [20,53,57] [] 0 0 (by decide)) u54 54) u58 58),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,28,35] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1222 u32 32),(R (zp true [25,28,59] [] 0 0 (by decide)) u60 60),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z750,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78),Z750,Z750⟩,⟨Z1416,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1416,Z1416⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zp true [11,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),Z158,Z158⟩,⟨Z1000,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1000,Z1000⟩,⟨Z1884,(zp false [6,54] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2839,(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u54 54) u92 92),Z2839,Z2839⟩⟩,⟨⟨Z340,(R (zp true [7,38,59] [] 0 0 (by decide)) u60 60),Z340,Z340⟩,⟨(R Z1142 u94 94),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2086,(zp false [18,39] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z3339,(R (R (zp false [53,54,57] [] 0 0 (by decide)) u54 54) u58 58),Z3339,Z3339⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,(R (zp true [26,28,62] [] 0 0 (by decide)) u63 63),Z1254,Z1254⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [39,53] [40] 1 0 (by decide)) u54 54),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(zp false [3,23] [46] 0 1 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [21,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z908,(zp true [14,21,28] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2663,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z192,(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),Z192,Z192⟩,⟨(R Z1037 u92 92),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1973,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1973,Z1973⟩,⟨Z2987,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z372,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),Z372,Z372⟩,⟨Z1163,(zp true [22,26,28] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2201,(R (zp false [20,53] [46] 0 1 (by decide)) u54 54),Z2201,Z2201⟩,(zb 13 0 (by decide))⟩,⟨⟨Z579,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78),Z579,Z579⟩,⟨(R u30 Z1312 30),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,6,57] [] 0 0 (by decide)) u58 58),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [28,59] [32] 0 1 (by decide)) u60 60),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z958,(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),Z958,Z958⟩,⟨Z1776,(zp false [5,51] [46] 0 1 (by decide)),Z1776,Z1776⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u54 54) u58 58),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z261,(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),Z261,Z261⟩,⟨Z1083,(zp true [21,22,25] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z2017,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u58 58),Z2017,Z2017⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,33,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z393,(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),Z393,Z393⟩,⟨Z1193,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1193,Z1193⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1362,(R (zp true [35,41,59] [] 0 0 (by decide)) u60 60),Z1362,Z1362⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [37,41] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z988,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z988,Z988⟩,⟨Z1856,(zp false [6,23] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2787,(zp false [9,17,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1109 30),(zp true [21,26,28] [] 0 0 (by decide)),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u56 Z2055 56),(zp false [17,54] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3153 u126 126),(R (zp false [23,53,54] [] 0 0 (by decide)) u54 54),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z475,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z475,Z475⟩,⟨Z1232,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1232,Z1232⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R Z774 u95 95),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R (R Z1435 u32 32) u60 60),(zp false [3,5] [40] 1 0 (by decide)),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2522,(zp false [3,39,51] [] 0 0 (by decide)),Z2522,Z2522⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z164,(zp true [7,11,37] [] 0 0 (by decide)),Z164,Z164⟩,⟨Z1004,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1004,Z1004⟩,⟨Z1888,(zp false [9,20] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z344,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z344,Z344⟩,⟨(R Z1147 u94 94),(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2096 u120 120),(R (zp false [18,53] [46] 0 1 (by decide)) u54 54),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zb 5 0 (by decide))⟩,⟨⟨Z512,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1278,(R (zp true [26,41,59] [] 0 0 (by decide)) u60 60),Z1278,Z1278⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [51,53] [46] 0 1 (by decide)) u54 54),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z828,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z828,Z828⟩,⟨(R u30 Z1525 30),(R (zp false [3,30] [40] 1 0 (by decide)) u95 95),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [25,28] [16] 1 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z924,(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),Z924,Z924⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(zp false [5,20] [40] 1 0 (by decide)),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2670,(R (zp false [5,20,53] [] 0 0 (by decide)) u54 54),Z2670,Z2670⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,19,25] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [19,35,59] [] 0 0 (by decide)) u60 60),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1985,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1985,Z1985⟩,⟨(R Z2994 u126 126),(zp false [17,39,54] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z380,(zp true [11,19,28] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1167,(R (zp true [22,28,31] [] 0 0 (by decide)) u32 32),Z1167,Z1167⟩,⟨Z2205,(zp false [23,24] [40] 1 0 (by decide)),Z2205,Z2205⟩,(zb 14 0 (by decide))⟩,⟨⟨Z592,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1321,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u63 63),Z1321,Z1321⟩,⟨Z2476,(zp false [3,9,54] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z967,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z967,Z967⟩,⟨Z1781,(zp false [5,54] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,17,53] [] 0 0 (by decide)) u54 54),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z268,(R (zp true [7,22,59] [] 0 0 (by decide)) u60 60),Z268,Z268⟩,⟨Z1091,(zp true [21,22,35] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z2028,(zp false [17,20] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨Z3080,(zp false [20,23,51] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z397,(R (zp true [11,22,62] [] 0 0 (by decide)) u63 63),Z397,Z397⟩,⟨(R Z1198 u95 95),(zp true [25,26,38] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [24,30] [40] 1 0 (by decide)) u95 95),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u30 Z677 30),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1400,(zp true [37,38,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [38,41] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z992,(zp true [19,21,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1866,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),Z1866,Z1866⟩,⟨Z2830,(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),Z2830,Z2830⟩⟩,⟨⟨Z309,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z309,Z309⟩,⟨Z1125,(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),Z1125,Z1125⟩,⟨Z2062,(zp false [18,23] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R (zp false [27,30,53] [] 0 0 (by decide)) u54 54) u92 92) u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z488,(zp true [11,35,41] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1239,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1239,Z1239⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [30,53] [40] 1 0 (by decide)) u54 54) u95 95),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 29 3 (by decide))⟩,⟨⟨Z810,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78),Z810,Z810⟩,⟨(R u30 Z1467 30),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,51,53] [] 0 0 (by decide)) u54 54),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60)⟩⟩,⟨⟨⟨Z175,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),Z175,Z175⟩,⟨Z1008,(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),Z1008,Z1008⟩,⟨bk109.1.1.2.1.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2859 56),(zp false [17,20,23] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z348,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z348,Z348⟩,⟨Z1151,(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),Z1151,Z1151⟩,⟨(R Z2101 u120 120),(zp false [20,23] [46] 0 1 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(zb 7 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1287,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),Z1287,Z1287⟩,⟨bk109.1.2.2.1.1,(R (zp false [53,54] [40] 1 0 (by decide)) u54 54),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u60 60) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u62 (R u30 Z1529 30) 62),(zp false [3,39] [46] 0 0 (by decide)),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u54 54),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,19,26] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1583,(R (zp false [3,53] [46] 0 1 (by decide)) u54 54),Z1583,Z1583⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z184,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z184,Z184⟩,⟨Z1021,(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),Z1021,Z1021⟩,⟨Z1950,(R (zp false [9,53] [40] 1 0 (by decide)) u54 54),Z1950,Z1950⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z353,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z353,Z353⟩,⟨Z1156,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1156,Z1156⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zb 9 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1304,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1304,Z1304⟩,⟨(R u109 Z2328 109),(zp false [3,5,17] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),Z35,Z35⟩,⟨Z931,(zp true [14,25,26] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1731,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1731,Z1731⟩,⟨(R Z2679 u120 120),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,19,59] [] 0 0 (by decide)) u60 60),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1067,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1067,Z1067⟩,⟨Z1991,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1991,Z1991⟩,⟨Z2999,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z385,(R (zp true [11,19,59] [] 0 0 (by decide)) u60 60),Z385,Z385⟩,⟨Z1178,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1178,Z1178⟩,⟨bk43.2.1.1.1.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1353,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u63 63),Z1353,Z1353⟩,⟨(R Z2485 u128 128),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z980,(zp true [14,37,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2779,(zp false [6,33,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z285,(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),Z285,Z285⟩,⟨(R u30 Z1097 30),(R (zp true [21,22,62] [] 0 0 (by decide)) u63 63),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2044,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z2044,Z2044⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [20,39,53] [] 0 0 (by decide)) u54 54),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1211 56),(zp true [25,28,38] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 23 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1410 u92 92),(R (zp true [38,41,59] [] 0 0 (by decide)) u60 60),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u54 54) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (zp true [7,59] [32] 0 1 (by decide)) u60 60)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [41,59] [32] 0 1 (by decide)) u60 60),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z997,(zp true [19,22,25] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1879,(R (zp false [6,53] [40] 1 0 (by decide)) u54 54),Z1879,Z1879⟩,⟨(R Z2836 u120 120),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u54 54),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z334,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Z334,Z334⟩,⟨Z1134,(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),Z1134,Z1134⟩,⟨Z2080,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),Z2080,Z2080⟩,⟨Z3321,(R (zp false [33,53,54] [] 0 0 (by decide)) u54 54),Z3321,Z3321⟩⟩,⟨⟨Z501,(R (zp true [11,38,59] [] 0 0 (by decide)) u60 60),Z501,Z501⟩,⟨(R Z1251 u120 120),(zp true [26,28,41] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [30,57] [46] 0 1 (by decide)) u58 58) u95 95),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 30 3 (by decide))⟩,⟨⟨Z821,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u63 63) u78 78),Z821,Z821⟩,⟨Z1510,(zp false [3,20] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.2.2.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z905,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),Z905,Z905⟩,⟨(R (R Z1594 u32 32) u63 63),(zp false [5,9] [40] 1 0 (by decide)),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u56 Z2647 56),(R (zp false [5,18,53] [] 0 0 (by decide)) u54 54),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z188,(zp true [7,14,25] [] 0 0 (by decide)),Z188,Z188⟩,⟨Z1028,(R (zp true [19,28,62] [] 0 0 (by decide)) u63 63),Z1028,Z1028⟩,⟨(R (R Z1967 u46 46) u54 54),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,⟨Z2976,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z363,(zp true [11,14,22] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1160,(zp true [22,25,28] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R (R Z2178 u46 46) u58 58),(zp false [20,51] [40] 1 0 (by decide)),(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,(zb 11 1 (by decide))⟩,⟨⟨Z559,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨(R u30 Z1308 30),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z936,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z936,Z936⟩,⟨Z1756,(zp false [5,33] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u54 54),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,21,28] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1072,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1072,Z1072⟩,⟨Z1995,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1995,Z1995⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [18,27,57] [] 0 0 (by decide)) u58 58) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z390,(zp true [11,21,28] [] 0 0 (by decide)),Z390,Z390⟩,⟨Z1186,(R (zp true [22,38,62] [] 0 0 (by decide)) u63 63),Z1186,Z1186⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [23,53] [40] 1 0 (by decide)) u54 54),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [35,37,38] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [35,41] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z984,(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),Z984,Z984⟩,⟨Z1837,(zp false [6,20] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u54 54),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [7,28,37] [] 0 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1103 30),(zp true [21,25,37] [] 0 0 (by decide)),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2049,(R (zp false [17,53] [40] 1 0 (by decide)) u54 54),Z2049,Z2049⟩,⟨bk109.2.2.2.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z459,(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),Z459,Z459⟩,⟨Z1228,(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),Z1228,Z1228⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z755,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),Z755,Z755⟩,⟨Z1421,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1421,Z1421⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63),Z159,Z159⟩,⟨Z1001,(zp true [19,22,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1885,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u54 54),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z341,(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),Z341,Z341⟩,⟨(R Z1143 u94 94),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2088,(zp false [18,51] [40] 1 0 (by decide)),Z2088,Z2088⟩,(zb 3 0 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1255,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1255,Z1255⟩,⟨bk109.1.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),(zp false [3,24] [40] 1 0 (by decide)),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk113.1.2.1.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z920,(R (zp true [14,21,31] [] 0 0 (by decide)) u32 32),Z920,Z920⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(zp false [5,17] [46] 0 1 (by decide)),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2664,(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),Z2664,Z2664⟩⟩,⟨⟨Z193,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),Z193,Z193⟩,⟨Z1038,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1038,Z1038⟩,⟨Z1979,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1979,Z1979⟩,⟨Z2988,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u58 58) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1164,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨Z2202,(zp false [20,54] [40] 1 0 (by decide)),Z2202,Z2202⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1313 30),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u63 63),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,9,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [28,62] [32] 0 1 (by decide)) u63 63),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z959,(zp true [14,28,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1778,(R (zp false [5,53] [40] 1 0 (by decide)) u54 54),Z1778,Z1778⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,9,53] [] 0 0 (by decide)) u54 54),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z262,(zp true [7,22,25] [] 0 0 (by decide)),Z262,Z262⟩,⟨Z1084,(zp true [21,22,26] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨Z2018,(zp false [17,18] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,39,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z394,(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),Z394,Z394⟩,⟨(R Z1195 u95 95),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u58 58),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1365,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),Z1365,Z1365⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,18,53] [] 0 0 (by decide)) u54 54),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zp true [7,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z989,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z989,Z989⟩,⟨Z1858,(zp false [6,24] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2797 56),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1112 30),(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2056,(zp false [18,20] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z3248,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u54 54) u58 58),Z3248,Z3248⟩⟩,⟨⟨Z478,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z478,Z478⟩,⟨Z1233,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1233,Z1233⟩,⟨bk107.2.1.2.1.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 27 4 (by decide))⟩,⟨⟨(R Z776 u95 95),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1438 u32 32) u60 60),(zp false [3,5] [46] 0 1 (by decide)),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u54 54),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [7,11,41] [] 0 0 (by decide)),Z165,Z165⟩,⟨Z1005,(zp true [19,25,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1889,(zp false [9,23] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z345,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z345,Z345⟩,⟨Z1148,(zp true [21,37,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z2098 u120 120),(zp false [18,54] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zb 5 1 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1281,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1281,Z1281⟩,⟨bk109.2.1.1.2.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [25,28] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z925,(zp true [14,22,25] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,20] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2674,(zp false [5,20,54] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,19,35] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1042,(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),Z1042,Z1042⟩,⟨Z1987,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1987,Z1987⟩,⟨(R Z2995 u126 126),(R (zp false [17,51,53] [] 0 0 (by decide)) u54 54),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z381,(zp true [11,19,35] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1168,(zp true [22,28,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2206,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2206,Z2206⟩,(zb 14 1 (by decide))⟩,⟨⟨Z602,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨(R u30 Z1324 30),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2479,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z968,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z968,Z968⟩,⟨Z1782,(R (zp false [5,57] [40] 1 0 (by decide)) u58 58),Z1782,Z1782⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z270,(R (zp true [7,22,62] [] 0 0 (by decide)) u63 63),Z270,Z270⟩,⟨Z1093,(zp true [21,22,37] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2032,(zp false [17,23] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R Z3099 u128 128),(R (zp false [20,23,53] [] 0 0 (by decide)) u54 54),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z398,(zp true [11,25,28] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R Z1200 u95 95),(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 20 3 (by decide))⟩,⟨⟨(R u30 Z688 30),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1401,(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),Z1401,Z1401⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [38,59] [32] 0 1 (by decide)) u60 60),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z993,(zp true [19,21,28] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1869,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),Z1869,Z1869⟩,⟨Z2831,(R (R (zp false [9,27,57] [] 0 0 (by decide)) u58 58) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z310,(zp true [7,35,37] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1127,(R (zp true [21,28,31] [] 0 0 (by decide)) u32 32),Z1127,Z1127⟩,⟨(R u56 Z2065 56),(zp false [18,24] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z3262 u95 95) u128 128),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u54 54) u92 92),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨Z489,(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),Z489,Z489⟩,⟨Z1241,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1241,Z1241⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [30,53] [46] 0 1 (by decide)) u54 54) u95 95),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 29 4 (by decide))⟩,⟨⟨Z811,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z811,Z811⟩,⟨(R u30 Z1468 30),(zp false [3,17] [40] 1 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,53,54] [] 0 0 (by decide)) u54 54),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63)⟩⟩,⟨⟨⟨Z176,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z176,Z176⟩,⟨Z1009,(zp true [19,26,28] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk109.1.1.2.2.1,(R (zp false [9,30] [40] 1 0 (by decide)) u95 95),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z349,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z349,Z349⟩,⟨Z1152,(R (zp true [21,38,59] [] 0 0 (by decide)) u60 60),Z1152,Z1152⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,24] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 7 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1292,(R (zp true [28,31,37] [] 0 0 (by decide)) u32 32),Z1292,Z1292⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [53,54] [46] 0 1 (by decide)) u54 54),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u63 63) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u62 (R u30 Z1537 30) 62),(zp false [3,39] [46] 0 1 (by decide)),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨bk113.2.1.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
