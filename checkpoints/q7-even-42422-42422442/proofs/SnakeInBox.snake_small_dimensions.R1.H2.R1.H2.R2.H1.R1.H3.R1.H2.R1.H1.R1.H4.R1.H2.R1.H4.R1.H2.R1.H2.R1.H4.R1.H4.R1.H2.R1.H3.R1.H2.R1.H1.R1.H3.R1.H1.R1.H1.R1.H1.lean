import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158187999296) (lf 57349) (lf 57349)) (node (lf 33538393350157) (lf 8707800026287440527368) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 1044926379994841126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679219)) (node (node (lf 9597722763) (lf 105564391079976) (lf 9597722763) (lf 9597722763)) (node (lf 131954281685160) (lf 8560081960708442816524) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101272265) (lf 8560136024794692288562) (lf 15101272265) (lf 15101272265)) (lf 134156258083004)) (node (node (lf 972861642219094152) (lf 131956428636256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150620029098) (lf 1098966279941685268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564549) (lf 3457327)) (node (node (lf 126455112851590) (lf 950356289807319082) (lf 126455112851590) (lf 126455112851590)) (node (lf 1613893) (lf 1062963872007028816) (lf 1613893) (lf 1613893)) (lf 16846250155) (lf 3260781))) (node (node (node (lf 4630585349) (lf 86871619387416) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 8781316788803793485836) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 8707655929791062081578) (lf 132506252353737) (lf 132506252353737)) (lf 1117027414004498644)) (node (node (lf 11543879812) (lf 9150539916047970631720) (lf 11543879812) (lf 11543879812)) (node (lf 31339772796967) (lf 8781496932788888633356) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 1062953972912341048) (lf 2056415) (lf 2056415)) (lf 8523751489)) (node (node (lf 156134677889044) (lf 9371810782835944980538) (lf 156134677889044) (lf 156134677889044)) (node (lf 4362592311) (lf 90170691354660) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 3440955)) (node (node (lf 57727649128485) (lf 127558314950712) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035941177416278150) (lf 6936741473815424745508) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826438324303) (lf 3408255))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (node (lf 7449485355) (lf 6272631652368769122316) (lf 7449485355) (lf 7449485355)) (node (lf 8117540287063797563540) (lf 8560136020396645777450) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121131065)) (node (node (lf 12013756563) (lf 9150404810258172526636) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 846764700405825550) (lf 66524816023607) (lf 66524816023607)) (lf 1827023) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 9372026958916594040896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856891422) (lf 93469226237994) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 108807456308923179341512744) (lf 3391821)) (node (node (lf 128104447385737) (lf 738678308946083848) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 846766893926121508) (lf 128107668971721) (lf 128107668971721)) (lf 62129856946281) (lf 139648580960286))) (node (node (node (lf 9740205152082650513412) (lf 102265185058846) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 8781397853597086302220) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 8560136023695180660784) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 10671546515) (lf 139650460008506) (lf 10671546515) (lf 10671546515)) (node (lf 94902964506261946789871642) (lf 1044913185855307790) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1594336947366314084) (lf 3359007)) (node (node (lf 95119098552453) (lf 1004396184787566604) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 846774597218435122) (lf 1581121) (lf 1581121)) (lf 9150666052579048063144) (lf 3539291)) (node (node (lf 1053944578930204810) (lf 792708304966385672) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5436383245) (lf 6567806593440074252326) (lf 5436383245) (lf 5436383245)) (lf 132507192107241) (lf 1687630)))) (node (node (node (node (lf 1161938600137375748) (lf 113263120072776) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59927477723173) (lf 6124958620587021942796) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 8560136018197622521894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880243)) (node (node (lf 10403045515) (lf 136350717116456) (lf 10403045515) (lf 10403045515)) (node (lf 1378164162030911539) (lf 6936777489418304241676) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 14564270233) (lf 8560145031993947045938) (lf 14564270233) (lf 14564270233)) (lf 140204578889919)) (node (node (lf 221203) (lf 139654083887216) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 6936741465019331723284) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3260721)) (node (node (lf 26940786663461) (lf 950362886877184042) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 1071986464424575084) (lf 125908377215173) (lf 125908377215173)) (lf 7584194605) (lf 3457393))) (node (node (node (lf 4630814725) (lf 92369177608216) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 792721504743063564) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430984) (lf 7010564482205951082538) (lf 131956429430984) (lf 131956429430984)) (lf 8523800631)) (node (node (lf 113810124955787) (lf 9150666016837537234984) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407757334) (lf 8781505939988143390732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 8781505966376422457404) (lf 2056395) (lf 2056395)) (lf 8120967233)) (node (node (lf 10551960965571011592206) (lf 9371954898024021098554) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 1062939682751217700) (lf 8523358271) (lf 8523358271)) (lf 15638257863) (lf 3277117)) (node (node (lf 31339370061833) (lf 1071979319478042684) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 8781415881189735350308) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090831) (lf 92369177608216))) (node (node (node (lf 4765048839) (lf 7379535382582227583000) (lf 4765048839) (lf 4765048839)) (node (lf 7449485327) (lf 6936714439023520940044) (lf 7449485327) (lf 7449485327)) (node (lf 103367511432038938879508502) (lf 8560145027595900534826) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905708437736)) (node (node (lf 117108257235077) (lf 102266795671606) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953443865) (lf 8707610878401625505806) (lf 35737953443865) (lf 35737953443865)) (lf 1585320401457315920) (lf 3162383)) (node (node (lf 123708011454617) (lf 9150666047623862812768) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372703) (lf 1044928582776586282) (lf 106115691372703) (lf 106115691372703)) (lf 136905372803303) (lf 3457359)) (node (node (lf 8560081976655523119240) (lf 846764700003172360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 1062939679261130788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856913457) (lf 109962437656616))) (node (node (node (lf 92919001325703) (lf 139648580960286) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477609) (lf 6936741460621285212172) (lf 4362477609) (lf 4362477609)) (node (lf 5973385289) (lf 8560145030894435418160) (lf 5973385289) (lf 5973385289)) (lf 16846332141)) (node (node (lf 12282159239) (lf 131954281152576) (lf 12282159239) (lf 12282159239)) (node (lf 105016045559979) (lf 8560136005003482988558) (lf 105016045559979) (lf 105016045559979)) (lf 1925351) (lf 3522847)) (node (node (lf 1026915284316102788) (lf 846753701330124812) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738222010417) (lf 104464342564920) (lf 35738222010417) (lf 35738222010417)) (lf 9150666052578913616040) (lf 3440993)) (node (node (lf 33538393350187) (lf 7674647250169005228040) (lf 33538393350187) (lf 33538393350187)) (node (lf 1495254455284219916) (lf 6936768496512700645414) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 132507192074417) (lf 2031736)))) (node (node (node (node (lf 1138823) (lf 139651399532616) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 720657313635139596) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965263) (lf 8560172046994641551398) (lf 7583965263) (lf 7583965263)) (lf 1675405039932162148)) (node (node (lf 13624500363) (lf 7600923341861002149928) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 846753699786588172) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007643) (lf 9003074055346641010738) (lf 1007643) (lf 1007643)) (lf 1148555360443547838)) (node (node (lf 10671579283) (lf 8264979114614571089974) (lf 10671579283) (lf 10671579283)) (node (lf 1423172670715281452) (lf 882786895388934164) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 15906676933) (lf 3424567)) (node (node (lf 31339370061863) (lf 950373881993625642) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026937276696404100) (lf 6567788577942053109796) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16175177957) (lf 3277173))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 855771899526365196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 9002812842170206535722) (lf 1728659) (lf 1728659)) (lf 16712130743)) (node (node (lf 113260302033030) (lf 102266124582956) (lf 113260302033030) (lf 113260302033030)) (node (lf 135802505322663) (lf 8781587004781436207116) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 8781532987974186729532) (lf 15101305045) (lf 15101305045)) (lf 3162371)) (node (node (lf 105014166282395) (lf 8855337980866691924032) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705591) (lf 846768000148668454) (lf 69823216705591) (lf 69823216705591)) (lf 16040911015) (lf 3408193)) (node (node (lf 97318121824421) (lf 6493884492663606050824) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 8560081973902582349860) (lf 128106595147973) (lf 128106595147973)) (lf 140203773485263) (lf 92369580261406))) (node (node (node (lf 10134610055) (lf 9372026936926361485336) (lf 10134610055) (lf 10134610055)) (node (lf 4228210703) (lf 8707601870102859120652) (lf 4228210703) (lf 4228210703)) (node (lf 2023641) (lf 6936777509209513541680) (lf 2023641) (lf 2023641)) (lf 136905574121688)) (node (node (lf 116558232961156) (lf 136351656640566) (lf 116558232961156) (lf 116558232961156)) (node (lf 11511308765289750265880) (lf 6936768483318561112078) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1013431976714764496) (lf 3473689)) (node (node (lf 123158188531870) (lf 950352988990685192) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200551866551) (lf 96767761121328) (lf 140200551866551) (lf 140200551866551)) (lf 136905372803301) (lf 3473749)) (node (node (lf 1400875) (lf 738665109437841416) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 8560136017098110894116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129722695761) (lf 139649252048936))) (node (node (node (lf 756688309476966532) (lf 9371783745845017919518) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751766697) (lf 8707628891700623392780) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967257) (lf 8781713125362212110384) (lf 8120967257) (lf 8120967257)) (lf 16443613373)) (node (node (lf 10330573028832560988180) (lf 136352864600136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399583387) (lf 738678309751390228) (lf 103916399583387) (lf 103916399583387)) (lf 1876069) (lf 3260709)) (node (node (lf 3691323431) (lf 116009886548010) (lf 3691323431) (lf 3691323431)) (node (lf 106115691421873) (lf 855787294031331388) (lf 106115691421873) (lf 106115691421873)) (lf 7449960523) (lf 3309923)) (node (node (lf 24741897609229) (lf 7231970428395444469768) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 801731996895559718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057660081) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 131956428636256) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 6936642381429482881036) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 6936768498711723900970) (lf 7584096337) (lf 7584096337)) (lf 16443662549)) (node (node (lf 9463480452) (lf 9371810772940340330536) (lf 9463480452) (lf 9463480452)) (node (lf 133053390676114) (lf 7231970430594467725324) (lf 133053390676114) (lf 133053390676114)) (node (lf 1810635) (lf 1044938474622779448) (lf 1810635) (lf 1810635)) (lf 8523817073)) (node (node (lf 12550627467) (lf 9371846809433940754486) (lf 12550627467) (lf 12550627467)) (node (lf 105565801365676) (lf 747687708834709540) (lf 105565801365676) (lf 105565801365676)) (lf 15369543845) (lf 3277113)) (node (node (lf 57728185999399) (lf 1098994318964588586) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 8560036937906308562980) (lf 13893181639) (lf 13893181639)) (lf 1080994218402152620) (lf 3219847))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1062937482385784844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544182333624451366932) (lf 1062942977796014122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114783927)) (node (node (lf 3422773267) (lf 136350985551916) (lf 3422773267) (lf 3422773267)) (node (lf 1107986125593821334) (lf 738678309348737038) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 8707908141265799938108) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 8191075032088930599054) (lf 8855446067257749012544) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 1071947981517602854) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 3293509)) (node (node (lf 128104984289447) (lf 720654014831771656) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 6936777502612443775012) (lf 128107132035269) (lf 128107132035269)) (lf 1144046262788374734) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 9371702681051725103134) (lf 13356032135) (lf 13356032135)) (node (lf 7449600039) (lf 6494001588452941152268) (lf 7449600039) (lf 7449600039)) (node (lf 1728663) (lf 1044931877552980016) (lf 1728663) (lf 1728663)) (lf 2056435)) (node (node (lf 3691241495) (lf 116560715481146) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 7010564466812788293646) (lf 34638710399027) (lf 34638710399027)) (lf 843877) (lf 3440925)) (node (node (lf 1315106069726691365) (lf 1004417075240370184) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 1144019871287689398) (lf 1062946279820984368) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 136905372803241) (lf 3539287)) (node (node (lf 129205167038635) (lf 7674593206973476683784) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 8707800041680603316260) (lf 13893197963) (lf 13893197963)) (lf 7584161873) (lf 1490998))) (node (node (node (lf 900812294652502150) (lf 9371954882630858309662) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105564995944616) (lf 792710503989641228) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101272277) (lf 1098976173398360114) (lf 15101272277) (lf 15101272277)) (lf 137455329968316)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 87970862792724) (lf 138001528610987) (lf 138001528610987)) (lf 7047258149) (lf 3211559)) (node (node (lf 127005875314855) (lf 122606552809508) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304816) (lf 1062952876890751036) (lf 106115624304816) (lf 106115624304816)) (lf 15906726059) (lf 3260777)) (node (node (lf 59926403964941) (lf 8781496930589865377800) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 8560090982201348735014) (lf 114912858267791) (lf 114912858267791)) (lf 8892402629997261095088) (lf 123157785346106))))) (node (node (node (node (node (lf 90119) (lf 131954281152576) (lf 90119) (lf 90119)) (node (lf 59927477755949) (lf 8781587002582412951560) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191291231262545068174) (lf 7010609516003201613862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577896691)) (node (node (lf 10403029131) (lf 116559507521576) (lf 10403029131) (lf 10403029131)) (node (lf 1080969475564863656) (lf 8707655913298387664908) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711950553) (lf 8707709977384637136946) (lf 16711950553) (lf 16711950553)) (lf 2089087)) (node (node (lf 972865490711134344) (lf 136354475212896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9224227824150620029082) (lf 6936723450620822208532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7852564517) (lf 3178801)) (node (node (lf 1035927981128999046) (lf 1004399485335765034) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5704851525) (lf 1071971071261786192) (lf 5704851525) (lf 5704851525)) (lf 15772246187) (lf 3342701))) (node (node (node (lf 2483134469) (lf 8264852997332330070040) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 738678309214519308) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751240) (lf 9002803834970951778346) (lf 123159329751240) (lf 123159329751240)) (lf 2023543)) (node (node (lf 1171471) (lf 8855446054063609479208) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 9002857861673805905932) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728715) (lf 7674701321951836094524) (lf 1728715) (lf 1728715)) (lf 8523620417)) (node (node (lf 156134677889036) (lf 9371846811632964010042) (lf 156134677889036) (lf 156134677889036)) (node (lf 35738356211743) (lf 846766900637040676) (lf 35738356211743) (lf 35738356211743)) (lf 6912794663) (lf 3506491)) (node (node (lf 31338833158153) (lf 1062965523153518652) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 7674611236765148987428) (lf 1646665) (lf 1646665)) (lf 8523735119) (lf 3244417))) (node (node (node (lf 1006706695) (lf 136349643374616) (lf 1006706695) (lf 1006706695)) (node (lf 4228259879) (lf 6493992581253686394892) (lf 4228259879) (lf 4228259879)) (node (lf 9003002018649834406036) (lf 8707709972986590625834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306077753)) (node (node (lf 7748434236364146507923) (lf 9371765739143089799212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 1071944681774759950) (lf 31339772715033) (lf 31339772715033)) (lf 2089183) (lf 3227913)) (node (node (lf 106113677910169) (lf 9372062987713613070400) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405495) (lf 846770199171924010) (lf 106115691405495) (lf 106115691405495)) (lf 108807751456828358694338600) (lf 3457357)) (node (node (lf 128104984289417) (lf 747685508200841224) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013001) (lf 855774093315080228) (lf 119311039013001) (lf 119311039013001)) (lf 7584211053) (lf 1376296))) (node (node (node (lf 79791760605869319544422404) (lf 123155906297886) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 6494019602851450667020) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002143725928598) (lf 8707709976285125509168) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 12282159251) (lf 109964048269376) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 7010609502809062080526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1892581) (lf 3408159)) (node (node (lf 125905692598437) (lf 950356287794053132) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592317) (lf 855781796473192498) (lf 4362592317) (lf 4362592317)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 128655344099466) (lf 6936768480020026228744) (lf 128655344099466) (lf 128655344099466)) (node (lf 7315529741) (lf 6936741474914936373286) (lf 7315529741) (lf 7315529741)) (lf 132507192107217) (lf 1736788)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 6493893502061884063756) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 8707709970787567370278) (lf 1712209) (lf 1712209)) (lf 16846315699)) (node (node (lf 11476787339) (lf 139649252048936) (lf 11476787339) (lf 11476787339)) (node (lf 1378164161762451474) (lf 7674647252368028483596) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16711884953) (lf 8707718984583891894322) (lf 16711884953) (lf 16711884953)) (lf 140204578824383)) (node (node (lf 221195) (lf 139654620758136) (lf 221195) (lf 221195)) (node (lf 4362575931) (lf 6936768486617095995412) (lf 4362575931) (lf 4362575931)) (lf 15638241477) (lf 3162419)) (node (node (lf 31338833174565) (lf 1004406082405629994) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358554284229) (lf 1099008062188847212) (lf 125358554284229) (lf 125358554284229)) (lf 13429734148749317144620) (lf 3482023))) (node (node (node (lf 9463472261) (lf 7379454317788934766616) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 801728703997820940) (lf 130304812884133) (lf 130304812884133)) (node (lf 696403) (lf 7674647268860702900266) (lf 696403) (lf 696403)) (lf 16712130803)) (node (node (lf 86871016292486) (lf 9372026945722454507560) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642841255) (lf 8707745985290935238668) (lf 105015642841255) (lf 105015642841255)) (node (lf 1663131) (lf 7674728343549600366652) (lf 1663131) (lf 1663131)) (lf 7584096321)) (node (node (lf 10551960982613777399830) (lf 9150666026733141884986) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 765703206855852070) (lf 69823350956063) (lf 69823350956063)) (lf 15638257831) (lf 3162431)) (node (node (lf 57728186064937) (lf 720652915320127496) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 792723698129174564) (lf 57729796874249) (lf 57729796874249)) (lf 140203907735783) (lf 1245208))) (node (node (node (lf 9597689991) (lf 7600896311467144855576) (lf 9597689991) (lf 9597689991)) (node (lf 4228210727) (lf 7010501415318493364236) (lf 4228210727) (lf 4228210727)) (node (lf 1777875) (lf 8707718980185845383210) (lf 1777875) (lf 1777875)) (lf 136905708437720)) (node (node (lf 83572884127876) (lf 105565330604086) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 6567806580245934718990) (lf 66524816023577) (lf 66524816023577)) (lf 123709890961617) (lf 3375385)) (node (node (lf 105563922088088) (lf 9372026976508780085344) (lf 105563922088088) (lf 105563922088088)) (node (lf 140200686117047) (lf 1062942981286101034) (lf 140200686117047) (lf 140200686117047)) (lf 132506789404841) (lf 3375445)) (node (node (lf 1044928033423917192) (lf 936836692550746120) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 7010609514903689986084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584211025) (lf 113260972589096))) (node (node (node (lf 110511187370119) (lf 9371765731446508404766) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834161) (lf 7010528436916257636364) (lf 7583834161) (lf 7583834161)) (node (lf 8120901717) (lf 8707718983484380266544) (lf 8120901717) (lf 8120901717)) (lf 16846332093)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 8707709957593427836942) (lf 105016045559963) (lf 105016045559963)) (lf 1990887) (lf 3178789)) (node (node (lf 125355601207428) (lf 1004406080392364044) (lf 125355601207428) (lf 125355601207428)) (node (lf 4362575929) (lf 127554087092280) (lf 4362575929) (lf 4362575929)) (lf 1925227) (lf 3473761)) (node (node (lf 26941055131661) (lf 846751500763332616) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7674638259462424887334) (lf 1695823) (lf 1695823)) (lf 132507191877809) (lf 2080894)))) (node (node (node (node (lf 1204359) (lf 123159127523406) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 6272559594774731063308) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 8707908129171172032550) (lf 53331750412361) (lf 53331750412361)) (lf 13724918087124272316500)) (node (node (lf 1155085) (lf 8265006128515753967656) (lf 1155085) (lf 1155085)) (node (lf 102266796662930) (lf 855760899175546892) (lf 102266796662930) (lf 102266796662930)) (node (lf 12765696389844098957338) (lf 855787287454646328) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 1148555359906676926)) (node (node (lf 10671579275) (lf 9371783759039157452854) (lf 10671579275) (lf 10671579275)) (node (lf 12953559227) (lf 936830091722686484) (lf 12953559227) (lf 12953559227)) (lf 15906676901) (lf 3178809)) (node (node (lf 26940786663433) (lf 1044951123436044330) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358554259588) (lf 747687701855387684) (lf 125358554259588) (lf 125358554259588)) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 882793497290637324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 846770192461004842) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 927828394254614662) (lf 105564659515436) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855784546461073558) (lf 8707908114877520871436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843421) (lf 8560226102284798001212) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 105014166282383) (lf 9150485886046581620800) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 855775199403425830) (lf 4228341791) (lf 4228341791)) (lf 16577781927) (lf 3547567)) (node (node (lf 92919941079177) (lf 6936606350433440595976) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 8707655926492527198244) (lf 128107132035271) (lf 128107132035271)) (lf 140203773452495) (lf 1294366))) (node (node (node (lf 11208351879) (lf 92369580261406) (lf 11208351879) (lf 11208351879)) (node (lf 7449600043) (lf 8781388846397831544844) (lf 7449600043) (lf 7449600043)) (node (lf 1777815) (lf 846773490995888176) (lf 1777815) (lf 1777815)) (lf 8523833451)) (node (node (lf 116558434312324) (lf 139650191573046) (lf 116558434312324) (lf 116558434312324)) (node (lf 94300641436780481776779288) (lf 8707655914397899292686) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1013431976714764448) (lf 3522841)) (node (node (lf 123158188531864) (lf 950362884595482632) (lf 123158188531864) (lf 123158188531864)) (node (lf 140200551866527) (lf 846773497706807344) (lf 140200551866527) (lf 140200551866527)) (lf 132506789388457) (lf 3539285)) (node (node (lf 3959791659) (lf 6936714436824497684488) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 8707709969688055742500) (lf 1663051) (lf 1663051)) (lf 62129722695729) (lf 1409068))) (node (node (node (lf 900803497552822404) (lf 8855337962174994251806) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030833321) (lf 8781415867995595816972) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288921) (lf 9003074054247129382960) (lf 6510288921) (lf 6510288921)) (lf 16443482301)) (node (node (lf 10330573028832560971784) (lf 139651399532616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 765699907515662356) (lf 105015911276715) (lf 105015911276715)) (lf 7315726437) (lf 3309861)) (node (node (lf 6912663591) (lf 950352990869733412) (lf 6912663591) (lf 6912663591)) (node (lf 106115691421857) (lf 882808891795603516) (lf 106115691421857) (lf 106115691421857)) (lf 16040960235) (lf 3178857)) (node (node (lf 59926403964965) (lf 7674692286165279014920) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 6936777503711955402790) (lf 131405666967755) (lf 131405666967755)) (lf 132506789224625) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 136355548954736) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 7010429357724455305228) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 7010555475006696325162) (lf 123709085573321) (lf 123709085573321)) (lf 16712114405)) (node (node (lf 94567463469188) (lf 8265042157312772997160) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089973376620322962) (lf 7674692288364302270476) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2056413) (lf 1062952873400696888) (lf 2056413) (lf 2056413)) (lf 8523817057)) (node (node (lf 837756402512576650) (lf 9371954895824997842998) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 765702107344224292) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3326265)) (node (node (lf 57727112241161) (lf 122607358115888) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 6494019616045590200356) (lf 15503794375) (lf 15503794375)) (lf 1957999) (lf 3416479))) (node (node (node (lf 13221666949) (lf 113259898847256) (lf 13221666949) (lf 13221666949)) (node (lf 3288686631) (lf 1071944681640542220) (lf 3288686631) (lf 3288686631)) (node (lf 12544308436063486623764) (lf 7010609518202224869418) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781943)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 747685508603494414) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1040479) (lf 8781695117560772362300) (lf 1040479) (lf 1040479)) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 9150593972437638709312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 1098969579281874982) (lf 8523341879) (lf 8523341879)) (lf 66528037642281) (lf 3342661)) (node (node (lf 128104447402121) (lf 6936615357632695353352) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 7010564478907416199204) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788341966) (lf 109961766567966))) (node (node (node (lf 1122313) (lf 94568603549726) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 747674507715854348) (lf 7449403407) (lf 7449403407)) (node (lf 2023647) (lf 7010609521500759752752) (lf 2023647) (lf 2023647)) (lf 2056427)) (node (node (lf 10671562903) (lf 123157785346106) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399019) (lf 8560090969007209201678) (lf 34638710399019) (lf 34638710399019)) (lf 942181) (lf 3473693)) (node (node (lf 10773348923201055662084) (lf 950340894631034892) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1144019871287689374) (lf 1071953479075741744) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 132506789159081) (lf 3359067)) (node (node (lf 102266125508746) (lf 6494019600652427411464) (lf 102266125508746) (lf 102266125508746)) (node (lf 128656686538890) (lf 8707908128071660404772) (lf 128656686538890) (lf 128656686538890)) (lf 7584161841) (lf 1523770))) (node (node (node (lf 900812294652502148) (lf 94569274638376) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080969475564863656) (lf 6936768482219049484300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14564368585) (lf 7010609522600271380530) (lf 14564368585) (lf 14564368585)) (lf 137455329837244)) (node (node (lf 119307817394313) (lf 131955623329876) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816351084699) (lf 846764700808478740) (lf 102816351084699) (lf 102816351084699)) (lf 7852630117) (lf 3309863)) (node (node (lf 127005875298439) (lf 1004406082002976804) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624304800) (lf 1071960076145508412) (lf 106115624304800) (lf 106115624304800)) (lf 16846282987) (lf 3309929)) (node (node (lf 33538393350181) (lf 7674701293364533772296) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 8707664934791293583398) (lf 131405666967695) (lf 131405666967695)) (lf 1085498367919390896) (lf 131953878499386))))) (node (node (node (node (node (lf 155655) (lf 136352327729216) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 9002947931467330224136) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 7231970444888118886438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662515)) (node (node (lf 11476770955) (lf 123156577386536) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 8781442889593360089100) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 8781496953679609561138) (lf 15101272217) (lf 15101272217)) (lf 8523735103)) (node (node (lf 972865490711117960) (lf 139653010145376) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9224227824150619963546) (lf 6494019607249497178132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6778560549) (lf 3211569)) (node (node (lf 126456052375686) (lf 950357389318963242) (lf 126456052375686) (lf 126456052375686)) (node (lf 5704818693) (lf 1062977066146562152) (lf 5704818693) (lf 5704818693)) (lf 9224444023324234301610) (lf 3162479))) (node (node (node (lf 2483200005) (lf 8855148807692109463576) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 747685508469276684) (lf 103915728511117) (lf 103915728511117)) (node (lf 131955422773448) (lf 801734195918815274) (lf 131955422773448) (lf 131955422773448)) (lf 8523817079)) (node (node (lf 5301854223) (lf 9150593959243499175976) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680295) (lf 8560145011103226118156) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 8560145037491505184828) (lf 2056403) (lf 2056403)) (lf 8121098337)) (node (node (lf 156134677839884) (lf 8855446063959214129210) (lf 156134677839884) (lf 156134677839884)) (node (lf 69823350956087) (lf 936838893184614436) (lf 69823350956087) (lf 69823350956087)) (lf 16040927463) (lf 3522875)) (node (node (lf 57728185999397) (lf 1062972120223285308) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 8560054952304818077732) (lf 57729796874309) (lf 57729796874309)) (lf 110621361578709332567834702) (lf 3277185))) (node (node (node (lf 2617319431) (lf 139648178307096) (lf 2617319431) (lf 2617319431)) (node (lf 3288653839) (lf 6567779557548658819084) (lf 3288653839) (lf 3288653839)) (node (lf 9003002017000365523092) (lf 8781496949281563050026) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032761)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 6936714440123032567822) (lf 66524279136297) (lf 66524279136297)) (lf 1826975) (lf 3293449)) (node (node (lf 123705863954585) (lf 8855392028460266979400) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691405471) (lf 855777398426681386) (lf 106115691405471) (lf 106115691405471)) (lf 108807751488355205487591464) (lf 3359055)) (node (node (lf 792726454291169416) (lf 765699906710355976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035209) (lf 936838887815708708) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946225) (lf 102265856147496))) (node (node (node (lf 9740205152083657170950) (lf 131951999451166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362477613) (lf 6567806579146423091212) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 8781496952580097933360) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 10671546503) (lf 116561118134336) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 7231970431693979353102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1925349) (lf 3440927)) (node (node (lf 94569275629700) (lf 1004399483322499084) (lf 94569275629700) (lf 94569275629700)) (node (lf 4362592313) (lf 1062947379332612146) (lf 4362592313) (lf 4362592313)) (lf 9150634525732254580904) (lf 3375457)) (node (node (lf 1417261) (lf 7674638242969750470664) (lf 1417261) (lf 1417261)) (node (lf 7315431437) (lf 7010528451209908797478) (lf 7315431437) (lf 7315431437)) (lf 132507192107185) (lf 1835104)))) (node (node (node (node (lf 1138821) (lf 131954818023496) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 6936615359831718608908) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465225) (lf 8781496947082539794470) (lf 5436465225) (lf 5436465225)) (lf 9224480056519836713138)) (node (node (lf 13624270987) (lf 9371765736944066543656) (lf 13624270987) (lf 13624270987)) (node (lf 1378164162030886930) (lf 8560090967907697573900) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9150593986187708924056) (lf 8707908135768241799218) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 140204310388927)) (node (node (lf 483355) (lf 7379535399074901999670) (lf 483355) (lf 483355)) (node (lf 4094124077) (lf 8707655917696434176020) (lf 4094124077) (lf 4094124077)) (lf 15638241445) (lf 3227955)) (node (node (lf 22542605918217) (lf 950363986388828202) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561655931012) (lf 6272640672762163413028) (lf 116561655931012) (lf 116561655931012)) (lf 16175177963) (lf 3178869))) (node (node (node (lf 10000343173) (lf 7600815246673852039192) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 87970325921804) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 8560090984400371990570) (lf 1745107) (lf 1745107)) (lf 17114800375)) (node (node (lf 113259295359110) (lf 9372062974519473537064) (lf 113259295359110) (lf 113259295359110)) (node (lf 135801968418983) (lf 8560226075896518934540) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056347) (lf 8560172059089269456956) (lf 2056347) (lf 2056347)) (lf 1729451534196801600)) (node (node (lf 10551960982613777399822) (lf 9372026955618059157562) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228341815) (lf 792724804620124198) (lf 4228341815) (lf 4228341815)) (lf 16577847527) (lf 3350935)) (node (node (lf 57727649128457) (lf 6051162634893771505672) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 6936768495413189017636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507192058063) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 8265042148516679974936) (lf 11208302727) (lf 11208302727)) (node (lf 2886000655) (lf 7674584201973245181964) (lf 2886000655) (lf 2886000655)) (node (lf 1827033) (lf 9002866885365735079978) (lf 1827033) (lf 1827033)) (lf 1121531563521933528)) (node (node (lf 954846693886673028) (lf 123157516910646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511056563710617518104) (lf 6936741461720796839950) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 123709890896033) (lf 3408153)) (node (node (lf 123156108132504) (lf 9372063005305799114848) (lf 123156108132504) (lf 123156108132504)) (node (lf 140200686117023) (lf 1071950180540858410) (lf 140200686117023) (lf 140200686117023)) (lf 136904835915977) (lf 3391829)) (node (node (lf 1044931881915957384) (lf 1062937482117349384) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262138234951729288) (lf 7231970443788607258660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584210993) (lf 123156577386536))) (node (node (node (lf 92919001325701) (lf 8855274911780210950174) (lf 92919001325701) (lf 92919001325701)) (node (lf 62126769446953) (lf 7674611223571009454092) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385241) (lf 9002866888664269963312) (lf 5973385241) (lf 5973385241)) (lf 16846266557)) (node (node (lf 31337759285257) (lf 139650862661696) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 8781496933888400261134) (lf 103916399648939) (lf 103916399648939)) (lf 1990891) (lf 3195173)) (node (node (lf 125355869642884) (lf 950352989393338382) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362543153) (lf 129753110380600) (lf 4362543153) (lf 4362543153)) (lf 7449976939) (lf 3514795)) (node (node (lf 59926672416811) (lf 936823494652919816) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 8560081975002093977638) (lf 61028331806735) (lf 61028331806735)) (lf 132507057856721) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 6493920523659648335884) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 8781713119864653971494) (lf 6510223433) (lf 6510223433)) (lf 1675405039932047444)) (node (node (lf 368653) (lf 8855301938875533361192) (lf 368653) (lf 368653)) (node (lf 133053390700723) (lf 1062926485121597452) (lf 133053390700723) (lf 133053390700723)) (node (lf 1827037) (lf 882808885621522488) (lf 1827037) (lf 1827037)) (lf 1148553160883421374)) (node (node (lf 12550660251) (lf 9371810780636921724982) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 1062930883168108564) (lf 12685107373) (lf 12685107373)) (lf 16443547845) (lf 3211577)) (node (node (lf 57727649128487) (lf 1062965521945559082) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 6936723459416915230756) (lf 5302198343) (lf 5302198343)) (lf 16175177901) (lf 3449251))) (node (node (node (lf 11074117765) (lf 102264782405656) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 936836692819181580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135043605) (lf 855777391849963562) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 8781713105571002810380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810645) (lf 8707800054874742849596) (lf 1810645) (lf 1810645)) (lf 3219847)) (node (node (lf 105014032031887) (lf 9150512907644345892928) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 1044926383753330726) (lf 8523341883) (lf 8523341883)) (lf 15503777959) (lf 3195205)) (node (node (lf 128104447402149) (lf 7010393326728413020168) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 9002803831672416895012) (lf 114912455614601) (lf 114912455614601)) (lf 1144046262788374758) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 6715371534432717832222) (lf 13355835527) (lf 13355835527)) (node (lf 7449436175) (lf 9002749775282748817420) (lf 7449436175) (lf 7449436175)) (node (lf 1728711) (lf 855780690384846896) (lf 1728711) (lf 1728711)) (lf 8523833403)) (node (node (lf 2080579607) (lf 109963645616186) (lf 2080579607) (lf 2080579607)) (node (lf 11511308769138242289688) (lf 801718802756026382) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 1013431976714698912) (lf 3375389)) (node (node (lf 1351717) (lf 1004406080123928584) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 882802294725836848) (lf 140200551833759) (lf 140200551833759)) (lf 136904835899561) (lf 3359063)) (node (node (lf 10994736881380184383498) (lf 747672308692598792) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 647243) (lf 8781496945983028166692) (lf 647243) (lf 647243)) (lf 7584194641) (lf 100067101294636))) (node (node (node (lf 900812293645844612) (lf 9371846796239801221150) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607917) (lf 9002776796880513089548) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973286937) (lf 855781789896474674) (lf 5973286937) (lf 5973286937)) (lf 15906611389)) (node (node (lf 88520954929301) (lf 123159127523406) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 792721505279934484) (lf 105015911276699) (lf 105015911276699)) (lf 7852597349) (lf 3326245)) (node (node (lf 10847144912192706764806) (lf 1004396186398179364) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691323553) (lf 936852087324147772) (lf 106115691323553) (lf 106115691323553)) (lf 16846266603) (lf 3211625)) (node (node (lf 33538124898317) (lf 8560136001704948105224) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 7010564480006927826982) (lf 114912858300559) (lf 114912858300559)) (lf 1085498367919587536) (lf 139650191573046)))) (node (node (node (node (lf 1409359877) (lf 139654083887216) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 7674512144379207122956) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 7231916403891613597738) (lf 132505178595529) (lf 132505178595529)) (lf 16712114389)) (node (node (lf 11543879818) (lf 9150485872852442087464) (lf 11543879818) (lf 11543879818)) (node (lf 1499191) (lf 8560136003903971360780) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1071960072789655608) (lf 1810587) (lf 1810587)) (lf 8523817025)) (node (node (lf 4093812749) (lf 8265006138411358617658) (lf 4093812749) (lf 4093812749)) (node (lf 4362592315) (lf 792723705108496420) (lf 4362592315) (lf 4362592315)) (lf 7449944167) (lf 3359035)) (node (node (lf 31339370061861) (lf 1004406082808283184) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503843527) (lf 6567806592340562624548) (lf 15503843527) (lf 15503843527)) (lf 8523751535) (lf 3359103))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (node (lf 4228259883) (lf 1098966279404814348) (lf 4228259883) (lf 4228259883)) (node (lf 134704470204565) (lf 7231970447087142141994) (lf 134704470204565) (lf 134704470204565)) (lf 2039929)) (node (node (lf 10403094675) (lf 8264961094718503436332) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 765699907113009166) (lf 35737953558569) (lf 35737953558569)) (node (lf 778271) (lf 8781713131959281877052) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 9371954901322555981888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672799) (lf 792727003643379754) (lf 69823216672799) (lf 69823216672799)) (lf 66527500509225) (lf 3342663)) (node (node (lf 97318121808009) (lf 7674485120582419595272) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906181) (lf 8560090981101837107236) (lf 128107668906181) (lf 128107668906181)) (lf 1144045712696983758) (lf 113260301500446))) (node (node (node (lf 40134926082057) (lf 9150359766565317345310) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600015) (lf 6936723446222775697420) (lf 7449600015) (lf 7449600015)) (node (lf 2023623) (lf 7231970450385677025328) (lf 2023623) (lf 2023623)) (lf 2056379)) (node (node (lf 10268893319) (lf 131953878499386) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 8707664921597154050062) (lf 33539064487979) (lf 33539064487979)) (lf 942183) (lf 3490077)) (node (node (lf 1315106069458231300) (lf 1004392886252634124) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1144019871287656606) (lf 1098975076840013872) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 136904835670185) (lf 3391835)) (node (node (lf 128655344107691) (lf 6936741458422261956616) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436432397) (lf 8781713118765142343716) (lf 5436432397) (lf 5436432397)) (lf 7583965233) (lf 1572928))) (node (node (node (lf 1006739467) (lf 8855211866882985787432) (lf 1006739467) (lf 1006739467)) (node (lf 131953275011240) (lf 7010555458514021908492) (lf 131953275011240) (lf 131953275011240)) (node (lf 16711885013) (lf 7231970451485188653106) (lf 16711885013) (lf 16711885013)) (lf 137454792966332)) (node (node (lf 720660063086346376) (lf 136353669906516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109995) (lf 855771900063236116) (lf 138001260109995) (lf 138001260109995)) (lf 7315693637) (lf 3162411)) (node (node (lf 100066833784966) (lf 1044957720103157796) (lf 100066833784966) (lf 100066833784966)) (node (lf 106115624206496) (lf 1062953976402378814) (lf 106115624206496) (lf 106115624206496)) (lf 16040943819) (lf 3342697)) (node (node (lf 26941055082509) (lf 7674728314962298044424) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 846767993437749286) (lf 131405532717199) (lf 131405532717199)) (lf 1085498367650955440) (lf 109964048269376))))) (node (node (node (node (node (lf 155659) (lf 139650862661696) (lf 155659) (lf 155659)) (node (lf 33538124849165) (lf 720654015100207116) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 7674692302657953431590) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846348531)) (node (node (lf 13624254603) (lf 131952670539816) (lf 13624254603) (lf 13624254603)) (node (lf 1378133375436873746) (lf 9002803818478277361676) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16711885001) (lf 7674701316454277955634) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718)) (node (node (lf 253979) (lf 136355548954736) (lf 253979) (lf 253979)) (node (lf 9224218816401005428890) (lf 765693304271880212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906709733) (lf 3244337)) (node (node (lf 1384489) (lf 116009885696042) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266820) (lf 1099005863165591656) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1941613) (lf 3285391))) (node (node (node (lf 4630683653) (lf 9371657641756916432920) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 765699906978791436) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430990) (lf 6936777505910978658346) (lf 131956429430990) (lf 131956429430990)) (lf 8121147447)) (node (node (lf 9961593097067773902854) (lf 9371954888128416448552) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407855638) (lf 8707718963693170966540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 8707718990081450033212) (lf 1728667) (lf 1728667)) (lf 8121098305)) (node (node (lf 1302559) (lf 9150593969139103825978) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1044925284241702948) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 3178813)) (node (node (lf 57727112224777) (lf 1071972722408276028) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 8707628904894762926116) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735787) (lf 3342721))) (node (node (node (lf 2617368583) (lf 6863008534118911098904) (lf 2617368583) (lf 2617368583)) (node (lf 7449485351) (lf 738667308461096972) (lf 7449485351) (lf 7449485351)) (node (lf 729111) (lf 9002857878166480322602) (lf 729111) (lf 729111)) (lf 1121531563521933528)) (node (node (lf 5704458261) (lf 9371846803936382615596) (lf 5704458261) (lf 5704458261)) (node (lf 66524279136281) (lf 6936723447322287325198) (lf 66524279136281) (lf 66524279136281)) (lf 1843297) (lf 3326217)) (node (node (lf 123708011454623) (lf 9371954905720602493000) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117051) (lf 882798996190953514) (lf 140200686117051) (lf 140200686117051)) (lf 108807751488355205353373736) (lf 3408207)) (node (node (lf 1044931881915957412) (lf 792721504474628104) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443769540) (lf 1044925280483213348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211049) (lf 105564391079976))) (node (node (node (lf 9740205152083657170948) (lf 136350046027806) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583703085) (lf 765688906225369100) (lf 7583703085) (lf 7583703085)) (node (lf 6510288981) (lf 9002857881465015205936) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 12282224791) (lf 123158187999296) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559987) (lf 7674692289463813898254) (lf 105016045559987) (lf 105016045559987)) (lf 1990885) (lf 3473695)) (node (node (lf 125355869667493) (lf 76971384438796) (lf 125355869667493) (lf 125355869667493)) (node (lf 4362592305) (lf 103364830920760) (lf 4362592305) (lf 4362592305)) (lf 9150666052579047833768) (lf 3408225)) (node (node (lf 26941055131685) (lf 6936777487219280986120) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061718728716) (lf 792724797640802342) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 132507192074449) (lf 1966192)))) (node (node (node (node (lf 1204357) (lf 136352864600136) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 8781289767206029213708) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223439) (lf 9002857875967457067046) (lf 6510223439) (lf 6510223439)) (lf 2007157)) (node (node (lf 11476885643) (lf 7379562412976084877352) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 8707664920497642422284) (lf 102816619585683) (lf 102816619585683)) (node (lf 614427) (lf 9003056040948131495986) (lf 614427) (lf 614427)) (lf 1148555360443678942)) (node (node (lf 3959676955) (lf 7600896327959819272246) (lf 3959676955) (lf 3959676955)) (node (lf 4362575917) (lf 6936777493816350752788) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 3359031)) (node (node (lf 57727112241189) (lf 950367284923760682) (lf 57727112241189) (lf 57727112241189)) (node (lf 125357748953220) (lf 6494001601647080685604) (lf 125357748953220) (lf 125357748953220)) (lf 15906726061) (lf 3195253))) (node (node (node (lf 11074084997) (lf 7822176175558769311768) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 846764700271607820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1990867) (lf 8707664936990316838954) (lf 1990867) (lf 1990867)) (lf 16712130791)) (node (node (lf 113260302033034) (lf 100067101294636) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015642742935) (lf 8707800028486463782924) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 8707746011679214305340) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14167666968140198969408)) (node (node (lf 88521357615247) (lf 9372062984415078187066) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 91270202982438) (lf 34638576148511) (lf 34638576148511)) (lf 16040911047) (lf 3375425)) (node (node (lf 57728185999369) (lf 6272523563778688778248) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 7674638258362913259556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203907735759) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 9371954879332323426328) (lf 13355786375) (lf 13355786375)) (node (lf 7449436199) (lf 8560027917512914272268) (lf 7449436199) (lf 7449436199)) (node (lf 1777863) (lf 801737494453698608) (lf 1777863) (lf 1777863)) (lf 136905708339416)) (node (node (lf 116558434312338) (lf 131953610063926) (lf 116558434312338) (lf 116558434312338)) (node (lf 11511308769138242404392) (lf 792711603501269006) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 123709622460577) (lf 3424537)) (node (node (lf 1008911880453079192) (lf 9372063014101892137072) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911309471) (lf 1098971778305130538) (lf 105015911309471) (lf 105015911309471)) (lf 136904835915945) (lf 3424597)) (node (node (lf 1044931881915941000) (lf 6272631650169745866760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769480) (lf 7674692301558441803812) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584194665) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 9150422816960100646942) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333661736) (lf 8560054939110678544396) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288969) (lf 8707746005082144538672) (lf 6510288969) (lf 6510288969)) (lf 16443613405)) (node (node (lf 10330428896601853558792) (lf 123158724870216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648923) (lf 8781713106670514438158) (lf 103916399648923) (lf 103916399648923)) (lf 133056612319460) (lf 3227941)) (node (node (lf 1368103) (lf 950352989795991572) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 134151156957240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315742763) (lf 3162467)) (node (node (lf 33538124898341) (lf 7010609499510527197192) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465414) (lf 8707655927592038826022) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057856689) (lf 105565330604086)))) (node (node (node (node (lf 80273610948740) (lf 139651802185806) (lf 80273610948740) (lf 80273610948740)) (node (lf 95119232770189) (lf 666609714423037964) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965257) (lf 792726996664057898) (lf 7583965257) (lf 7583965257)) (lf 16712114419)) (node (node (lf 94567463469188) (lf 9150449844055423057960) (lf 94567463469188) (lf 94567463469188)) (node (lf 133053122240658) (lf 7010609501709550452748) (lf 133053122240658) (lf 133053122240658)) (node (lf 1810643) (lf 936852081955274808) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054)) (node (node (lf 12550627475) (lf 7600959378354602573878) (lf 12550627475) (lf 12550627475)) (node (lf 12953559213) (lf 8707709960891962720276) (lf 12953559213) (lf 12953559213)) (lf 16443547813) (lf 3227961)) (node (node (lf 31338833174537) (lf 1071972721200316458) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736546106405347334) (lf 7674593222366639472676) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906676909) (lf 3187075))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1044923083876270092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623812) (lf 1044928579018096682) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114783975)) (node (node (lf 3422724115) (lf 131952938975276) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 9003074034455920082956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794719) (lf 8781587031169715273788) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 105014031999119) (lf 8855392024062220468288) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 1062940782262845478) (lf 69823216705567) (lf 69823216705567)) (lf 9076870068535266164902) (lf 3260741)) (node (node (lf 97318121824393) (lf 7674476113383164837896) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013061) (lf 801730897383931940) (lf 119311039013061) (lf 119311039013061)) (lf 1080995317913796814) (lf 102265185058846))) (node (node (node (lf 11208417415) (lf 8855193846986918133790) (lf 11208417415) (lf 11208417415)) (node (lf 4228177935) (lf 6272640659568023879692) (lf 4228177935) (lf 4228177935)) (node (lf 2023635) (lf 936845484885475376) (lf 2023635) (lf 2023635)) (lf 2089211)) (node (node (lf 3691192343) (lf 113262180548666) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 6936777490517815869454) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3391773)) (node (node (lf 1315075283132653572) (lf 950373879711924232) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 864796144299327646) (lf 1044931881311469616) (lf 864796144299327646) (lf 864796144299327646)) (lf 136905372803273) (lf 3424599)) (node (node (lf 102815948431499) (lf 6936723444023752441864) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 9002857874867945439268) (lf 15772278987) (lf 15772278987)) (lf 7584194609) (lf 102266124582956))) (node (node (node (lf 7379454317793297612932) (lf 8855446048566051340318) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 6567833600744187363340) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901657) (lf 1044932977064607794) (lf 8120901657) (lf 8120901657)) (lf 137455329968348)) (node (node (lf 88520954929289) (lf 131955220676686) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 801728704534691860) (lf 105015911211163) (lf 105015911211163)) (lf 7047258181) (lf 3162407)) (node (node (lf 100616656707719) (lf 1004399484933111844) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115557105825) (lf 1044938478381236284) (lf 106115557105825) (lf 106115557105825)) (lf 15906726091) (lf 3228009)) (node (node (lf 59927477723179) (lf 8707709954294892953608) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967751) (lf 7674647266661679644710) (lf 131405666967751) (lf 131405666967751)) (lf 1085498367919587504) (lf 109963645616186)))) (node (node (node (node (lf 2483101701) (lf 139654620758136) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 8707529812508821061644) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353743) (lf 8560081977201117233194) (lf 132506252353743) (lf 132506252353743)) (lf 16443547861)) (node (node (lf 94567463469188) (lf 9371846801737359360040) (lf 94567463469188) (lf 94567463469188)) (node (lf 34638441930803) (lf 8707709956493916209164) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827019) (lf 936853181466918968) (lf 1827019) (lf 1827019)) (lf 8523751521)) (node (node (lf 156132396138508) (lf 9150449853951027707962) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356244511) (lf 801730904363253796) (lf 35738356244511) (lf 35738356244511)) (lf 7047274535) (lf 3391803)) (node (node (lf 26940786647049) (lf 1044957720908464176) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 765702100364902436) (lf 13893165191) (lf 13893165191)) (lf 7584211023) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686607) (lf 6125057699778824273932) (lf 3288686607) (lf 3288686607)) (node (lf 9003002018649834406084) (lf 7674692304856976687146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121131113)) (node (node (lf 12013707411) (lf 8855256905078282829868) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 792721504877281294) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 9003074060844199149628) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 9150666030031676768320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 801734202898137130) (lf 8523341855) (lf 8523341855)) (lf 108807751488355205487820840) (lf 3408201)) (node (node (lf 128104984289445) (lf 7674512142180183867400) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 8707664933691781955620) (lf 128106595131529) (lf 128106595131529)) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 9740061028098481635332) (lf 100066161770526) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567661961254) (lf 8560036924712169029644) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1630359) (lf 7674692308155511570480) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 12282175639) (lf 136351925076026) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 846754799298215950) (lf 34638576115755) (lf 34638576115755)) (lf 942187) (lf 3522845)) (node (node (lf 1315106069726666756) (lf 950352989259120652) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1144019321196298398) (lf 97867272749106) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 9150666052579048063176) (lf 3440987)) (node (node (lf 128654404575370) (lf 7674611221371986198536) (lf 128654404575370) (lf 128654404575370)) (node (lf 7315529797) (lf 6494019617145101828134) (lf 7315529797) (lf 7315529797)) (lf 111225344864161882050265136) (lf 1638472))) (node (node (node (lf 2885787659) (lf 100066832859176) (lf 2885787659) (lf 2885787659)) (node (lf 131954281685164) (lf 7231916387398939181068) (lf 131954281685164) (lf 131954281685164)) (node (lf 14564368537) (lf 7674692309255023198258) (lf 14564368537) (lf 14564368537)) (lf 1126034063100707004)) (node (node (lf 972865490711134356) (lf 139652204838996) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7010609527555859234970) (lf 1062937482922655764) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315693605) (lf 3244331)) (node (node (lf 126456052383911) (lf 950352991003951142) (lf 126456052383911) (lf 126456052383911)) (node (lf 106115489988768) (lf 1062957274937262148) (lf 106115489988768) (lf 106115489988768)) (lf 16040943787) (lf 3244397)) (node (node (lf 59926672416805) (lf 8560226073697495678984) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 936839987327336486) (lf 131405532684431) (lf 131405532684431)) (lf 1085497268139327664) (lf 113262583201856))))))
set_option maxRecDepth 524288 in
private def p24438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e3938310939713b42da49598ae61662358c6b100111e061b989ca8bf3014c0ef85c589d2061210ac2150e2a1a0405a895913b206d43c081df0af215fc2e285f88f03342c10ac681016a279410c8215011627f44ec81b513fe176c3c04215816a279410c8a010d0208544ec81b513fe174c3c0c5ff0fcd136e1a181e2842b02d44f289ed042a27cc1b4821914021c5468885bb05ae090c4fd82f313d2175c18887270e521acc35b870b0f02346c26d84df0b15346e15082889a2302d44f282471405342e00680851a3527f605a89e5048a26f24acc0b51a1627922fcc5f9116d255e69b89fc90fb04dc055471583ca02d44f2871513e608040f48203136e277c500808514091c560f280b513ca1c540f28095136e00d44ab8959013e19d43368cc68f1f1e3c3cc87748d031a040f28d108e2b280410281ed136e277c01a8085013d1b4e3cb870a8d7f1afc36946818e2a27b233cc67909361a0238ac7150a2605ac43e89b71a6a27cc01c8d2a8e2b34e438a4d4780b2118a38aca0110fa1c526a2c5250ac534ee29285608e6f1cdc3c8c7870f2121f601a887d045a34ec0b546b58d6a0c4269dca01016a279428689ff0ba606ac2ff888690fb02d44f281690a1a144c4ff8a010ba606ac2ff887c9a6b34e44fe8d3b0a26280469a8d43806a08a40b24d3b82ce085469d4d4180a60602382c7990e0934fe0be817f002213a40f14d3d8a2e059a69dc9df016a27942b4823f1a76014c4de4d3b93be02d44f28569048206042988a028f0702fc68f46bd8d7a1e0a37bc7970ded34e601e851902d5346e0b685191a3627f269ac3e5136d34b602a83ff0a5e0e822bac5750aee12ba694c9df13ca15a411e82ab13f503a6277801702f613bc00b863b01d20aea309c5170c0a05b40078296816b184c0d880b49a4706c4690816909c613946914d21801600340c08d1d89d2077a05ac0b51a23345c4fe81671a3a0592502c57903bd184e05a89d90c2628144fd4d09816e0a1a502c24b140a277a681c00d02d9281612c82571a111ad669487268c27184c50286b51402145c05a816d006a00f438acd21136d1c3601a816c8d6b276435a85e514061c3412789de8e1b179450180b50af2077c045825b13791ad668880b504fd184e4ec870d016a27b430989e90e2a0a7415189fb1a0627cc35a89ff037e14340b480351a591ad64f6864309ea066428f86b51a6a14fa69bc03d0a320e3a69ac0b51a6a173c5004d358b7e144c2cc85730b8e280a4dfc03d0a320e4235ac9ed0c8613d438689bf0eea1ad43c78615086610d44fe8d33807a14641c947158e1a26fc05a8715086a27f4698c03d0a3205b238ac9d91a6206fc4ff851f13da190c27a81870e2a16fc29f8d350ee91c5669881bf13fe02d44f6864309ea061c69987151a6b1ad43c786149a6727b4167836104fd34c638689bf016a27b468b89fd0a0210d469889ff0c8618540cc851f0f1e1ad438a8775059e14fc1b085bf04f534c605a8d2f8a1a059a696c9b71a5704744df4d298f2e1bf2389c5790b31184e38689bf016a27b405b860105420a2c38586b30f1a1c4c68b89fd0a0210d432086128e2702d44f682a10c021c344df80b705161c2c35987730e26061c0df89ff09ea190c28f82cf0a7e0d842df827e8e1b02d401c870d14023316289816c8e1b1c344db8039016a05940d889d9198a277c04b8081049a26f2662c0b5198a1c344db8d27810a077a691c1811a3300440ef470d807202d40b685191a411bfe22982ba816b0794111821f0442083c50089f3136e277c2b7807f1a4634644fe851902d6061c0d881bf13b227b44ff851f1a4e26fc05a80d109e610cc21e8a050c8618543c786b50eea150c1d1838e816b02d405f89e905ba0a840ea86ff0f261c341434d27936e04744f94d25896a110a68cc221136e088c68c4d23807a34861f289fc9a3f181414c4d1d806a346e4db85131a330f945004d17807a14640b44d15806a026a689c64513d934461ba89ca8ddf1dfc3c986ee9a1f160c04881e09a1b145c3028299001e05b2685c245048e34264de8a031a0f022c682c57f03bd340e1738293052a003c273816c9a031e7c37047578a2219da058c4490dca1e543ab40af815e00440584c9f8c0a1882404c809082e103440a4809901a104440443639a02327c1b18c969a030d941b58ca299ff157c0df8507046d33f6226844b011202342574cfb811633e62bc81e2899f12fc267868f095210022b4c9d913ca08ec4ef45678ad2138c2b34cf7897e10b423c846299bf130466f43bd810a084404b43b1877a0ec42314cf58afe16da679c58103bd33c618386678cce19942774cd399a605041e8c113002d0f2e1e8844f079533be2be857b095d33b6244810099d712240814ce98ece151e3cd874c8a8b151c26c854499cf1d3c3ca86d899cb1b5c3cd876699c70f642044ce18986118c34484ae99bf0e642034cdd8cc61a4a66dc65d0cfd3366331860b053116ee2bf81e28b7316ec27485b899af1b843cf86ca860318e41ad41058916040a07ec10508a603f2178c2f1011e078217fc301095a0bfa66ac56f0b15334e070811102813346284855e999712f40838cca999f163c2cb84ee999b045409d4ccb8646332606c812a8b8b280c50085c513c9331e0418087095d33162728cc3807205b2660c0330131) (q (ReplayFast.packedGroup 6 0x11cc25bc4b709910e2625a83889ab3130c6ac4dcf8916373a695c4c51a5535462618d50855b14cc1564c9f8a2e327a6f7c53119e933762618cdc99c71304671460d885e1832061c4310185135625f84d489a712fc26944d1897e1342222c42d0889110621684408807130420144d7897e135a202c4c1080910062608400880f130420344098982102234bc4c30d2d1a3e261868e8d27130c349410581be041209fc4c5027d04e626281388277131409d413d898a04f2348c4c30d211a5626186949b5b0d3c6d64d878c66361a691c20f1a4536463258649087e18ac6c84141898a05021cdc39b08c537b624385570c8d37ae0158070871310b430f83889ab318dc6ac4de98c3e18646ba4de78cae280a6f2c58d1b35378e260839908c5378638f86e29acf0b0c06b8d669bbf18b43274ddd81be04022efc6470cee14e42c385de9bb712f406a812a9bb3031c6c04ce78cb6196427744398856031c6c08ce7087136f66de86489bab01741648dd49baf13bc6a9862b0c8d374e2c88dd28dbf1ccc36f4dd5818e03bc6a68d809b9712cc6e54dd38b1a13ba6e8c4b31b310c8615e83209b9f18c43274a03898a0d545014dcd885610e26e5c4bf0296134a6e4c0c71acd371e36b87309b8b15cc6cd4d2588fa34926e1c48b0c953706316864a8d7300243b186b89b7f141c2774dbd8bc219e2664c4bd067a33221a8c4c306a136ee25e833919911d163cf874481e7331c6d040ef81e6111c0774daf867636ba6dcc4b31b3f12fc0a28d9e9b6f12440904d25885a3492190c26906420dba3c4c78b0f1136d622984610c9510fe31785490c8d0e261c4843e9b6319e46d8864a9a4b18746924d9788da365a6d9cc0b07c629726d8c5910b1a36326d7c17105511c063c587009b5b1314073811502810ad6307867885670acc23082b49b57126c24e830299e313146784da9897e367a6d3c3fb015d35b624e84951ad9369626186570c720d2c348471f8f361c7a6d1c42b070610da6d0c02b01351c3e3cf870e9b3f12142694d9d872a1d563cf87550891366e319863709dd366625f8421090213423a4c78b0e91365e06380f09b2b12fc6a84d938c62192a6c8c5511b1e13ba6c5c3131b15363e2c6865b0ced3336262834519991bf621686fc8dd31ccc3744795895a19ea388c7950e211da63b486cf8f2a1b3a6c6c62f0c5613ba6c5c65d0cf535c6261834d027612b434846e19ae21b826c4c6610cbe13ba6c3c42f0cbe18326c2c25518c9110e21684429b0710b421f4d81821a0c2c0904d4d8dae1b3266bc10701aa3534095407b99ae03c203cc079001601ea6bfc657096619ea0bbc5250a0e05da6bbc62d0986185c30d86571aed35f60638d5f8856357a6bdc62d1af3130c32b86909aef1a3c6bac5a70b5613ba6b9c48b01fd35c63cf87649adf13141a48d6d81ce04ea6abc48b1aad359e236842b1acd35ae3188d69890e155c327479d8f3e1e72678c34f01ce33321a8c35119e1358625f8d608e9b12f418f810f02551cfe3a6879b0e7d356e2458d5a8e9f1e543a74d67887603c46b2c74d0f361b326b1c6630c5a130c1a386909ac3120c6a84d5f887635763a787950db204826adc14301b603fa6acc5250d1d355e06f80fe9aab192c6a9c6170c3613ba36bc79b0dad354625984d29a9f041c6658d4d8242352e370879f0da9352623e864a9a57044c09d4d298052056a68cc0851a09344e29a853308c534462bf85b499e3198c501c6390d21280627489ff809a06024fec033013d27ee283856093db14242b0421b8a0e16620f0c08504360782382c7050dd927a629589fc93cb191429f49df8c8a171c29f49bd8a6216d24dbc08f095d0286287867a813b027400680a092af121c23148b3891604023c0c5310afe34640c244df8af20772156c609055a137c0c147798bde141c29581b90ac11ce62b982368e5317a42b047278a5606e46a044cf889e114426747158f0e1ca2385c5250b691c0e09983568dfb12c422146b78116077a35accc7013d1ace00580aa8d031d8c39c41d58b820752328c435070d15a627484ed030a137e009829a842b004400a818509d60a6a0eac56d0b1505de2f08562816b1e043408569036a27fc4f6821513be061c05a8a03053a34a46a489e90ca205dc16e89f3045608a450089b703aa0b3c38c86b70ef215141f283a312ad07563408569036a344c4ff41778ca202d410a8a031a5227a44ef829d0f021c540bb84df0ade0a24500870b04561acc39389f282ef194410a878113be1c540bb822b045a27cc4db807f0d6a07520bbc0b51a921a042b481b502ee17fc46e41778d0215a4501817702f202d410a8d2913be279411f89bd0f0205840b186fd045202046958cf08dfb08544ef80b513ca1a043288d490e2a061c4db807f03aa1bf4359870304dd194605a89e506da27b2324c64908a219423c0c0b513ca1e044fd8215047a277a3c0cd1113e627b405a89e506da1c543c088b28eef1e4c3bb4a038ad208544ef80b5140627926a4c569016a279434081b50bb627fa69ac1191a57045c00b4d11816a27942b489ed06d20c2410a89df0e2a22cc68889e905ba22c417f83431405344605a89e5042a277c688823d13f534462b4821513be02d44f282ab1407090411f8a03137a342e29889fd80a606122b4c215016a15a24ecc50d02d9) (ReplayFast.packedGroup 6 0x22fe6bc84511b2a3694189860b062e22fa56accc71dba025a546c24b04a22fc46858ad4917f0df413b8a8d167d22f645e86a5117d2a3674f8a8b03a61a9445a4a8b8d4a236a515ca2b058e22bc0e988c8945720c40e9883490bb3694189885d0c162cfa45cc8b911a23ab446f485d8cae1a4c1be85e50ce235e46d28313062e18dc32b86930ae616dc30584611af6366c2838513013a2d8c42e813f07f62c7c51581f1117128ae5468a8b0bb23a7a42ec85d145607c458f4b6396c6323c3208c7696c7191431f8c78918b11446c185111b35230645c88b50d4a22da42ec8c511822d8c42e4ef98a26059a77bc4b50b22187c33b4ef59172237c0ed832d168b074c5a24ef3806e3bc604080989ddf021404c4eed8bfe0fec2fb4eeb80721112774c039007a110234bc1850c6e14c434b4ee78cfa1e6433d4ee585fe0c0c08c81de9c3b38743714ee19b063b842214ee3999e19f2305c2950c1618243484ee18076032a76fc49b093a0c121ecc3d9002d2d3611f824916992ce61228b389dbb00cc01b84408f33195c6f287989d933b241544edb8a0e07221e8c0e1027e04f407283d09db3366c34a4e8b806a3a2a76bc081015911ce2398d969dab1504769c7610de93b461a2811506053b3e229845f07993b36276862081c30444070813a818704440614ecb852e00540ef411f88ce1b8c68086d70a8e1d9408f8dcd07c212da764c2470d0d3b1e2a08ec580c23b0e362877a9d830fec2134ebf8056026275ec3d507e13aee2ca867c9d7312cc72b4eb7822e0a5a72bcd790cae18cc33d8e570cf93ad630582969bd303946f4407b818e11b4083807a9b3b12e46ce4dc981ae3722759c1071bb53ac62ca86789d5f0e5405844c989da166203dc0d900f61322756c32d03a630a2269c45309a53aae2ca82389d4b3a947568eab1832081c5314ead83ce07f40fd8a689d5707bc0f88a7a9d4b3a945d68a4303ea2e6a752cea5148208045d04ea983ce07fc0fd8c429d4f07bc0f98c629d4b07ac0f48a489847319c54381f518453a8e01c8ea18a2e05b25b1c32f16c53a7e46e81d3116d3a7634c89289d37035403d8dda9d33196433e43b387820ecc2314e978a52149c231484d88ce11b4234884c9d2b145c3104e939cda339a483ce911d0e242c34f89069cdb14247364e91920a240434c89029d1f1f9c34c87ea9d1b165404d4e8b8a2608b40b64e879d0e1a94744c69b12113a1e480869912093a1626284c306bd03c606b80f09d070e0c6e64e81860633cc17f4e7f801a077a73ec41f09a9087610e8a0498fb07642774b0f961e10d463e40d3862639ba067c0d3001e033a73dc52b030939e600680729cef120c6c94e758e5a1b5272fc4b30906397a739c60f1b8117e604585f89ce3100c67a4e6f86860de2736c5070cf139ae2ae84289ccf399c33c4e69809a37aa733c5ef0c9139966ba868e9cc700c41c94e6184ee0de2094c0a50251397e32b862d1af61a3c1b98dc10c9e19f472ec61b0c2e14947294e5b870632aa72cc6910d2a370432786610cbe149428484ee9caf143c3104e558a1e394e2b984ee9ca3198c1814e4f8aba193a726c34b1b121a42725c5b30b6213ba064c4431b0619dc0648e498a220e3a664c1071991391e083812a9c8b0e842314e438a2a0e2a720c107024137962c88de49c7f118407f4e3d806e38ee28a83908f2f0e543cb4e39891638de2ac864e9c6b190c5b640b5874a14e41d480b48dc31b8425b4e338cae38c6316868e9c5f161c33b429185221832716c44f08be04022aac55509dd38ae23081028ed71d243b54e2981b6040a712ce250875389e6e68e258a8e1d9c25b4e23865e043c2644e218732109a70fc04d038d1206240842109ad387636b811e8ed3197433e44738ed211ca70dc35502750f9e1c083e69c3315643244e178902134a70ac1790c7614da709c04b00e538461a98e0c9c1f01cc00980ca9c1b198c3484e0b8e921b9a704c793079903be6b280ee9c0f0f5c2d484009c0b04540a043af875e1cfe39f84369c0733bc1fe83da9c030e642014dff887e37f6673867a816b02d40e74dfb80620e326fcc50f0c9937de040809e9beb120c268466d8cda12ba6f9c4791b2937a6070801686b304e408a83589b5f14541c74d2989661352382c15b0e0a09ba061c0e1018533fe298818499af161c33c4cd38cae1a4a3c3c0c71b2e0e0c3c3475b8d721d6a3d3c6390d211e96285838e8f3f12c423c84d08f37195c34747999bd21a3a3cbc3d507dd1e4e22e864e8f1700ec1c747879aca37323c2cce70d1d1df6016803108811dc667f85668edf12f466b476d898a334a3a1c6291b5d1cce2828d2883ab13cc0ea412d897a04b221dc42b087510de2158436825312f4094468789761a1a1f7c4b907dd0fc625c83f08e4b1ccc39246dd8eda1b72361c7930d851c5e3c987168e6b1e6439a46ed8f321bb23a0c78b0e851aee3cd86ba8e7b1e6c3a0472d8f3e1cf238ec79f0e390e5e39683968ec71cb43d347618e5a1df239dc72d0e751b163b186c48ebf1e1c3d247198f0e1c62270c79709c11ac63cb86b08ebb1e5c3c2472b8f2e1caa364c7970d9113863b784e08eb71dc427044938ec2124a3acc75f09251cf63ad84928d771d7424944498eb211221cbc73d072d002635d80089be3147c0ba44c981b204ae25e812a88e7))) (q (ReplayFast.packedGroup 6 0x30a45f08c2d106b0a8c41a48d98b2e027242ecaa703ca027432b81e110ba143c33d84e50a26236476f825f1b4a182c5228b63184e081c5324b6383de07c45444a45973a2ee40fa8a44959f2b3c5e781f115352c1e0f2827c959f07d40f78a4c94db30fc53682071745236632b81e103ca35e431986931b4a236242ec1e509ca097c0f08d790c66195c3498da50cfa19e428b809d10ba236676588d890bb3b7c305885c954f07846bc86330cae1a4c6bd8d9b0ae619f433c84b50c410bc655382f114d207cc52442f183f20bc2553ca9f17a607c46214a93952607d41038ba6952729c40f78a5090b709f4418c099046d1f5e63d8c2704962fca34bcc8b05b630ba2d8c4f30ba2162a152cc8717ee092c615409f84be07846bc845d08a2195c3498da5054a169c2d885730afe2a4c33e8edf0d2e15a4259800b0022013442d809f06f2109c0dc81b1079e21744048c7f190e30ac16d87d6854b35e46cd86571af211443ab86931b4a342c31b883102fe1a5c0db800b002607841bd8d7908c211446bd82a51d72034424e810102820532549c63702fd29f60c78195175928ae2f089fa825f04bc04480aa93db27b45158c4b03ea2a9a515c1f7041a29aa4f6cca7187607e454b48d99dca2a32462c0f900e122f62898168917317642a048b787f616da42dc27106f10a7e2338e2484bf0a7c12f88310e0309d43e9425f83c20a94259829f1af6097c1bc827111810b763228a9084bf097c0f08d790c6e35ec197870110b60b7416f82d918810b7665282dd1891216e6bd87e90fce0a94259885a8e0335ec0f08285054a36ac259870084bf078412f8378915f119c370485b8a761db6352888484bf07440f08285054a36ac32b86931af21184546827104ea16ec008800d01161db412f483591a221fc29d88ce84bf35ec0f08da504c20a141528dab0966195c349859b04be27b4468425f8e02097c45c88668e0322f446f425f9c460cb4373870104be05c43e1483183c20de23dbc5e50b3105260a48d94865f39b42b0429f850a079414f832f0fb50e2651381ef14450cbe14281e5053e078432b8693151a027418681d3012a29a2178c20b17410b1601a8164854b07846bc84510cae1a4c6bd8e570cfa1d5c6e2429f83c2195c349830305fe046468241e183c235ec3f4423d818e23f20f0c8af053e0ddc18983171af2195c34981e10286052404e823d058a1f4c17882a5152607f4102838885e30bc40fe820507120cbc3d9438997862d8c65042f1865a2a4a162cc55065a0a9619c87b6847b18cc22b86570d26130c11e82a5058a0cb43ed42c594fa190463686710ce631ac17881f918350a9616288b110f6216c45a832f0c8a1a9463488b70aa635d211ec7d30c66115c22886570d2635ec2618a8d0fb60cb411e86450c822fc46248c4d0ce219cc284862118962b541028a6a847b0cb432b86930b4e191432081d3189231342848d9a83c322bc18983171af218cc32b86931b4a0a940f082c5058e20a441a8831151a099c4208d750aa628ac1968645189107861528313062e35e432b8693159e078411e883508ae195c2618389186215cc33a88c505e223621c4c835116207fc5468b9f0712236606788d9018e2c1a618ca8d18712d8e2b985131b352b3e1528313062e35e456781e183c230d43e981e703da07ac5e18ca11d162a4a0f0c4570cae1a4c261857f03c20bc454986750fa608146504acf865a22ba152c8af053e0ddc6d283130c160c5c32b8693054a2b3c5468b62959f36946bc831706260a7c1bb88af054a115c32b8693098628ac1968c1b0c820bc43398c6c854b0a941638834854b182c32b8693189e31541528be71a162b3c1288a8d182d1d5e25a861f0eae360a5b1cc4f18aa0b7c60b4b338dae049258fcce502450a7e14f88af9b4a1f62178cd0f0afe0bc42574389896a1144774816d09ca231214fc8af163e0e246bc84511b2a0c4c18b84610cae1a4c6d28b6306fa09dc5468bf116660a7c5a04b33951a2ccc61a4bf1977e1a9474f4b33951a0a843228b33036e06e40818a2b18912d8e1c48d790c6e36945f8829f16c52fc66d28d790c6e05fc1c48b3305422da25dfc1d311b5231625a86571b36187c462867696c72da4152817f165d22be189831711622c7c18b8da51af20e24457846108a20df45b1829f05420b141638b3310f620c40db810296c70cb45b44b3f865a05c45994b1f9af60c4c6d28d7908c20c5c58f88d11a563bd258fcda51af60c4c1c483170cae2c7c4688b6905422ccc34b80111de92c7e433833911a12a3e0de816487130c4c18b86570d260e24546c57f03b927b646788bf8d4a233245ec8db0d4a237245cc8650d4a218a42ec85d117207cc0f88a8e91732efc0fc8a4487130e246d283130c160c5c6bd88b890bb30bc5ce820b14c91ca600a80d0871335e431b8da5117e05fc54688bf10ba35e42288d951b4a0c4c30583170c6e118432b86931af60df408180ff0e5200b40b28b5f071217a445e8b1f0c8a32321c4c3890c8a190464689ed19210e260168165071222f458fc1f310f606940c58bf8917b19145de4389805a05942b385610712034400a8097117a07e40f98a44917b21ec16288bc951b22fc6d283130c160c5c6bc86370cae1a4c6bd837d151a1ca661286450c8230b461885090e512a365158a8d18e9) (q (ReplayFast.packedGroup 6 0x10de3a884369e7f0e0c21bc46b086d3cf631d839a9e7714441c54f398cae0d5c3484f33883e1e7a1c7cd371e660e3a79bc58307b532ae65583e515353cd6629821118651bf623c86fc9e67144411844cf8b5e107c73e84cf09a13cc631c868e9e5f141c2af461f8c3e164433f459f8cae3aea208c411014a167a3a8c7490ea13cb601a8efc9e5706141ce85310811060e68981829e5307144f481ce9e4f0204792c04b01550ace15d82b30c6a0a62791c3bb077234cc0e74f21871a0e2c69b80310a16073a78fc5e30d1d3c762b7838a9e3735641974f19878a159a78bc03919893c5604080aa9e273a8c69b8ce49e2305f40bf80571a253c3e23c86fd1b5e10f2273c09103c5132627384c89e1b0ecc21447a587721e92785c2c711a53c26289816a9e0f09d41bf4f0588a2114c15b47a786961e9a781cf0316d9312e28b822118953c0e57f80ed1399038e15982bb01c60a62627c515189d3c0631c86949dff113425741d783ae0c1277ec51702d53bee32b867c9deb08c432d87009dcb0d1c66e4e1f9c3e073a618c33318613b5613a83789c3f387c0394e21879a38841e54405809a01d21ccc40508120e642144ecd89ca3b32767c41510193af60e982e48b3f167c75e4ecb801600340554eb98a96154c6c44ead9766397c6104a87950e10d450a4e3f88a238fa753cef902ce145c33b4e9f88ae10bc14c82b89cd3317463384351615204e1e783c90a160e4a39fc04b005601d21d6c4190822204a033c73f07590196032800100cd134e09e813f093a134a5c8c1a1172134ae24c8d2a918b00b44624e5f83ce3a9a171c51505c539660db8e689457149451548c180ae2302305c0850c152a3e0178a8e9caf022c0ed4e278906370270dc0e71c35389610984de9c07119c7134ddb81b6376a21ec4790879052624281489bf312cc6fa43d99cbe35821cfc407080a0e7c1ec4ddb828633326e2c6370c6636246ba869287df104c1ca83ee9afb12bc695c08d1c0533ae64d8a9107ca3252672c4790962360a650c62d133d32460de8168991f12b433e448d891a118a567cecf19d529b65678a6c991b09dc2ac81cc99170554178820915250bde17b84ae991319145d24c878e0208c263fc0d3030931d631c8c7498f33174572823f187931de2068e5a963f2c7c4d048af821e22ba63ac0df08c531b61a6809e915f22bc0954c6b890e393a248c2e7053111060b6827102d510f6258844085c710f41c842e185c6124417045558a9e15524bdc46d1af925de241862d1cb125d64bb897b131607ec4ba497b83d225ea4bbc99d12ee07bc4c1409b8016004404d4921806e247e2888392923b248448e869b123d02ce005800d016531a629581b10a1a05a40058180926b168c49a421d810a087262aced30a7d25ee0f3897a917b00d445e4c4f806e0e4a626c08503b5312e01a8168989314ac0bf495d989225944b581fb12b931266248977040225ea624c1fd040e267261ac6a3114930c60878dda985f14340e08c2d805e05a2608c1bb182130ae37986c500bd30a60308c278d8a1bca612c4e90b31307e1e28d4498370f1403a4c13858601ea608c52b009a060a5fdc53102fd2fe6029817c97ef00b403a4bf58a5613ba5f8c04d02f92f86026888d8a56060242cc4a1092a3aea42ac04300bd0ce642a88590672223242ac33f067621525e1c5030c0218425dec7c70f9a1a8c3e84bbb8a6206025dbc04502e92e8e26084c5015d2e7626084c30b712e4627c85c90a3a3b540ac4b638982130c2f085b895bb15fc29885bc95b7022c2dd4ad9898212fc21349a188ce12da4cdc5311a8125f6011815692f325f44d0899b034225e24cfc48b0c9d25f64be899f034a25da4bec19d035625f2565c487091601da553c01f02b5299602c80530805297e2bc82130d6d22de2b985310bc622da522c02302b5237669b838f0062073a46cc3bb1a6d2306230868f0d2214c41578184917f181414b485d80563bc242dc47d096a18746c14835877e142c01883908faf141c6fc476d94f62eb41058c628e0307740f1808504711ace018850b077e0e3a34bc5790a2608642cc460b842e34522d8c2750b69078625a8392813f078404f83788adf144428a86788a772ed41038a8685b71acc04c42a5854a31045e881e718c10a9615281e903f62e92152cbb103de307a0afc15f17a22a740fe8c6082bf057c54081fb149d057e10382011761027e04f81e11af218dc31986571af636945538e6d10ba057c38082a5199e09c433e86790966145429d85b10ade0b6a2d8ca5f18260f94608456f896615bc0b888ce8adf15bc0b888d08adf05c445f453b83c2195c33e84b31af60b6c3f3853b0fd10b6e443876d11110a96553885d03c21c0432b8d7908a21d5c6bd8eb91181057e0af825f84ea02720afc85d0cae35e455381e11cda13c4272809f04be18dc3498da511b219f433c8517013a09c410885b71dbe182c3eb815f07f60a946148ad9049a2fd2152cda503c2195c33e8edf0c16097c1528bf904ae2b6a152cda503c2195c33e8edf0c16097c1528acb04ae2f82152cda50c16097c16d88dd0b9e2fec1268adc82bf078412f8da50cae19f476f860b0fae12646bc845d1af6100c152808110b600640af8bb717762ef441a8b9082bf29143ed815f0d2e0b6c37a856f19121af42d84a45984a) (ReplayFast.packedGroup 6 0x4404c4fc98aba0a2a7e3c1471b293f160a38df29f83339437e803b096211e47e084d09ceb12ec215810d1bb2195473a4fc3896a12ba7e0c7a50c913efe243864e9f7b0cd42d186550d0d0a2e24383ce800f0fec2dc4003800e000c150828b1f7713740ba4fb9988230247dbc24d15d13ed62ca82e49f670d4c6bd49a1882a2682077c2c9018e01740774083810602627d8c42f053131d62618c74876b0ed458e4faf83f22e6a1dacb3d03e228a2027c3b5009e0e827a1c5031e853eb606f80db06ad3eae25984d09f530d442c08a8d0d1d255e2b185610c62255a72fcfa91d52397c60c4fa9975a2f4c0f68ba0892711f425a84929f4f065c4e44fa58346065c5ca4f1b980e062c5e74d358cae3c6a3a6c1bf1a5d075e69a81d6888f111c3a686d49b53122c31680db098a05146d48497093612742318e311a5a04e226bc14509ad3e8e09980ae8ed7007427a83a9086a0e1c3b585429f43087c5474f9f89fe082c5224f9d8c620ada6abc347013d04166ab8105005a034275ec343062605341bd4de19bc21c92706c2771a812e260a38d609707034408045a98b52108a3a3c3171da91c96086830d1d791ba66f285e50f351aee1a98e0d0d26118422b8d7d1c09149e02c8180892719ec324864b0a4e339a172c65d062a19f2087c31f07aa041c25e84930d761ba43928747021e0b9412a879696b71b5c7a0477d89621df47874b398a0e192230ac5010c2924fe285839092770ee41c544d7890a135a39bc1e50b31185621a86510e6e185208dc11b127624fc3528699127923b648588ed0d5224121acc35906b92b0e5c18b5b16722b0a5c1cb830492096c5964b83957e091c55d4b819702172c2ea8b8897032e0c2e18b80812f025c04181388cdb19b44444a938022003403842f185e22a4c10681f714813e6e62e8bcd031230127ccc503004a0572455c021115601827cbc4f902b92d7e1508b5e9f17062c0ae4141895a0502078c2bf01e11e162d78d9b0f0938ae0258ed681df03bc2b44d718cae35f4347494d92963884214494b890e120c214494987ae10224a0c3ab1019046e08d89410d421aac4a6494192921a8c4a7493f9276250434d893892771a7435386a91295046e49f893a817b02f408d4be5862e19e2455cc270e6522a604581e2914b22ac45488a50d3e22b2455c8ab114e1a6445148ab8d361a944554bbf839e071c026818496af2d5c7c54b5f8dee1b4c5db84dd05152cfe312862711a519b6445869b110904d65b48b4105be2d7a081c02f01ff14340b5406d80da38ac07f81030d3604d2081ce2b00da03fc08188b50cda09d46b8466d81fe0cc60a1837c8207050c6ed81350d061a6c74388db119a0cc41be81e504ee395c5df810317c904d66ed8143167e35c41be813504ee19b26b8c09f1d0d2cfe04f88d28cdb027c4454135813e2cfc4704103919a05c444240ff869a1f9434d87ea80db014c7158d0b0286036c2628d7117f209dc1be837f026a06144f485fd0bee19b407f81031a2601b471fc431085a0342336c4c50896122421183f50cea19b26b8c0531c56050c06d81850a6635c47434e2b8286376c06d8d6f069212b40898111027e0acc02980171c7e00b40818e2b090a0adc14c84eb06fa280c0c082771d0d38fe0a18d6f0226044406d8349027e376c1598053002e38fc07e82b700da0a642758d409f2b181414a4f9380863dce00d80608edb1db47b948af81b222ba7c8c0310a2a18741c94f678c5e18ac2778d531ecd3e3e00881809f1b00bc2204bc797562f1c0ca8b929f172c7459081ab164d1db67c5876d03f607f454f476d9f162a0c103876c9f17082410581ff14f53dce7c58f73148608343b64f7384063dca7c5cbb314a208045e94b5796ae06840ce8b6a96af2d5c0d28b509c8b344c72242a98c520aa22c0c58103b93e2605e80ca9f0f0d4431c81e30b021a3a331c6630d1d3e1617985ba9f0708646624f81896a18746c54f7f8b06077a74dc0c71d353a0e063876e821f043c18f812c9a5712ac69542918c6a0a422b4c4691d05139e2c184e6842b0aac17982150ad2078a56ac42d15a9032625a80c8875f11a41d7478788da1e1a726c6391c991bfe37f864e9efb11f430e8d928f27113c3c9494392861a8c355881c9ef714c46884f7983720a027bbc5570c913dd611a8f09045d3dce1028a489ee318bc3274f6f8aaa073a7b6c54d0c9d3dae17382ba9ed310c4217829689c31384308494391da1a7c474493f92861a7c49f4f678aa21922676c40f0fc101ae0358cec8ed71cd43ba43f18d1e1a442cd831b0dc204b424784b70ed60fc234ac63906961a521cec39d08c53d966c38d749c5711447154f63818e10ea23dc33d00f5111632b8ef71b89110e221844508f634da6e2cdc50d213d86449869b11313d7e0f98b429ebb007c27f815c9eb702fc7acc03901a10b8e01d82e29eaf082c5ac4f55889e100a7a9c03902c938be3078e2e9ea307ec5c84d799aa211446bc4f4f8c320a423a6cd010e993d3601c8efc9e970c3c7a04f49806603321f3c3d507cd3d1e02580169e8b371c0914f43803e0572270c4e10f193d0604a812296e30bcc5b84cef80a602aa21bc383086e1e5a425cedd0131133e26785af083e126424d840108ba1a3a424c84b081a21223cbc40d0f2d0f6e2578cef07b51d4616082cb1065)))) (q (q (ReplayFast.packedGroup 6 0x2736083846d1d35271e42d861d096a15bc6ff49c382fe2fec31b879a87a32fe40be800b07a1270677c8d3d0cf126e669e8e1b02c926ae6a680f08f6f052c6f9473b896a195c773473588421e7a363c4831b951ac62ba86768c2b0e8c79d8c768b13010c1d480610b0f3b0c2a242c58ae61eda03fca2d00fe07e4162861489fb1a8c42242c5858a01fc0fc85d31fba28ca162ca2d0d620b1403f81f903ca13f404e8a3689fb01fc0fc858703ca13f43a68fd889fb079459b438185ae0a6a162ca2d00fe07e430a838107520b1403f81f90b0e07947ed8fa1013a26aa1c0c2c500fe07e40f68a2d070213f458e8d43145113f61c082c500fe1b1c0fc81e51a86162427e8a308b13092c1298251144a28ec4cd8a0689fb0dc413c438180fe07e451681e5070200844e684fd138207e40de824d0e6913f60fc81ed163a271c0d989b9049a2cb21c0c07f03f207b451681e509fa137428f8381163a28a4596803503663a845a88589138d0e0627e851f09ba01fc0fc8a2d03ca270436381b1165e289401a8ea107022cea363ca2d0d6301fc0fc861583ca27322c4c38116b913f60c384fd00fe07e40f68a2d03ca1cec2c48b1d145226e401a87351d422d445ae86430ed6150c4ec8af48b131cec30a807f03f207942c481b1144a1b1c55d4589945a1cec30a89c1030e01fc0fc86b114462ae404084fd03ca16244fe854115e21dec07686c500c91cee03f81f9145a0794126873b138606c44e6c09d1445270e04e8a24938327344e181b1138127360db81bd163126e60f28b1d14522afc0178df68c2b061c03f81f903da28b40f2824d0c2a1cd45aa81bd14462ae43c7c02b1bed1cd60f289c1135626e4363c0351bed18560228ec509fa3fc2162c07f03da07dc516858703ca3fbc5b78b53006a0b140d88b31049a37dc56042c58b0e28b41628fee804f009c30a43818c8613f40d785890c221e3c2a2407f96821b1c1c08a2d1636079403f816502ce00e4017850d15e627145678b49035e03b441442c583ca0b145b7407f945a2c6c2c3807f19ae061c3638b4709fa0e041d18a2d1636161c0f2873b00fe1d347d081b1169e2d244e28b2b0c86147c7f285430ed6289c3ba8af3006a1cd239dc5871fb5194601386508d8f28b458d85d383ca34c227dc6c100c513c605b8b5e870328b458d873b0b0e28b458d89cd09f61b1c0c381bf169213cc0d88b2b0a3e27141d483811682079403f8b4f0ba6190c01c84f10a86289c4ecc7750e6b1cd44ec46c789f628b458d81e50d8e1d345a446c7945a2c6c0f28f53139a27145168b1b03ca345c5a383a90ba72bcc4e28b4101fa03b441c44fb945a2c6c2c381e516b23f6401a816503ca28b458d858716b23f6401a8b3d1d422d3c27d89cd138a061c3638cc30a1a14645a48b470752174c4ec86810ef638d42a249d980420ea41c3843301a200544fe46c7945a2c6c4e689c515e61b1c39dcd37168d1b1e00e818703ca28b458d858716b23f6401a89d90e761b1c5a080ed14220ea45a48b378a1a1c324ecc01d03ca28b458d858716b23f6401a8ea1169e13ec32883a913b22d224e6ca2d1636161c0f2802f166e2d6459e8fd916ca06cc595824513992d960f2802f02c92cde5168b1b151f07945474a2d83e6082c7ee8a269423018c02189cd9bee2af2358cb2103e62d0203fc1e51a7a3a8c28b8ea10e1a061c00c803d005e28445ac89cd0e9a06c45168b4b15fe2dfc5c28f03166e01fc28f804500c61b0437b86b1176e02dc14e861316c928b60fc8fde9423061c0f28a111fb228e451989ab0e9a06c427e8a37144a28b41d4851f008a03b403186c70ec23fc62c4854096df2dbc5178a2703ee28e27f7cb1b165207dc5914f438a060ea40d38f430de21bd43c887610c2213742a14f5f9fde08247af4fef969607bc5bc421b8bde086a4e6c9cd03f227127f6c1e502cd32460178c909fd7202c3fe86a310213fa67f48b1b040e2d0a7f4c1f503e22c8a5c5c5431d86018a278c1e51d46330c278851303ca1d3400d8039171605940c381b11fca07e45c28b7f166e147c0228ec50a853f9e32188429fcb2d2c7efc3e5168d2dfe5c283a916fd2e2e0f28fdf17153f865a481f516ed2e2e661850d0a262e2a7efc1e503f22d3c661850d1fcd38d63218b4097172e2c71a8b8496df2dbc5a581f516f12dbe10681f9168518fe31f8b6f0c8a2e1a31fc6410c7e2daa51ec1e51fb63f745aa8fe11fc6144c7ef8cc3007a28f40f58af3168e19c45a784351fca1f8a7f3cb410c862d2251ecfdd16aa3f847ed8fe70ce228f27f3cfdd16aa3f8c7f08fdf007a28cc0f28fdb0a26330c50884350fc6183c7f2c6751c353f8e7f18a2703ce288a7f1c1fd03d62c6a7f0cfe1040207ac5a14fe1945e07a45134fdf83ca33147ed4b559fba3f6c59e8a2903ea2d4c33a8a2903e22c740fa8b530ce207942898cc315ea33145ae8e1b007a2d5421a87e29fbb079404e4fdb83ca2d6404e8fd896b32d6410281f916792d665a581eb16b13f665148a3903da289a61acc35115938262438e089c9f121c3188e4e9faf1c9c3244fd58d422412775c0530159386e01e8eea8edf386c2568a0280f70c8c15f807a863f031c18f830b0edd3f4e351869d12053f4634d88ea9f9f0c3c132836e9b9b031c6e64fcd8c3a11f46e04ccd828e33342298fc69f97) (q (ReplayFast.packedGroup 6 0x309e216843114a303e4066478389f2147c2df818b0d133e5c37a876113c9133610481ef1329121621684311e910fd62258efe8603063400f80ed18563e2a17cc1e9153d0bae17582f914c607dc53d42f9841a07e460c42eb950630840fa8c6285cb0b940fe820503d62e9a172c2e514a2079c53842e583da07fc520412f9a6e3d346c140f584e63c4c0e5406989c613942da405582660dd417283010cba0b94099837501ea01540a58fa302a2107c14082f906ba0ac4180845704fe13341fa84c1095e04bc17580690396088c33e42f982660dd47d184c107f205442668457029612141fa84611c1a107c140827f1b4e015417c8689025e014c03481cb0446058c2c28d9a85cb04cc07a8da706ea0b941ae866306ad0b96099837500aa052c7d180f502a2107c140848504fe13341fc8da70982037c70a8c3708c6383c2178ccf05c911a62348da286b7106440540f582660dd407a405586ea04cc02a85f301eb36ac0a8405586ea09fc07a831500a902fe0098015015501561ba813306ae0d6c0a88055089638d202ac1331f460dd476587270502070c3c1815106020d6c1ab84c102963eb424282b908c6377405f805519b204bc06884b1095d1e0e099837506b60d5c7d184a907fa3cc239cc5b51a221ce23b8c5090c410be667083f509a103d61ba828103863e8c099814b02a2121407a810108b2014409780ab011a386a07ac37502663b2c7d180f50112023471f8e1a81eb0dd4099814b01ea1e0c0a8848505f23e8a20dc01f02ae309c03142f981560154009827f1d9613040688e3f19ee12c474b82f909a213041fa841b05ee02643b8478386ea04cc0a58151090a0a040df81c304fe1c9c7d1835706b63eb46ee863905721e0c7138e291c6b125c2528f311b4e1342714c639098231d46f18e9700aa3cbc0558081011608da70dc151098212cc257865d0cae0d6a707c3571e620d6a706c2f708c60c06180835685f318c4316835c85ef0be417b4b8f836e2e3a5d5caa117aa082c65e4a87950e29fa5cbcb971c1a2eac0f58b9e9c1b07f40f88c16876b3f8c1da4dff95ce30fc1268c069b9b04547284dcb9c9638ca1c0c2cf06220a741c04d4781020fec7754d2b8bd63b02638c01b10a930562368dcc8efb11e43be4bed8c723ea25b4c43116d12f1e2368f628ca314043284b51896639f2332c66516a12eee2518d2a917b08b445e409181223cda5c3c0911efd1ade6a084e90d6d032623f80c896db3c8c7904b6988b23a7a5a8c6351e9d2d362598eba8c3f12d430f40cb8072032a55ece85030a015c6a3432d8c5e14ac4cf406d9d0e0c4c47083170fa60cb406d806d027204fc089837103b6074c03f8abd167a2d045a58b4d0c82191433885e1170d0cb618988e1062e1f4c4228bbb11a60b1c0e9832d16822da40ed81dd09be0dc4006808509ca2db45a8816d14452eee18980e7069204fc070837d159e38341594bb1818e2112148c66505211db63b682390fa52e660768062971f01345dd42ef89fe056a060c2ef0182347a511c1ff040a288a5aac19303221ac2564c371159128b65168b55178e06440cc8bb0945b2e3c516819d034a2fb25c7cb93171e06ac5cc4b558312063c5aa4bef898a12bc22c813a95df103c40a4ac99cae2b22553c4ff154d2b0e18b8e5715860c5c564c13d0226076a561c31706e2395c5468ac2941f283c60a82491591283e123824515dd28261028a09048e09145074a0994c209245044a0b94b22a1412d8a0a95a72fbc638825b15a536ee07382b28eab122c0a18e28825b0294193812c897311ac21584b9072a1d526d5c4b309aa3eac242814a8f2f11443cd476589663ed2237c46f0f2e1d143b24d91890e0f326a6c4611c71352e18d8e469a93031c078412981aa041c0944d438d4e233a66bc3830871323e21e8ea319c905061aa8a0301ce05023b2c765191d322e20986e085e31f4c64582f099870dcc04f4c8f881e12da63bc97b0c1e389a62cc1c10205315e7af8fee986f129425084628ddf15b427f858b0dde2a9a600c5790d6d2a565238a6703e62a525ffc49d191d2f9e32e8be697d73a4c33e4be79b5619f25e2c58d04fd2ebe1bc837f02663c9251bcfe1146d2e5e53c8a4703ce299a15ac59505692e162ac85f6938f11f44e34b7f9dfa19225b2c9d303262e52276ce8103be13b414b4b5f838a39ec0e74b5d8ab217fa5aac18b18b113867b18dcd0a02138259dc63116752d263188e369677120c71b44218c3a3f02145c4831b3210842ab8d690962192422e828a966f0d5478047558eaa1d2c79f4b3588a21a3a596cee91d412b866008ae1049a30da4e6c9cd06d63a0a28ac5730b6d0a2e1e3828b0a2a398a206cd471c89019e2348383081a0e540334b1b857e3722095c1071c82352c0954b19891635a42ab845d0c920f1c7c883ce95e30f1421449e1966a069458c45498c5e152432749d593aa315c5ff8189178927564ea8baf03222e5a4eac18b033a2faa4e8c5ff1caa17f2358c9e113aa06244e8445b896a10b442d861d1a4a19246a4850b0076116c317862b1f1213bc67386b0959f13ac31d8299056d2afe0168e0e86f70c4c1a1837a957712d423e861d1b211b8608386e11b752ae615f80d7146737646a68d9694630d2c78085ab1c9928b660081a117cd28467d289d693b32fa4568824d1831) (ReplayFast.packedGroup 6 0x257c4c88d4712da010c1214289803226241b5800112fe000c4cb8b8f12a214c4217845508ae112c144857309de141c287851113262664326898f079a190c1d489328513006411e4243863a106a11ec4a5092e19f20ffc5e50a29057614e82cd01d603b41444003800605742cd800112fe129422b844b0d1e07fc4ff852b1326193c0d28645115907fe2cd84a508ae1a3c4a881a30fa10576000897f030e06dc0dc89511326007c27c851d1f2e1bd43b089de800705740ff8019131200044bf836b000608f429581b913fe25440d185a3112108f622b844b1326193c32289348007166c2518455000610220ffc685131a0dd44b8415d8d0a263205bc01f033a055c37986c5000225fc5c880b7132e266c4b640b780860182012c3a911390066000897f085a115c225801912de090c4a880b705a226040ce815d132600944cc864d0c8608f2012c01912de009405b82d1130206740aa800112fe090c4a8815d13263e5c379868109f20b64075842d0ce226540ff82e30056387c1d180c7189e0e1c4c742e38ce208cc3e9415d885a06ec0638882816f090c4a8801912de0094000897f085e10b41688981033a0b8c0dd88351822220c4c7829d0a0a10d40ae89990de2142438c80b70c410b8e00c82d1130206744b7802513263e5c37887191302264c16dc64506da0b5216cc2d1130206743e142d18486254400c896f004a00044bf8b8f036e265c143899309f206947cb851d0dea1d841688671132a17044f242d19326115c22589990c9a190c4444287836e2f82121c01912de00044bf842d08b2112c02d81a301da0404414883d048626647cc84350de6263c3628287037201941d18f20850f266422b844b132619347f342438896006422c805b020225bc07681a310520094000897f02aa19c44ca8f5d0de61b14121895f050e21544b64287932a016c25284a30862115422580530102005c01b898f07be26446a38585050e1c9c4c9829b879a0ea441c4287885e10b40e78f6f0ee1090e0d18671132a3d7437986c50896006422c805b020225bc0768829000225fc0aa8093041631c43e9896d046609cc39388410b9e264a00cc42d08620014068803b048619c400c89988487263c4af822587ca265200cc42d019e03ac21880d1005a25440d1803b131e1414002895f0046057437887190f2219041688bc3053a090a002c0331c7d00060c5842d000a1bcc36280010a0a13fc28184f9131e26544cc8993124220d44af895100460114030805f074603b4171896e800701544b840018006257c00c8081000225c40b7c13305b500664b88005000205bc1508985085e0a74218829b05ce262416b86f10e2a00644c0836903f60c4200cc225000a00644c78029000205bc1508985085e0a74218829b05ce262416b86f10e2a0dd41438782844b001400c898f005225b4023800312be1bcc362822512a10a1e0f28cd8844b062c18082d900bd05be001895f000a006437586f70002062c0b78155050e26241b9849112a22edc290899709b225b4122822489b31364112c98106e208942f4827e89b309840e284dd09b2369a26ec951131e1154225899107920e9c3e4449189222604122896d1e4e1366099897089230dc411281c304f10dce4c9851f1be22edc023895119c225b2143c9710006257c00286f10e321bac37b800103160dac16680eb090a25bc076895119c225b4023825b1be2265c4c9824513020dd42f481c30501000e0c58001000a1bac37b86d30de600644c78029050e000c1b9811d823a25ba1b9c02d1c7d000e4c4800312e102de31e82d080070dcc1c6896f092205bc22b8459057226141508003016e342435c82d7008e1c0c4b64491885e10c4248438d885a10c40168a50850f001400c898f00521bcc362818b085a2544022830100be25bc07580ce819b08dc3e940198de61b1400c895f071a10b414380cd12a20eec6fd40cd8046062c2168431008a0c0402f896f01d60332143c01912be008c0c58287071b00c401d895112de0114180428793221bd43b086f30d8a10b414389930a3e22e41d1838c850f10b441a893f12a20e8c022806080331bd43b086f30d8a062c2168037050e264400c8993106a24fc4a883a3003e0114031831d97320b660758289890a25ba143c037085a1e944c98c4f071a147c4cc83a30c86150a00cc42d1242265401b851f0ba2150429f83a30c8638ec4cc4005800a062c21682868003062c21680010df21bb400c82878a0a13fc281898f132a2664490895f12fa081c33889888033000437c86ed000b3e2c00c801f004a25444b78c2712e100064c682a3031610b400286d30dd600046f88175132613647c58029003e263c41a89508003062c2168001008a3e2c7cb89510a0a264c41a898e84873da44c24005931a0a1c1218981000a25c2143c28913122634151845708b205bc15d84a7094a128c24b84dd050e261468d8243066a0c74199898111960ddc3488bef10d50a1e22b845902de0aec7b44005851226241bb898d0546115c22c816f0576062c217843102ea0014143829713090a1e4c682a308ae11640b782bb094a0a1c19a831d0d222452144c98d0546115c22c816f0576062c25384a5085e10c418483050536261416c8287051200147dd4ce1805610c40408f4699b30dac188478384f209fc0e187831325))) (q (q (ReplayFast.packedGroup 6 0x76c72b808f02711c0e38188e08f1700bc6178ea10c911dc634d87e888a312d46988770856f037c0808451056d1e0e0ee81db09ca340a3b8cb2d1b051ca618b87d306261f6c1848cc30e521fac32a876b821a1b7636e87248e53330c19a87ea8e470cd4485470b8ae6178438544f589ea1c8c1058fae8e47290c0f98a6286770cd419d88c88e2b0c4c3ed47038d36237a37ec7e90d361f9236ec7230dba3d0237dc69b10851be60068728818308a406046b9801a331c75082e48cff343c0ee81db1d9a023c33f468187061054701467f885a12ba060c0c1095d197e580867115fd19463168fbe8c9b19344f08b2e8c9b19345b5818b164d19360c781991641190e3cb8d948ba32d9c4e481af16ed170659a8f108ac30454182455f910e222c34f88848a8309c43e140a98152338a290c4eb1395145617f8eb50609142e20c87ce81bb0384073813f1b762b3c6a0406b81ba01aa284c6571ab10a5614a8f950c12370a281c2c9104113d61728bb3184207c454144dd9e8a0dba26cc371013d04660ef8b8703ba046425744cd9aae0772253cb591fb1124654a81f904162e7a242c5550c911166672878b0df9115e1a98dcc88ab012c1fd83c9811602b20adc4f9034e056a1d8c4e318490e4630b860c871b142c1d884630abe11f41c8438780fe28e45a581f1165104de29285730b6a1a343458b630a160e1c09b80511d9602240f084ae870f142c1d884630abe11f479d405180a221f21c0c50d037e15821b9c48707910da632f86611aea3b6218ecdf700163b5a188c54909dd0b6e16d8d928603003c03a42e78a260a22171c13315bd0b6e284864e85b3193c4cf8483029d0b46126825518190b365f4829b84b63192144c22f1d4a1f4a121c5131db508f61188e5f0fa508ae4f1819b18c108a62188fb0844b122c6c9421f88ae116415b41758a1624ea0aec2a1119d055e21785791b7d055600885ba823b10b422a844b123e3cec01883ce816f0aac67f4025885e395200ec1b313fd00060008973003a31640008973085e10b422b844b004a266428b864f0c410096012898f003a25c41c6896f086a183c4c9842d08ae112c4c3864d0c8623f2012c42d000234cc4b9401d930e00044b9842d1a66254400e8993000225cc012896f01da112c22c810108aa0a6c4c7401d92a200044b9802512de04744af801d036a257c05b800112e634bc69c822b044a263a00ec97f008a006c00e8981035202dc076805f0d820554278898482ab10bc218845708b20a647b58296823b00044b9850d016e00d4114816c816f02dc4af800112e63a2c11e40b7931200044b9811d004b10b42188f58803b00044b9842f086200940d8897f130e007414c8b69130a00a615087d8803b00a44a8800112e600940d8897f008a06fc4c9801d030e08844af801b0446265410f84a7094a10bc2168431060e0a5c14e8df10df61b141f28061131e0e8c4df4025800225cc00e8223043e129424b867f000225cc00e822112be087c4c48f4d023900760008973004a34f40148951000225cc0128ea312de00740c381b1037e25fc4c38993008a147c05b898f07522e6436086f702ea0a741508613130902de0008d3112e50096014800112e610b422b844b133202dc01281bf130e264c32686431a66264c4a884550896263c1e683a911e100960008973007226644a8845508ae112c68b8169131e261c28689930c9a0f3432181af004902de4c3802912a225bc00e800112e610b422c844b01da040405b8187036206fc4bf8993008a147c27a86430ed6263c4df83a3171502de014895101da00044b9842d1a2e263c21a882f032e06bc4bf8c69132500a60008973037a00a47a9800112e606f40148f4d094a125c10f82230cfd00a60008973005e06f4014821f04463bf425284970cfd00a64b78987000225cc0de842d08ae112c6488c2f1a2e138c28b8993131e266432684350c8622840cc89ff12fd008e28385ed0ac50066292815c8007031c47d4001930e0554000897f00322624001898103f60674014852b00461bc438c815712da09244cb80b702bb10bc2838e5282af14ac4c4898106d227a46a0829d03760b344a880eb01da25bc242815c819b00ac02681bb1835008e0018981033a00644c481fb02ae056401184ff132900a60018981003226240fd8155005202de11887d2805302dc4b84023885a00a4011898f1242257a05bc0b712a210b40668031123d033605b89510006260400c898903f6264c0aa898f019a057611787d2819b00044bf804d000626040ce8019131207ec27c81590de21c640158c2712de03341d1807301d60b6a066c0031302067400c898903f613e40ac86f30d0200044bf842f1ea219444cb89990a62395205bc993000626040ce8019131207ec0aa842d00b6073c43d80b7045e0ea4490898e800700044bf842f0006265c2988b8f12a203342b984ef0a0e143c28889931332263c3218f42819b0a241b0800112fe000c4cb8b8f12a2068c00f80191312055426681570de21c64066824303720574624424382aa0064000897f0006265c5c78951003e068c1448989099a055c06686f10f221c5438c8361085e10c44c98243131e0b444cc864317860e044c242d1885a313a121c00112fe000c4cb8b8f12a2007c0d18019131213340ab86f30d8a26541d483e507be) (ReplayFast.packedGroup 6 0xd5c4368e4f1bb20c2c42b86d7059209a4398836e8f43031c3408873090e0d4446782bf1ce637223c1cd7b0636273435588628ed7211c486838318291da63978fce8ec7371c0924725861e1f4a335c65d096619aa094c4111c1604a2391c189179d1c8600a80988577122c2a480df068618c473084630a4e0aea20ac419082a251238fcb5f0e37002c7e54715862e3c1a35cc3450cba0c4c08a83051b5a039c31887470d711bf6108809c87330e6421346fb893212a433d46dd86920de21b4c3691b891aee15c86730026060235cc6b705751a663a387d28cff0d340a64675869635ea339c48b0a9238e4338c18113fe002c5c1437d9b1a35a209fc22704f9044607383490c620aec7ce8d6f022204fc1be8d1f1fad19ae08a84c50d7517162e2866b17a20834527466b8412082c54e45c595662f6c1038cb88887024417b42af855e0ac4206412f9dd204bc77e844289fb13f441f4589805e3c2229dc03501fd136641b88e711c62394063868089ab063c5fe44d39aa619e2256cc33049a2b7a253c2330bc228b2248c2bd059220ca19bc337186911be4768fd31fa2239a22fcb55033e2e4a22dc49118722a540f88bc888a73d8444b43378d521a74453412b825606240c6833687a3127418343b5876a0f440fd81fd15450f4629d8c66876b2f5c5da820114a90e1e2c8885b1b1a00ec6f68e4886e3331475086788677011428f8ec6866f278c0f789da86672b145d6823f17410cc6622824915990c4650a89b101da29e217cc3110c410bae010858885cb002c66242df98ba29fc0fa8c1c83ef1f4c72f82df03ee07a41018ba683ef2ecc0fb8b9a85bf397c75482091d59037606e87d285ab20ac237882c856719742c04299810a3682133cd8d0c9d07b673f816883a70c4c3b4413d81aa2f1c3a583791a02352a09ac4b50cb2186433d412b82562f8c0f38be8825707ec0f78bde80cf235c03388d48227308c0898aa303d6311a089c20103d229d2072c54b19cd0386070899d12ca07d44c140e181c2262c100896081c307ac0f4896a81bb0bac06e80e103d60be2070c0dd1886080453840dd840608140f68a6881530c5c00087d2812f09145f1406d885a3f0a001c48b0a92354c7b38dc280031c54001865500020c243d983370ed5000e3f584d90cae1c543948313062e0d84001806d0c7a38c454681d3167a2d04133826305aa1ab43b1871a80db136400087150e520c4c18b806d012e219a036c00309b21c543948313062e02a40368097108502a626c8da50e2a1ca4189831711a2025e0e9809680db036438a810d013e0c6c26c872906260c5c1848e230dc61b5c0364097812e02a2036c12b0246031404980fd00da137c1da80cb805e3312036c06d094d00b66c6864a80071c543948313062e074c01684d900061fa406580a90cea01b2001c729005a136438a81d301d60c4c18b8e3308b62a340678b3d00fe2bcc13382631696031c00186711c32220a065c71503a600b4394865709860c4c18b87e90152137c33f8676815301fc5a08b4b0c8219c45a7409789be01b63c18c4d00da288c59481fd147101b658e8f57145100b638a800100da025c618802d0fd5025e00087b280db0ccc19a8868805b19546f040018e520c4c18b809706e200047e384530f2228f2000c715021a0c246368001012e0c6c016890b0caa1b72016c7150e5231b40168001012e032c0e9837106920c6c1898317167e01b432a80dd0e4a1a6c3cb871f058e1e8460b8fbd0f22076c54688f508be02a206ecb3f0caa1c943cb87210e3e035c16387110f423b22068c72906f9025e394809706f9032e42288430caa0cd439286250e3e1e8434d86991f7a20fc4208b511075025e000802d18da1c543948313062e025c065883f0df62112065c31706261ca438a800101c231b4065813d027e044c07381db01a22d12065c3130e2a00b400083171cae1ca40708c6d00fe2d1406880dd1ade039c1598f89019600cc39380e5070d037618983171cae1ca40708c6d01a2039c06e82b30e4e06dc78180e58ce218fc391409781c231b47e3847909a6114c0678e57027612b43d5807f012e09f45a280d105663c140db829909923c0a068c293026a0cec785890a812f12cc26a8e7d04ee17c418e8ea7070d000618b83130e5200b422d800115920dc40708c6d0e2a03446dd8293012e0cec5a240d180020dc42628729062603446b78d6d01ce037425584ad1f3a06e4060864881a30c5c1898729005a116c0008ac906e20384636871505260f4404b81b90676192403f867116f900063948313062e00040688ac306fa0d243c887831a7e03945af40d1800200b422d80cf0e2a074c394807f138a2d0459e8b4b15e606a4133867101da034204bc0cf108a23fc0638af715e60b7c57e40018e520c4c18b8001158601341be83490b8a0772000c7150e520c5c3c581d30002025c6da86730cd619c459e84c50d720b940158de8812f1ca418b878b066200ac3c7809686631ca41da40d190823864414402d8e520c4c18b80db0dfa356c3aa848b0f160cc41b88791005a036c06887d102710346262849d095a04440688ad5076913d617284f48fa31e3c1da43319ab61d5401680db01c204fc19880d10096216c30e864903860efc5fb46fd82921bf4036cc6d0e5201b44854797919a234c34d88d08f23)) (q (ReplayFast.packedGroup 6 0x1d2c3a9872d0dbe0f74091410b88d233a44d040f19a9a05446b9407b82e60024002807b029e03c41b086c70215053e42280f181e20d84363831f029e1a8c46d414f81e20c7c06383610d8e138415486311ad20ad2078c3610d8e0a2c13583610d8e053c1c580f085170d84363882705160afc270428b90e2209c55c886a80f705cc004800506c201ec363828b0656273427e428b86c21b1c077426b8d46208a077c6a310c501ee145807b0c6235a41b3884480f701ec07784c704d50a2e21983610ab238640678bb10c1e0a2c31882d915f20d941b58afd15f60c54174865f00fe1f4a145c28b00f7211403d88d28517209c58d886a81df21e4435828b0a4d002600280ef0011042615e88cc81df1fac6dc86a30fc902e61058a2e80931514761806480131eac0b980491bf2120c2598dd1000a002405c8631167604243078bc70ea61b7c6ec87f701de1f12084c43f0c8e15442f68ce70ced02e60028173021237e420f8dd101720a9c3a986df1bb22322153c0c70ed615a473a83d5122d04960928ab909ae1fda092c46d0fe2335c3f641099ba2042459d8366821337441924009818e37e420584b3098a10cc32e8765022a02743e980cf021200241a78dad012a256c50d8d7d0d0a2882004c09d0e4a197406384b300120ca4092895b0db21b6c257874f0e820f4c5e38e2f07d1042621980cf0eca1f4c04e8725018e37441b082a7012a0d3c59d827902110d9e47980ef11150ca604a87d4864b1fd426b8810854f031c1538095024a1b64367874f0a06184460a42a79186135c463404982e6001402483250d460a9c41f4325908a0a9e15386a3054e0aa415fc571057e183c4bd810d11c10afe31880c71bda151a15ac68112450aa623685710552043455c843912f60e0c3078f7712310aa6063847312250a9e15382a90c62031c15a86d90e9e2f1c3078ded0ad223ba15acd810ff10aa6164800911990a9e494810d06162ae44bd891b0c1e18c4194404982e6001415a804902171a8c41f4049800a05cc15a86a306c2155c0244109942a0d9c50d4049800a05cc15a80b91199002623680c7097610ac58d80d70a060afc314832509ae10ec36586cd0d7e112428083850e1e1e7436b82a7055204846db86010092148c08581090d0e00243ad85a1072d0ad64228361056a155e0a98cf08a8f1a0447943cf8aae121c6f683cf0bfa185c29789d0856b151c184830f11a622ec15a8b1a8a8f24145d888d308e7035c28182bf087611cc36683e116650ca66f68e190b4d05ce3f380050d421faa05cc3290c52140c15f8b1b01ae2ae436586cd0d9e10ec387879d0a8e140415482a702e602e2330c0110309194e4a484248c230e0c48c457186162382270c4e1109d149e41384d710e9138643c831f12510a362318d130a4d02e6300846d097610ac27086110ca61e3434386d30ae20a3405c87588b4f24a442789471baa229a284cd5d0ad102c631484bb19920364058450388da352226bc0d7057e1e1a253c3151d61001600287e889232cc4247c24d1685117e04a87d28877365c6b28c148827012c1e444118d261984454440d8f36163c6cd43f195a2361460c435386a63372166c2cd15a10fbe42e81c480ef38441a984611c09001600280770cae38c42d3800285ab0b545b3435584623cb411a41f7846207da03bc00500ee195c71884831bbe179c6fc42d586da2d4a03bc00500ee35ec18d89cd0cae38c42d7862d1ad2213441f883b1072029420983f080ef00146bd807706a20d5416a438b8616218216ac361029e0e2c41080f18866033c1b080c715f22bec281836d0632214c1398af480ef00141358d771f660d8432b8e31071603c432485511eca0a4c70c8c490bce17a43168d690b4e16bc2cd8d7b063636f418c883f05aa12440098015001e078c0b58077094e275435880931092043422f84dc8717195c71883091aee36f2078c0c71f6618b46b4884d0cae38c42d7859b0716183c21d8d5f0e961d4c247810d0e8a1afc078890f12220fbc486438b8c5a35a432b8e310866192470c85510bc2179c1c5840d09220afc43f440d818e10cc0678b1516260f7c588426b8866033c1b0814f1042031c57c82bf10bd03060638d66800b1f9c219826b0d56135c245862d09860d8432b8d7b0d1e10446fc84b30f120d5c7d68dcf044a142430b8d531b9615fc2b9857d1df60c6406082b91ef210342188671037606d4080800504651d262ea8c5e881b0ecc20646e78e0208f2208c76f0f42389c1a8862d0cae1a3c30b87d919961b9c3a48e4b08221f823d0c62d0cae122c3c4c7d70966186c33b476f8f66135e245862d0986036c6d484d71b3e125c23183b30f251aae35587e68da3362471846ab8d561f9215ec2bd110909b613687cc8bbf30242e78c0a888f218c46d836f820e04842238d5e85930c2c46d426b85921eac241836104d6052c6a8426b9f660dbc3e8836f1f66120c31686571c6637e4259859b081609ac2ef830b1191177e3b7836f1f662322135c0c708da0afc0788dc90da2183c3c4826b0bbd1dbe0868c7686df0d544bb42c986de0b241b081530c5a38443b787a10fa3233c06b82bf14661fea3d0c6ab018e11b43fc8dd90db21b3c07887f28f07121c323433b87560cea1b7c8410d5620fa164cd7b0636273406383610f0621dc34088730f42) (ReplayFast.packedGroup 6 0x22c028442b981e301421a8b02884334d408d4235936627dc1f289f081bb08d406e43e99aa63634327844f0a6d06b60d68193181106460c889ea835306a45fe43e790323a2440d43dd87ba27d40d48c9887bb06b40d589ea86632b7c11f8c3284830cc4120823f15d90f6e620823f15d10f560c88bc0833f067c4e981ad17a1067e0d0819f13e90f4e5b2819f0312275a1d7c13319dd0e763b6836f80560dba1c2c24707090926066824913750e5e34783918a6606121c5c24515d90e1e2eb85cd19790e161248ac686df3bbc11e416f810a05ba1b6c36d175a2f541248ac486db07942df836d03ca1ccc37a86bd0a0a16fc02d823d070a0e1c2b5858b06de318a1c3c0850e021d94211809900162d7c3c280d308dd0e1657686ef15d50db600f8caf192a317427f836d0e090dbe282801f04921c141b68c9c86d72ffc33c806d0c410d9e2b982130233137c32e8118800f17ac6d382e3000e14b4708435d8afe0d5a148c7790a5606e428385791c4a13bc6248d5305210d5e1088d26869f14c42bf8d19190e06141a885b4865714c42bf83fb15b6342c1a885bc86530a8c3f74327844e0272191c3b91a6d0c662f68af0862b17cc578430f8a26088c648430b88323b3a171c3fb19e909b640c826d10010b2e0aa8cfe814b1ee405287fe858301bc21142bf8b1e354a15ec3830f750ad62bc84e7136e078a154c07f16f10a2e5488bc103e230ca05ccb7901722c8a119c02b1c3d08be1c1893082e72f5455081f11889053e1178f7482970f946564131885a0b02096c66702e504962ce85a311ed043e0fe8bc081e32dec1278b42800b0c3c00240bd81be1974216847f0cca187c11984ee81233104652824b1811001600287e480f7324c1718b66800b001434e80050d4e02f43f5865701e218e479887e70b36024409383611b56195c03d87e3096600146e884cf1e3e19dc30787df086e1f82078c7e70122049c1b08dd1099e3ce4311800500f61f8c235842b012212f43ec87df0fc2332c06c8eae817b0aa405e80910fce1d940784091857e0242062c0c70a11024604887eb018a1f6c092810d061601ec3f1800506c2379c08786a70f7d04963ed800500f61f8c092812d0261049603d87e31ba204943d5412d9572350a087c6570966379c7988dab0bc619dc307897b1041024604880c59b721eca05ec3510fd5024604880050d4e02f43e984b306c21fac335814b1b5635e46a8864308961efc25f84cf0bd6110c51e40bd8cba12cc0028765062a19ec30780bd059637244678351121102f6412866b10a102463f1807b800a1a7400286a701220d84062812700f61f9c05e87ea818b0aa403d809106c236e44348865017b053c32b80bc80f7001435380050d3a1f9c23c84b109a2102c0878f330eca1f4c03d83510f82205c0838f4b0daa3404096407b8eca1c943e9810f000a0ad403d8107018a332c1918d010ed1031604a82bd04ca137203dc7650e4a1f4c799810f0f821ef4222809506363f3c03d8731018a1cf41f3843c821f043c048417398fa0c12048c0050d4e02443f341318d4e1eba048c3610f6e02446f38326812300143a88479096236541b087b71b3210b425f8091064e195c77b84590c32111439d87991cca04c409983190c6e366c25785830f561f6c3ef800508ee11e425884d11b321f6414580c51e1e002c0b981850be609cc570853d0f850c9e002869d0fd509ae55f877c812311e425884d11e661edc21684bf022a19743b284af013a1f4c228809104d50c9615a87dc822333c408842db8c620b6a0adc01f02b50c863158390806f00dc3d2431f893e2eea187c6a900090c2630e849285f3130c6b842ed81162eba174c19709e10b66264867885932fcc56b825b190908e62588479047208c4042884a8583331c425422f9dd208ba05ec735099e11e425884bf085a0d4463a8f310b560e8400580111e1e02f41ed42bf8d3a001215ec3270f690ad616087d885531a9c00242a79a62323a145c9ab1b0109ae5cb85f108b508ce260863b073905ce76e8ee90465001600287e8829f0d5c2224145993a30cc12a8ade8243339c5a6410585fe3adc1824005800a041421087e2821f05146f94105800a041435188f90d422aec480410995be096c64e4105800a1f8c7e687ea81df349430e84b51b1e0e1c5c2407b812a1d8c7e74005800a1fa2033c595169a09cc77a404f893a1e52004c107021a21ba002c173001201ec13580050f6612fc24584331ba237e420f81050c62037c6e7822501de152429c860f00ce0c2c1b780c50202013c23184310ce62da2082cdd101e21d94082830b0fb5041621587db0fbe1f8432a810e81e31f4c39287d9020e332c5ad86e281df37e46e785ed0966000c32d867d0be62cec3b2828b05da1f4c04e8ea709e90016135807b001205cc00286a3059203bc08384bb0916236c32a80f10c62037c6e782251ad214e430788ef088e0314080805b029d03c61648361119a332c6a78d01018a1cbc078832111090016135800502e6002403d86a308660d8408486311c720a2c1478151020904260778107091610cc1b088cd1996036437186e50dae1c440848309061e22d47da84a70c36185c1ae8edf03b20be2084c8cd06c2048406280f1110a04243a1428b8916152406f86310d7509ae00287ea829f10ac1c18469075e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e412c8baa87c702b4371837507c6150436d87439a72151a36dcb231662062c5b343e38dc60f8c68b854687c71b8c1f180ac8b732e1c2dc8d111a0e1b6a37ec16702ca139473f46bb84b22eac68382570c31187e05682751382187a332c2a116c1187e05682750fa61b8c2ce86650bd6187a332c6e3046e02b413a85470ade19946828a8d001a07840e946658dc602b413a87d30b3a187e5d582590c450f8e30f87d283371d2c2ef418d96ea17545bc40ad850202b40c6820f138106363a0818d0bd2114a0c6c6e3031a17cc229418d8bea151c35986bb1b66066c0c68bd307c629220cdc9f707c626ca078cbe31866065c4ee40ad8e821b8c11b86790e861b8c11b86790a2e1bf405680f10bd20da40cd8055166103c60788cd2815b1b8c11b86790a2e1bf433285e90bd611bc363816b0796002c0068d2d015a381c2d6c5ad09a5148e40288070d3620020cdc74b00aa148c0cd80908e972ddc0cd89c88ccb199437ec6e3046e19e437e8743805e3bf237ec2d10bd217ac7dc86fd181629741f18c068dfb066c35046e38dfa1b8a373c00512711b8e3ac885d0e961d4c2a0874b0ea60884371809f06ea1b9a371c74b0ea608843a1875b0cf2186c3a587530e861d6411086d905a2307c371475b8db239b469d82d08eb31d4c3a582210da51d4e3a182808ea3001444a88930d4a225a3a7c005112a224c34f88988e9709f43a1c6fd0e861d1662586788e87097c33385e908a61d0600288808947015c4ab43b388520ecc25183988e031c0478c86ce8cc314cc33081da8e6714c45fd873303011cfe196873d8c9e121c03c4735971e1a545f8473380220d442dd46e599062a241058bb8862b114c36783150d660e9c37247258e4a177a396cf2503951c3e387872c8e632de42e18b7a8e5f26942e189a88e5b32e42e18cba8e4b3ee42e7871198860934575470f8b8e173c65e45c18d2a1702382c02b08091c0637285d517a6302c0c58c9a8dcf12b4343818b16611b9678d8c968dc714942dc85b500d215f47008d4483e730cc64d81f317811b7e214854d12991aee35d89f28db714bc20146d988a61502369c5410d9f1b3c5088bfc8d9f1b3c0c68fa517811b3e4e9818b13d51b363668cb50b9e32ca366c5d50bb232e2365c6cb196e170c65a46cb8b96175465e43c980a60f22363c519007a05ac139816c8d7f0dd462b45698f263f22291c9dd049627ba1d2c3a50a45114e2b484531932062c5e846bb979e063460346b1997a302c12c8ca68a07140c603469d8d3a274a355c2510d530dd45b74693997231040fc8a9c8cbf0e946568523875627c21d3c523195e148c32f425184a21a4a1d2c3a5074e27d2256c4ad17f91a9e5c785e90ced0cee00d833a89f313cc27c8bd28923124456046a1937609344ee425184a22b1c1258acc84a3095c1288be28d3b07cc4ee469395c6300c1268c3a8d1f35a400180788d0f2e845ca824d1589114e229856881cb39b407246819882094c65246778cee2f444e981af178119de33b81a3034a27d233bcc99034e27aa339ccbb1882095457446718942129472c8bf113fe013403a80df07863cf2229c199031e2f0219bc33708a50bc61788a5c82d3350476584e302d119ae5508a5d049e29a2333c2d10ccb13fc078c05501e1151e2918cb50a8e2a7a32fc3e1153d195651786371645191e65d8259194905fe69f817f03b2198c2718d9a8c8714742c146378a3e13e429f8ed3148918ae65d825b15d1104666e84108c5335ac3c984090845188e300861f86ea02e230ccaeb141a082c56246119532082c5e646019796329c1058a968b7b05f40bf80111a3914f6178853d041616ae65e825b15d5169e34786630b01168602a80b88b3b14e4605459b8a02302a2c5cbd103e631022c1c4f9034e31540ad457193ba27e412a89ba81e303c459844ff8ae213fc606824b188915c661d8ca9049e300a2b5c73f083a38aa2b4cc09172a06945fe455797f22cdc67744ff84b2094c5f141d58ada162c0ea84ff17a115462048d910845151e1f08cae8a7b2f5412d8ac48a7329741058b9485e32a8412d8a0c846f08dc1784537996a149e5e7820b1535148e65583e307be2a62284c72704aa2baa168c2d1181a2f8c12a8ac685a31424168824f15d91426622825b1599141661f81f3179d140e65b825b15cd14065ca81f317c504be23c812e89fb068c0c589e313fe2fa2224c18709e611243868c1903ca33543bf87770a8a14fc1d1851f1c7a2fa462e81b30752278a27acd8d18d513c60c689e289c3173c63044dd9e5a19e2260c4c10cf1135e037814c89a3277411d89d686630f6c3228330899303ec07b8462898308f41aa89c0897b15fc26944bb847a15fc37344a78dba373c0a6449d848a2baa249cbaf039906860d08189032a2f420d0cb9503423022134c7cf04d2200a081c02f02062dfa23bcc0707be3012239cc3f0476301a236c35115b511ae2eb85dd196911a62868d3a88b7175c2ed8cb888b315fc5fd8f8f1cde078a052c0a51581112610b8d18888f2fb43c0423f815e384456d4097812e2b3411d8ac6812f08fc04b4445937608fc4ee4443838e14c45df443f972a091456242338466073a191c3e507c631741918c5e887b04cc12043af81160eba21ccaa1048e29721c5c08b19dd0e161c2838b181910de3cd811a8867) (q (ReplayFast.packedGroup 6 0xb7412c853f08ae1dcc15086f71be111de65d8259194a104602a8b7687ab341c1dfc9f904b20d4636789ee86771f4c35d83d485930aa416b80ad04ee09cc2df818d030e0d440de82c90bd62a341df80450822147c279833b0c8a14fc3b9877b0dee1b145db82a30542115c00d81710756017c075815316e9115e54482f3152d0cee548833b192d10465748c9904ae32945bb82f302a2320422b8dad05421fcc3f786a30fe90efe4fa89bb13d6147c27980470c8a14fc12b877313de1bdc1798df10542279a164c0ad031a0b5c1548351037a09cc2df818706c618ac28f84f302130424322853f0ee61bdc5db829d05420b241b2c6130cf10d8e4dd825b13f10d4613987d30b7e0ca60c385c504160bbe3e98619008e13e428f86450a7e1aec29e87730c022a3437b82f31be20a8437242a985ae02b413987d30b7e06340c382370d2606f41548c4313ee2a7c64d80450c8a093c65e85eb196a0eac2c38f7285530aa416b80ad04e61f4c0c686930a3e08dc0de85bf030e13cc18e853f0ee61bdc0fc8bb705a20a8c4f6805516dd0b461778a9083f326cc0fc89dc85531c4405682d7046e06f413987d3031a1a4c13b85bf030e1a8418e82d10bd616141d582a90e72012218ec64505ba0bbe0fc8c3285af02b40e1c273013906360c680ad06520bbc0e18351063a0b5c1df83e2863b0ca4056818d05de070c13f81e518160c7436f4351815a063419482ef037e302c11b86671a563bcc23b431d8b8630320e1c1c3037e09cc2f987d30b3a166c0428357063a2cc44fe8e071c5a054a194c0ad031a06fc138832885df02b40e1818d13ae2b1c0218c0b037e0bbc1a883630fa608442dc83e286c713841a8c0ad031a06fc13983298fa602742ce42ef8386275c5638043037e2e5400f8c0b030e14043e982ef04e61bcc36283e3077e187c598418d815a070c0df818d13ee326c1b18237153e10443e9827304e213c42d585251a222b6c1a88b7900aa329c1b283288b57063405681c313ee0d8c54f84110fa609cc13881bf046e13c4169c2d30d6113c6022818715d616ac2928cf507d62de4247c07d02a6054407581270d8231c2208c363031a025454f43d786ea2de21b1c18d1fba1f4c1088c43049a2bac1a0c24b194e0b4e02a8b78831b02b40e181bf07ae13c43e982710dc617542e1848f046e1cc402285b9031a0b5c5ea87d305ae32741388187154e1bc438c8b7b00aa054c2088ca901d6046c1b282a30c7a0b4a16bc52505c506360c381bf07ae1f4c13885d5046e1b2c54d8c97179e14946888adb1f3e063434182d70dd601540a8872b06c6328c09382a3068116e611b85c3015a061c380874302a6054407581270b722f545628a490a4a33d403e8c7107d61b0605386c90d8116e607580ad030e007c55386f30d8a16e23a1cb2300c32a9c37986c5003e168403047018baa061c5e78701031a1ce607581528e63254c4aa89f313f2149468882e3137627240a9815101b6095c4f7868d1e19123e37185c3015a13c43e9827107ae070c0df8211091e1cc46958b7b00aa13fa398c5d5187e063402a824b1945123e2ea80ad030e1a842c2848f0e622b141268ba08e63011400f8aa70de61b1430f4701803e30ac55346e3815a13c43e9827107ae0f8a36fc7d30da709c41f146cf80aa272230fc15301d616e603185a1874610a22c2cae7049a30fa247c48f158113c605683d7037e07947ee823709e2170c5d585250afe344413f82370acf079426644f1837e082c11b81e507ae13c42928d11151a2fb446782a105461b94179860084172f041058a9089e306fc5d582590c0216840df853c89c3079413f445b993a096464943e3800a200a1ebc1bf04e617a43e9809d1756096c30c825907ab1684300432388d61d246314097812e276218ac45b09c2318a115ceed1f4502b605687c283530e1c0d48c6283571e6c19b419594f60c8c631418b83162eb20c9c22b032a064c4fa41a98b8631920cecbe90352275a056c19d062a0f544eb80ad17d22ff40d58c5918110f56056831503522fa218ac19d015a159c0c841979e9a19e20c8c197032606420cbc9e3032e314a0cec0ad062a2fa45ca819d17f90c56056818b07aa2eb20c5c18b0312314a128c3d309e22eb20b8c0451ee502b605683d681e3145c33c40ad81e205c412880ad18b218b4650873c815b03c40b880ad062a1b6a0b8c2510c3e05c41f18567805e11a677e867887c71c0422941718c3e03c40568da5013e233c1ba81711661094612883d78c3e02b42a0827c84a303c4056825108d20c561ba8d7a84a303c430f80ad013e34d40cdc3750ba103c61f180ad0cf2145c7c680ad0ace150407883150c3e02b42b3842707c619e469c820f0a2e066c30b86df09de196c1eb85851a5609441ba846996623e9c5b3419b83360dd427f8d2b04a1066e3988469033503c61f18679015a145c7c683e31a72159c05683150c3e221c213820f0cf2145c07883e70c2e1b7c277865b07ae1614695825106ea2cc41268ac08acf27041f1c0ad07c60c5430f84290ace0f1436c4567815a1b4c1f1c61f04f90efe60585d5180d0c5637187430dc60f8c05686790c3e0c5439c852d0a4a0efc30e864f0a8e121c72143158d96187c3718315110d0efe2a084530d9e159c1df854687c727043e986e307c618042ce82370c3e) (ReplayFast.packedGroup 6 0x2974003876d02ba302c056855d032905760238c0b000e2fa42eb8005015a061c0ae876d14ba08140c68c0917fa19140dec26f0e0e1ddc2a283a3032906366058a5d0eda36cc1f28195180e0ee4602415d84ae001c056815d037a182c117809682bb06340ae4257808e001412b8c0917fa19144024257800e02b412b81c10739095e00380ad039a011c6058007015a05743b68a5d042e156c0cac3e51a6e3012072c1e10cf9011e003809101ba03940ca837f06f2011c2df81a9062a0c8c292857f05c616d41a58d63069a053414a82d30053314c0148c50808f02b400380e5012203740ca82ef0eda00bc0e086490a2e0c7412b80ad000e039404880dd032a0bbc3b681c106f20bb40238c6b0c5e12f41c2431d86fe0de42fb857f09ea0c740a68d8d1c710c760a1834502aa01ca177c0e5000e02b40ca80910eda32340e6855d04af10a469b8546832b001c048876d01ba095c2df81a9062a0c8c29282e3032a0b4e2eb849c853712d40e9425784ae001c04882d301c9011e568804705350b4e1778378808f03740c38c6318a63184568851f0c8a13cc023853f0ee61bdc6f8829d054231447c282f3002a0a4a12bc0070122037416985f70bfe02b412b84550399095e16980070bfe02443b680ad039a236412b82a3048a0bde57583e515c90b4e003809101ca0de416982ef8eda0b5e40d881907ce11c41a58c6d1df6233c3df84b50dc234cc20583a685a7001c048876d015a156c69b82d3048e0b5c2f3854685af10e465e83e519610b4e0ca876c845f020424941bd800e02b40ae81bd038d063600381bd015905760568007038a00d4305818c81cb001c05680e502ba1db411781c105a30c541f1422f81ca057410b800701ba08bc0d483150afe149426942a9895e0bdc04785ba845f03940ae8217000e02b40e6876d01ba153c2ae8d37000a19e430e84bd126e08bc62e82471961085e00283e311ce001435288ea837b07041b7415d82ba039400380ad037a0c547358322837b03941f1415d800e057475f885d010a025a0aec0e5000e0f8c18a800701ca046c32b809d0cf2356466883a302ba00d410b818d8132020404b415d815a001c072811b0cae19f425a87e3013a0f8c0f28679189e061c11e8085013200cc0ae818d070e175c760849c831b2eb44f18b0b008a031c20d415d800e00140c6846b11d103960038091015a03940de815c84b7001440087ad0fc6031c14f41bd8eda096c70c85170bee03742bf8d8d1ad206f212dc25b0bfd0a8e1228a0c84b71db400288d90297201467586451972052c54e425798c629ec1f28c5c82bb001c072815c837b03742fb857f0bfe16b421140e5800e024405685590ab61db40de816104ae179c0028d371002201434d80e519d6201c798832484af19e46d78546837b001c04887d3037a179c107c095087229ea0dec76d1a62151a0c6cc6318be0f7c62e415d839a02b2084c005097601dc0524091812200d47788007013a085c04b4091800e0e7405681c5000f02b40c680071816177c604809104ee09c43e981090a7206f45fe864517fa275c40d86491d462c0c07687af02b322cc230899e821302b41648091831a001c2ef83e3000e302c05682730fa60b5c29c8a5d07ca1b1c6024007831a02b4048800704e204243878d0702b2173c575825705a105665748257194a0dd45bb4109815a06341548091000e056413881091a0e395c12d815d19361ac41798343041d05760de82711cae341c0c3815d0a3e13cc16983bf008a116c322853f0ee61bdc6f8829d05460a841b28c7a85a709c46838e5706ea0bcc1a188cf0cca13820aecc990c8e0bcc1a1815d1901096e1388e5701161f4c35d8601068a1cb2084c0ad05520244003827102122bac12d8257197a329c54682f30686326c107c15d19050426056818d05520244003815904e2061c10781bd05a6042454682ef04e2117a177ca0d1522095c54b845706860572084c4f30a3e04241b142d38fa6025454e420f84e20ca43e94159810a0ef416e802b0395001e04882a9031a02b40ac86cd0e1e083c0038ada841f1c3c13f820f03ca0d74366818705a632e454f8bd30a3e13e452286f50ec2326c32285a10a850b4e387827f041e0d7436681870b9e2ba454e8bd11f3e1bcc36282d313ea0f9421483bb19590b4e2d08f9283f319543228b668123063417782d3015a024411b81bd031a061c0ac82710fa607e4621824b05a30f5c65341f98d26147c0fc831d05a213cc29f87730dee2edc15186a913d90bbe04880ad05de09c435587d285df0634392815985520f8a048c0ad059205640488341188502460c682a902b202442e783e285bb088468a42d38d9a34ac3874091882202420acc711015a0564164c271013905661548159044209fa0acc2a9031a02b40c382c90b9e147c279827f03ca1a1c25686450a7e1dd4376815885933edc62042a9831a02b413982d705520b2465c82dd1a0e0b4a16ec9a3134a09cc5c385bf030e2bac16e81bd13ee326c32282eb04b6095c6578cbd194e00f428c8a8d03c20bda16ec2730b7e061c1778c9a859302b413982a905ae09dc2df818d030e0b246838e57067606f41ea804508ee147c27982dd00361384322853f0ee61dec37b86c5176e0a8c150805f01d6054c5b88b6089c3116c02a8b6685bb13cc28f8aa11522))) (q (ReplayFast.packedGroup 6 0x98203ac031000e0124691827304ee1f4c03a835d0f02341c5468dad017101d601885bf000e06dc0dc81870092348c03a8bd31972326c4fb8cbd003e13e428e868880eb001c024803104e601d40dc87d304ee348c07285c50416191409c8dcf017904e6002880481cb070c01840b982a202e203ac03104e6012400385f9170e06dc0dc8139030a002c00880590136076c0ef8cf309ca01d42fa80e50aa104e60248007006209cc3e982771a46138c274853306ae07740ef800d00ea38e405ec153017101d60188007037209dc32e80e5000a052a018c007009201d405e8030812314ac4468059094500c603a803113462694003827d02ce14ac4468c4900b2015c0bd40758062001c0248d2300ea0d743538531171e1ccc56e857f133617ac0518a9f030227dc1f585b115d62994020805700c612ac247813880eb00c465e8007009201d413a85bd17da024413a86b715d616f45c385f3111a32d4532801107da076c40b83430d0a329a03ac031197a16fc00380491a462f4c4d189a504f20794108815d197217d428e825f13ee059402689ff140214d4299806301ce01d4146800d0786078c03c84c919e1018e0a88b788063001c024803100c602f629887331a21018e0188063017a059e387800700920a040ca8d2302ce1a5433b89ff0a660f9c6e7873c82cf1c3c0ca80070092348c5f88676817b001c0248c49111a004402b8059050e1c9c295806300620a0405e81670b861cbc4d3817b9cda255a0b3c00700920a04624888d00223e1c02b80590e4e348c0ca816702f618c41d9849f073105ee295832e82cf101c0568bd50346327205ec9f912a626ec4aa825d12ae27bc27284da80c700c413e405b84ba188a018c0070092348c031827500621a9c2988733097a0cda018c0630062016c05e804902ce3e1c00881bc82cf016c024821104ea05740038d2304ad02f6024821104ea05740038d2302fe095a018c04900c6084413a815d000e0594018838b1a820f2427184e909d622a467881531b9e19e405e86208063018c024821102ba07942df80071a4600c44ff81668063018c13a8049042205740b285f5000e13a429a853302f6063403a800d0062078c6d68151145e0f945b9407580ea01c41e180df186e19f442c84971e7906360318049042205740f285bf000e348c0b3c9b313a627e40b3818d0de9059e0248063042205740038d230cee3e7a0b2c0070092348c5fc8bf102fa05fc4aa89f912a626ec02b8f1104ba27bc1ac8153091619dc19b415d800e14ac2f9888d001639b45f581e10a8d018e003804900c6028e2988f8f1a09018e0318091800e012413c85f50b7a2e1c35b86790122060400881db03be0a6c3148ecc812319e42fa8b8709c613a427581dd053618a431040638092001c69087d31a4617cc446801103be33cc272809b0a4e0f7c07286108093001c0318049046e06c42988181001611a203dcacb0c9d007664884e30039018e0038049046e06c4031870f0122057403d8281032a016c0038049046e06c414080a3035e327461982530336324a051ccbb0092001c11b81b10502066c340407b800e024402482370362018c0ae827502ca028c02d874102ce06bc64e8c3304a6174403d815082cf32ec208868082cb1d0433981af028905760038049046e06c40ae802f003a138c0b5415d845e15c2048c049000e08dc0d880910302002c0b24091846e138c0b34063800e012411b81b1111a002c07f40498092001c04e81e504422f4c0488187037206dc13982711972326c4fb815b0c8a007c37986f50d8a1d840ae82d31a8e2bac2d0804300c603ac0a98b7885a732e43668cb5075615120aeccb9197a1c3c3214091800e0b740248c43013a0b4c1108bd302ba32e43878281012206520aec09d0442057400342d384422f4c0f2800705a617a42988b8f0bd632e40c089f7196a01040ad801f034e0eac61442d384ea16fc1108bd303ca268c4d28007197a142465c85f50a3a097c4fb8e590e0a27fc5f880df0786344a12fc1a70b0618f419b81ab03ab18e44e14091834a326a024c007012214c4024809d04e20b4a048c007012206c43a24091800e012404e82710122396438289ff17e2122406f85350a6630dc33e849503a90246024809104be1c3c04e8677032b09c444340498122001c0ca8049063a351c177431d8092001c0ca8b8f01220a0413f81870362079417783e30b9e2f444fa8ae9003e2a9c02186f30d8a187c5bb42ef8d9a0f8a171c14103e71c6c0c24049832a17ac2df8007171e02441718187036209cc3e9858b0d3a07cc28283ab0c8a012439c8c5685c7065400382dd8a620b4e38d8180852b373c1968184845f277411789f8832b02440ca82618e1e0f8a0cac1c3012217d40038195010215ac2ab82dd04af19dc5de422f84a60d420cac0910bea098400382790442065472c870513fe2fc4015867101be0f0c42c867d03ab125c68941958e1e001c0ca871b037b001c0be81810c761e6a0cac71b03ca15c40c0851b032a32ec5ea8583034e18f419b419583ca06545748ac5034e1bba0cac1e504aa2e8462085830c8a3cd20c6c6bd03a90576446800b002220c2056c8150b462072048c0070372011e38d888c800f057431e80471816001c5f485d7000a02b40c380910eda2974102818d037a30220c6c0470122) (q (ReplayFast.packedGroup 6 0x48e03a87d281ff001c745804280eb01d433581eb01fd043602180070213088c77c40ff97c6091c62240fd81d603de2e585dd18c903ae62f85cd196d010e021866705120fbc04b40e786ea021a072c4850aaa0fa205cc943103102861cc80b9093212a405040cd8c2e0b6205cc5990aee0e62042c153010d010e3338289010a010c00380b9012e13fc2af834d1e2a00dc04d40c39bca1e6a05cc0070cce0292053c50f16710296031828881332f4454e81f11881024e5e58c3b03e22a5a042c0430cce0a24024837f06f2021421e8f27012d021e7f48a2e8087010c043874f1c661d42043c6670086015c2108e33010a250c136408583162fa2021c6670086001c2ca87d300ea09943e34083866e366c0d54043800e199c021809680eb2fa460c824f18c9018e2ca809c80bf317c3918c0680af06845f48a7d18c1012612883d317d1010e2ca87d31d4a02046d0825102562e5201bc5970819007e6a98dfc802f0f1403c40098cc2169a003c009003e001c00b80dd0eda010c024803700ae06d41bf8379069a053465082d680af1ccc77286951a7d01260d48315036a1cca021c01f002e037400480071ef606a43f34017803e001c021804900be00d400b83790696015a00bc009003e005c003805f036a0b4202fc0430012007c003823d0e360d3a024c007008614c400b8009003e3dec11e8035036a0c541f1837f173a01a429085b50afa15ec1b584a700ad011e12083f08087007c0d480090fcd00de00483e2802f001c16e84dd002d00ce02981331e2900c61ee8c6118a606bc4f14017803e001c11e801700c600c400f81a90012001c1bf83e7110e129c5f8801a80633b9434a817f1899006e0cf8bad13c6069c63040178012007c0d48005112a08f40428007003619dc5ab8979009a00ac6f580f7118a054400b80fb0862030c0c1828f055a373c21b401b803e06a40048005112a001c2958269175a13f46294009808e01240038033006e007c1bc800901ba01ac0b180310bfe14c400d88dd16da0edc20e842d15ba0d1c518868d1579006e0038047009200240d98235003e00140248187008e001c0d9803100660de401b837f045600242df80dd00d6079402d826f0e0e1b0c298801b0086061400880410b76017c1a280eb0299010e00d801f06fe1b740a680eb00be010c17b8a0c8037008400d8a9880d71e041a18a8c8013011c01a8099010e012404e8163010600cc00f800706fe01ac36e8379068600c4253860b012600dc11585ff081614c42df867910b2339c03687e300ea0cc40048b1f120501d66318c6118a61914224406b808e00d4003803700af14c47e581848093001c01b85310066007c024845901b9012600382dd006d00c60238007006e14c4019801f036a116400f80dd0062011e00380370066007c3b684bb0a620de41a181f2806f001c00f85f70bf600dc03a80330a1a06d4295837f111a312402b86dd029a011c2b282251e9a22ca023c19700d500de00f823d0066001c023837f06f20ebc2fb85530ab615640c3876d0bf600dc29580490139011e00f85f7000e011c3b6407784ba316a02dc9e315a2314c62e8c610c8a0baa019c033014e16bc00f805b0bfe001c298800501720cac052814100ee05540c240b98066029c2d7801f00b617fc0038531000a03746a382e30149029e0038033014e14c400280b8814f001c00f805b0bfe00cc06e80a70a621c6c0c2846f09a6393c2d440bd9b1a267a053c01f000e00cc0538733098102960a880a4814f001c019801f0a62001405380dd017312f429140a7800e0b74019407d888a278a02dc03300fa154c02d801f000e06d411e84bb00c201dc2d781510211016e00f8007036a08f42bf853109de001402d407d8066007c002800700fa03743b6857f0a1a1ccc02d8bf480fb001c019801f00fa2234399800b01fe08f203ec0330bce001c298807d15ba2234532849917d501f600f853b047900ce00f85f70066001c00f876d036a11a4005888c80eb06d41e2802f080901261b680cd13c609244fc4033800e007c2fb80750092182c2fd80cd00663ae4798871e80eb00cc003801f0bee39b42958d891e623122019c0490c1602140e88007003e17dc2fd80cd0126102c29580051cda01d42ac855b013a19e45ff885917d602643078497093212d4211803300fa0e2c79483f9014e054c0b78ddd056e11941428605025a247408681230daa1b5c38e876705c212dc19a893c814f039c09d80fd0562123203ec4091c5a096a03ac01f0bee018e023800680b7200440386790c2e3f42024c01f0bee08f4018c035000e06d47e5888c803f001c0248d23006206e40db8075003e0d746f7853107d6344422381e504e2018402d8bd3197227dc0318a9f15d6056c021812700fa1bac36480a680c311b4685405b8062001c024801f00ea14c4688844703ca06dc0dc81871a46016c2e786cd13ea2ba45e8804300c1016e01880070092007c03a85311a221b4c223401f800e00c40dc870f036e061c0248d23017209c43e9809d1756171427c851d00b62f4c64d89f7003e1a2202dc0070092348c01880b904e21f4c0dc809d1756171428e84f90e1e061c105856d0c8a14fc3b9875d00b61f4c2fc8e5707920d0c1f586010d0a169202dc007009200c4138809d0fa6348c02d8618817301d400380310372) (ReplayFast.packedGroup 6 0x38940734029804609c400380150a262562011c023000e02cc00a80291456032c0bd80ad18da001c01485130d2e025c765816a805302b400a8da50052110c00380150a4a02cc7978029015a31b41bf84d7038900a60568015013e1a346368da51aae001c28986970052025c05780bf1c960a4c2178d870cde0be4044849280530054003851312b207947458697004602b46368da51aae061c05983610d06149479781c1074604ec05f8065052600a45f4406589a201d40a588cf04de1c1c38486c30ebe05c403286ad058e2ff20a5c5dd08e502ce01180ad002a001c0a580b302aa032c0bdc0570f9d05562b9852518da141c0a8837e8297008c0568379069a0d2c00380150ae6029c1bf8d6302a20c2429281548167358c28988bd0d2e25646368da51eea052c059809682df100c3378167889e37020adce69085608ec61e8b09086a311a011c015084e0fdc1f980ad0b663b0421480070046056c2b9837906fe0d341a3809703ba16ec006808f0d161a342618597199e01b42178393029a12242648e2082cb0054760813b000d0576261868b0551056e2b9852513f63cbc2db83c507f604ec0e2414b8b6615cc289815a804702b40118ca106f219fc1bf4023815a001c00a85250296008c1e08e5d1b81056e0b5800f0526392c6a98d86829702b43168c6b085105063168782817b001426c40ad8296050405e80ad000e00542b9870b0b6a14b40ad81cd038e193c4cf802f090e384a0adc007002a1c2c0a580bd039a071c0178f83012d05561bc831b000e029c0658d8d0fc620643fd87bf119e31ac18588ae82a313bc6c686171b860532016cd530059052e05e80ad000e00542b985b5029609c41d8414b815a02e20a0c0ad120d04ee34b8096825b19a41fa4123910e032e06585dd0bb23182087cce70c1a333a065cc5f0bb632ca05ec0ad0abe001c0918513021e032c05e4123821e032c05680570abd032e003810f0196042436c80ad04f904664ee81f113a5032e08780ad000e1d3c0658282821f001c3858014821b015c28980bc8197088c22940ad800e165405640c9819229ea05ec05701fe00bc0b540ad800e02f406580ac817b001c00a85e50fa6027475285e100ae02b40e380070b2217842b9866d017a281207ccc4103d62a72056c0ad000e00542f285e1039a03da056c015000e17842f281c901fe1f4c2f185730b2202740af866d138e36343f183cf1e3a1f241d28e5a80eb297411d8a6880e7223c44f86a3113500f60f38c3c802b00f40038579002a01cc772803703b901ce01e800701f20054003803d00e6022c01b8a0480e7005403a8007007a02b42bc879b006e366c3e98243053201ca056c0ad00ea0054719842100ae1d4207ec5791b36198c67d4075802a001c01e8579042601d477281dc80eb001c01e821300ea09fa07cc0ad0d2d03962bc811880e701cc16681fd087d005601e8007002a15e407280ad120d039605380e4817302e44a18fd5100103ae0088e788193015c5f48bad0c6e3182056c075000e165405687d2817b02f454940ad800e018c1074075800e00f452f85950fa615e41ab809505e10056003803d002a01d410c860b041e1f4a03ac03d000e005410c85070af206fc0f6405f8b9a2a8200ac0ad000e141c00a803d0af201d4086805f05da0c64483855d0a9e36346a9864b089e101c404850280bf02b435980070a0e005401e8579021a01d410e831901fa03246c682ed00be121c2a68d5480bf158c29484071012017c3e740c9914a03ac02f83e11f3500560038595002901ce53d82a314b9005600385ed0bde0434056803d0af2048c2ac854b0ab60bb40ef8011001a00541cf83a1000e15e42f7837903be003400887d3043a2574093850709de055c1bf80730992180c30386090f2e0ed41bf80f90d6603243f18139161e39a421582a1021d049e1a181dc8247001c056803d0af2048c00180070bde1f4c14c866d012a03aa091c5791526077a086c0ad021a001c091803d04260c6407e80b88247043400385070e2600f2086c46f015a00f400385790a0e36342ac80070af21a3a075ca7b14ba062452440ad80ea071405680750092157a056c0070b2a01d43e9809d041d01d6003803d0af2084c10d4043824e04ea01ec043000e00f401780750a2602b409140e587d21922056c04318b200f603a8e33021a03ac03a80070086144c09681410c921e4c0e684410c2e00f40728e090aee10a42008809196632dc2e380ac828304b403a855d008606fc0868d370852216c07e88190fc620341858e5a825b04340218007025a3be411180ff0abd04b60a0810d025a157a0a0c0070086088c3a6410d800e010c0758075191a03da03dc02f00f503ae03a80070086144c075810d005e048e3248ea10b1e0fa2086c07501d638cc086812301fe07343a740ff832603fc5f44123821a010c07581cd000e03de2ca8ef881d701d4719810d024603dc2ae80ea81ef010c62c8123028103ae05c80f7085203aa0a0c10d00ea38cc096874e824701d40868007008615642ca88bd0245043603a8043021a06fc32480070446144c5e283e8827731942e38c60824f17342ed8cba81ff064c09d4075824e199c07f800700ea00dc3e94127824e241a09dc1ad13ad04e650c8a99086a2a8a096c191033904ae2ca8370824f001c33380ff0b2a)))) (q (q (ReplayFast.packedGroup 6 0x1c00a802d0bfa14c405e402d804615640038595002a271c2f180ef0a6a2db42a88b87008d00a62ac85950b1a164413b8e19039e19bc095800d140a007c012c531008d008e00a80070046009405c8d7b0166270c32b85730a6216dc15580a70642372a012c023000e0094032802d004600a403a402d804600940148007129a14440814025804600540038029005a02e471985730a6216dc02580ff004900b60118029000e00b403e827e805b008c00a8007017238cc2b985310b6e02fc06684470512144c6e54029802a001c29585070aba043c2b9870b0b6e10a40454023800e008c014813f000e00540118029005a012445e801b0245012656c894d129624842168f7d1e2100a601180071d1600a416481ce8053001c10e801503720de41bf810d069a1c2c0234023800e00a400a802d0092028413e85970b1e363411186490c9e008c33b86690896113429885c10abd0286065813a8093001c00a8029005a012413e807d8b2e163c4a582668093001c00a8029005a10a42438151002a001c2cb858f129a34e46eb8d8d003614c43cd855e805b14ac283888d1892158c00580591c9a3df4243802d0e16163c0508812805300540038029009209c40d887d302a215a403e809914da01bc2ec894082a310a4328802f0141012600380150052012406587e68093192430e8b6d129900a6053852b037206d41bc82890af2085402480288297029c1be4057814e008c6c6873e807b015c15283a90079050600380c300622ef209dc0310f9d04de71c8d69046503be2fe85910b1a03bc07f8dd7089e121c79d8550825b2bbc40c4119818611ba087c015000e141c29586d10171015e02b89e2821b005400385070a5605442c7809c82070c2449040ff9aa61bea012c0250805032677c8006817b1634011408f811e2f52016c52b0ac6121c016401d8ce605140d781a50ae200740b9808f958a09545d0407d8af20a445028b87011e01f2059c1d50f3502b632784870179025e09385bc811300c4452407d814e19246c6866f025a193a037c1191365015e4ee81e713a500f65e6803d18b9015605386d080830ccc298818719fe110c020804d1e5e0e8c455807c80a30ec40c240499b1a354c087402f8ae626f2014c0cd1aa61212012c44f08ba1f5a011cd530c9100560568015004616bc0128029000e3b5c040800b1d1900a600a8007004617940148025815a005401185af000e1794028802f0512104c00380150046179401785e100ae071c012402f800e008c028802f0091014601180ad000e00542d785e10bca15cc07f805103920a24012823f1a0e164c6cd4025815a005401185af0f961f3400385e30bca103c0124051800e005401185e5015a16bc2b985131b360da4028823f1f460222028c0070a26005401185e50ae6014404b821903d901460118007002a17842f281cc80931654662402598be2b9c1228c06804700940118007009222f402884210ea2015402b4051800e009402488bd0046005402a805100ae00a476080cb04d2228c2858c5e80a3001c0568023004a012402a8d7b0c5a00542b9852502ee121c2db80290102014400c8de280ab089c13d4049804a008c1408048809716dc6eb8d53016501260128023000e0124210810d0ea101260128023015a00540038d7b00920c7c760806f0c5a18f40f28055019609a40648103009601ea081c0ff0f9d015631685730a4a05dc00c85b7090e0ffc6f1813706e610cc02a4049800e0054056862d0092138c289850f0fae0a2437d844f129639c2024c023009201d40568007002a15cc213894b0b66375a024c015000e00942b9852502ee01246a986fb1c0216da024c015000e00944ac80230632025c10c80490e8101be68382e712b101560818288804b001c011802500aa0196113827e80ab00940c38023002a001c032806f04fe07941118d2b00aa2dd45bb8b310bb207e202ac023002a001c13f80ad0cae0154348852d0c66333a037c065004a008c0568015000e09fc109859700de085c32486510c2e392c4048dfe80df001c012802304fe084c214813b00de054c248413b800e0094011827f044601940e540bf88520afc0a040b38df63d52032c023042e001c0128023002a14940ff806507f602b46bd855d00aa0f8c5ba841706b501960128007002a14940ff85070046019401180ad000e00542b982170117007c24c816e80cb10a42ae8216804b001c0128e8b07de0192044cb3116a608ec5a14065800e0094014c21d012d00960118015004a02240328289002a02b40148adb011602fc7d980b31e4a072205fc023042d02ce0038157002a341c2cb8adb0ae616dc1fe80ad0c5a35ec179815d0cde043a014c007002a15cc2db80ad004a008c014821680cb00940118007002a15cc03285b70113149403ac0cb07c501960118217000e1a5c00a80ad0b66025c1ff83fd00ea194401280cb000e00542b980230a261a5c4ac8161071e216c6a98dd70916033c373806502b6105203ac007002a15cc2898697012e02b46bd862d003204dc1848d530fc6370c067815a804b02b40118007002a05941448427085216cc1f982171af615740a0866f004a0572032c47318bd00a66a986fb02ce100a011c023015a001c04f8375005209f411186db0a8100a60118271013a00a401182710fa6001c056809f1aae) (q (ReplayFast.packedGroup 6 0x42200dc007002a002400e801b00460094029888d133600a42fe85950d6e15ac1444029802a0074004899b0166001c00d80231402014c4468057023500966a0853309c6014c446899b185a01ec05985950235008e2c480248037005400e80091a8214cc029888d0046266c00380b3005222f410e801b03561d3c2ca89c70bfa1f4c490803d1dae10740394029802a0074004899b0166014c4468023000e00a4144801b180216543a740298046007400380310e9e16540644023804600740048015000e165435b8bf9013a0a2436e816880470054004801d1336014c0038d4117f2223405985330112192436e864f0cd219bc67e80aa803b00540048007003a008c0d9803303660094029811b0cae00a4144802d1e4d00a667d802b0715008e0048007004600a4019c0a50b2a3002014c01d002a002402980291e2a00cc08d8657005b280c01640338052005400480531e2a008c36e8f28805b342c1cb402b80c20d4a014c009000e008c1448015180200742cb80290236018407e4029801200540038023051233ec02980d316bd008e011801d002a002400380290232342c23785af1bce02ba014c59506fe0de40998ecb06e1008e00e8217000e005400481b5003a014c1bc802300860f9c1a583910f35008e2b985310b6a0d2c685401d803a38643078559002a002402982950046001c4e380bd0a6217f4205825a804700742ac80150012014c1bf829506f204cc0a6401d802a002401181b300a606ec14a8649000e00a45d1802b01023c9c67082331bd200742438d128053005401181bb000e00240d980250c9218740538053052a0a242bc8d8d015900961bc82ed06fe00cc14440238012005401180251af602e2012c009004a3ca400a8007055600a471986570ae60c847b740298012005401180b8804b00540048053036a0a5401181530012005400382d50172200c71988b70195008e029837906fe0ebc0198133051206d414a814c803b185c334866f199e1ad200cc9ff0a66013444682950e79002600a8019009a001c00481b7171e0c3c4ff8a0117e2223405985350a66008c2ca85f10fa609e402b809d003a3894690837b080a01c407d83c7023a132404a896a803b1f4c04c817304f20a2c322808706ea024c342801d1159008e00a8019001206dc5c780b3009a22345008007061e09f41098057114a023c33981a50289002600a8019009a001c011800913fe223429880b3004a165408c89ff09c630b4500809d0512025c1bc402580860f9a004c023000e00240128119002a00640dd8009004a17f4003858d0b2a0de41bf80630366013414484df024e2e1c1a28f2b05820532012c007001216342ca8591003200540d981bb004614c42218dd319ce009423784470149009631a842f0fa601341bc80b7024e183414489750cde03ca004c019002a00940dd80430046005400383e7042e011c6ab80370d2a0022012c019002a06cc0dd8023000e15cc29884430b6a369410b4023802a006402680070046280444680568047005400c804d000e06ec0d98295004616542c68f67029604dc075802c8047006400a81bb000e008c02187e6804706ec32485730a62354a00cc0070032165404e80070032005401286e9005216542f285ef0fa6008c33686771a460072012c029000e00642c685950b22008c00a8025008222f404d888d0302006c2988082808300940148007003216543e98023002a0104059846e804b00a400380190b2a0054024821d013600940c040498052001c00c85950fa616340118015008202cc3368263008e2b44632809700ed01060518ef91d4900a600380190b2a027400c8023000e00a4374827708dd00a600c8023000e00a423780c3004600a42378187000e00642ca87d30b7e00542f085e3088e3a9469880490796016c63c8265016a1ff2014c0070032165400a8029008e137c5028b87002201042fe80d3030a3cac29a84230b2a0de41bf81cf068a34c402583cc808314ac63f4029830e001c00c85950fa616fc01180150bc2178c73081cf00d634c41e5805b01f200a46d282e519fd00a663c80b51016204434d880e8033008c00a8019042e241c6d289c28033001c01483270052008c0208019042d0106003821d008d00660038029043a008c00a85730a6216d46d2809f0cae230467f8019013608b40e7401999fe016400585730a6216d43468b9d0a0e06d400c838d0b3207940208c788053008c10b8015005206c413880650fa6008c00a89071b4a027c6ab800901cd01963e98015000e15cc29885b5013e133407340298046001c10b89071aae00a4023803709bd00a600380150046085c4838da51aae00a432b88c1013e130c2b985310b6e1a3467f82cb0016016414485131c960dfc217813508c60124032891f01960f2c63c80b51019019610b890718da10a4025c489029901261ed8c60805314ac0da81850512004467c4023800e008c2ca809d0052001c0118595138e163402485ef0bca17c44e087e30cee1e4c0a587c9080e18543e540498052001c0118015009222340c0817d0a6205042fe80f70c520a2406984e6809316540058011025600b650282888053001c0118595013a001c00a8023005215642ca87d3138e163401681b11cce17c4374814b017a19bc7218549089611340728a6d0cbe3faa016c0230ab2) (ReplayFast.packedGroup 6 0xe00c83170022165433c861b000600b624180308007006418b80110b2a19e413a802d1daa1c540a6848b06be014c0014011803200445c4804e802f0c2c4058417103100460278149062e006401d87e31ac2120c25f8011002e18c473b82db0c9e183c30b803306ea00dc3d540178022013c0a48317003200ec3f18483096601c413880170c1e1f0c3d580c10fb1005e3248db50cf639b40234011809e052418b80190076033c2598df50906358432e8d8b03a6185c30d858f0022013c25981d30032362c30d86170c1e19740a4831700761f8c6b0848300c60c6c1ba806f00a6016402187ab00c21f62008c63101a60d0c3278271044e088c017801102ea005c01f811701d1013e02780510fc9014e30b865d00ca333c6a98bff03b20c1c06e8231117e0584390404f80323f3403340438f6204f43d44041896634a470b8424805f084c1ba830480331fa400c802f04ea3a3a00cc02f04e209d400c84b3062e369404f8efb1a6a270c1ba82230c9a014a017c02f0fd100de09e87b2805f0c5c1bc801906fe051c2598043006e167c1af8019006e010432c865b0b2a013c021831706f205240174037809e0064747860f062e0dfc0a384b302923bec2cb80370f561f9c3d9813d02521f8c03587e0808712cc6ab8fb51d1d00be0178c8700863a5200cc01904ea241c00c827104ea0c5c69a87e5062e027c1ba805304e236944e18015096a3bec111864c80eb00043f24019803201b602b87e480330c5c00c873b00cd0066483831706fe31b40a6801900cd013e18b804f007a19e42ca8e8f0fd1013e02783170cf209c42ca8907013e34d41ba863f0fd1013e18b86790b2a013c6d28906809f01d418b83790cf2165402786fb1d0a019c036865706be00047484075862e19e42ca80739aae241a018c549006101c624184b3062e0de41af8e33007a3bec6ef8525057d011e25284a11d2e339a019c37901c609c40488229043d00be25f85950082374401780470cf2129432c81610c4211e479982af00623c3c135854b006501be6738ee280d704d47254019813e0dd432b8d5709860c5c00c406386f2084c0824019885a12d423f81350eae19f400c858f1b3613bc01b8d5900c5019e00a87e480cb153c7b840638a6214bc26481cc80c3035c1618c13057a10ea02cc62f090e3db2029c54106fd00ae01580531249011e2728163008d014e74e8926807710b423e84b50c3a216c69281350cf619e4770803b199e128472480bb00a5010e6e88595008608e2016c5951aee2f9200cc65709860c5c21684b508fe04c477d82b5029d0046008800d03ad000e2ca835503b2000a009c48b1ad618c411280df1692040400c82b91a3e004c1804015802a00b46ab8056805b00543f1802d0626358c23387eb00a2016424580031b62163430781d30216125424b87df05762c643ec840b0dc1016608387ab018e035408f833f1c8d00563ed80150fc6119c02c802d00ae369426380290fb21f4c370859504ea102c2fd85af19d9016600a87e308ce00b402c862d1c6619d46b485af0fb21f7c64587e080b300543f18001098e00a43e98595062e1d1c33c860f02161f7c6b5835e802b1f9c02886570f4e1f8c233802d002a1f62016c0010f65005620c86e080030054636805900a200b46ed80010e05016e13b8a3c800318f4000405980a2131c01681430e2a0162000cddb0286036c38a879111be22c400187550f1600042c68c5680a718bc1cd402d800a1f74636802d068a045402987ab098a01443a383130cba0c143e9805b170e01b202dc09d0fc6033c73080c70fb21f0c04a82c3142d00b6029802d0f55016601487d2805b131c3ec87db00a2015c01487d3062e165413a89c70cf21f8c30780c71ace0a7c3e1840b16b900ae015869f0059014e1a48051009a014c35c805680a70d2402884c700a61c0c34c8029800200a202bc7710fd5014e1a484c702221d1c39487d3000e0c343ed40518fce1a7c3f5404d9cc209dc068404b89da1452024c0290fa5011e2c98c86805f1d940174043896204ba020c01b169900f600d8d7e806703d40e6403180360482017c01b00cd00b6352892e805724b434d892a80530c340034025961a31bc21a8c728047189c25c401f820e031200ec79f0fc5006e0548015800a1f72004c0951471001e0038015003600740db800904f216541404009802a006c00e81b7001227fc29a8bf1000e0c3c5c78a5f0e4e1cd400c80230be209d400f87d306921e3c049809902e61a141458645103d008e00a801b003a06dc00c8735120d007e0578cef011a100200ec007003e006c374802308de007c00d80070b1a1654011801d0012297c001809d010a1f4a00fc02300360a040118217002a00940bc801b0046002400387270c92029c337801f0b1e09fa012c015004600240298d0b030a14cc3cd80b88047007400480070036297c00a8727004617c413b82750dd22fe43e9806300de026453683ab004a19dc33640259ad619dc3e44023802a006c0048023133602cc00e87270cee157a011c01d0012001c00d8a5f002a1c9c13887d3004a36940178029013a0a2c04c81730c8a171c4a78685004500a66d2802f04e2297c3938e4f014e1e4c214809d0b3229b42bb84011011009600d8271002a0024003805300a1008e0738092803b005400d80070362))) (q (q (ReplayFast.packedGroup 6 0x1f9a000c003012a00440008043002600c400180a901461cdc04e80630aee001c01b80550ba61f8c00f830f037e38243c980770116002c0068159004210a400b8a1d08022ac40928bb08043051c6fc80ab0ca5007e00180070002018c021809d0fce02a401b87e30ba6061c39b804100620de400f803f036a0b7c1c18020800f000402180030146018c04e8737015201040098031000e0dd42e9802d030e06d479783a30fce0086038803f05be00840898641004e02ec50a4021807e258c04380e100e219bc041802f004215d417a8080807f173401f8a7280430b7c50a8a771362296401082e9008a13ea01fc5cd03d22a82017c087010602e4033805e805b1f9c00fc02f003d001e00187e700860004031809d015201040188007005e00b40d880a7007e2aa41258a60807f00fc1298aa4807f171c3f3402f805e07a454e85c9154100be53985c914dd00b60018031000e1f9c021809d003f2a042e38a84800f000c05180010702007a000c0430082004c018800300b60ddc1ba809b009e01a400082770fce171c01f81b904a6096452b40018006010c02d801306ea026c66980010b7e2c1a000c00300620104009805b06ee010c04d804f06ea01a4342805306c21f9c2f7803f00d60004003829d005d001e001803f000e01445f8805c800f0ce40a388a68003000c263802d000e0164000833880b301445f8805880d3024c53581ef149500be34286af0f461c5c129802f059d016e018801300821ca414440438a0e144c02080130062000c3948591051200fc1ba809f0fce171c034804e8083010400184b3011215e4001850f00221cda020c0130e5200442bc80310006028c34b87370182141c0208d11012a000c0af80750fcd01062bc800301821f9c39b8507014600c452f8079012a34441cc80431562171c556401380260044054805b00820dfa02dc0a906fe0044054800300f2004c2bc80c10d2e00c452f806900b5010652f80a9000601e425f8d291b2a132c020844b089e0d9c20440758b8e01d202dc043073202da009c0130006016c05480310132000a027c04f02e5029e53985c714dd004e054837f0fce000c0098513013a018c0548031037e025451d85c7146d004e05480030062004a027c04f03ea07bc529405d807e19dc02cc059034a07bc05a405980b207d402981af1359016605a81af139d014e02e8a908087102c0218cdf002d01460288053040e07d405a81991719014e02e805300b102660318012807f026401f81f5014d02d65cf8a67040e30ca034c069013902266c58088811f2ad465e820717b9015e25f842d0962015a035c00300d6191404c406b8006023c03540a783de293a047c003040e07d464440798aee1bec2878736803b006c259801c80eb2a8452981fb150901c65338a7903d22a42035c645149e07bc537405d94ce07bc5234057811a023c4db8070807f00fc537404d8036001a01ec01b0149008e053800d1f05007e00d8378803b02d433e4011800a1f7400180110f6600747e281471fba12043f187df0706000c04a801b199a3c743ed830d1531007600880750f65004600287dd003600446ab87db009200143ee80111b4a1f6406c801b0e761f8c1ec8dd1099e00f43f487df0fc2183c0114011800a1f7402687e502921eac00f87d900221fa41638dd10fbe11d43f580031fba007404a841f12ce01ac3f04011800a1f7402687e502921eac3f5801f0fb20cf4001801b138e1f8c04a8010809b00143ee801b00ae271c00a401f8fd600143ee801f005a1f9200fcdd10fbe00143ee81490f56000c04a8fdd003e0c343ed8343009a1f0c03c805d067e26d200fc0050fba000c7ee80950292041c3d58dd10fbe11d406a801b003e3d044b487e30daa3df479987e90fc218946ce4037806e216a00cc2fd003103062b3800280df01bc00140bf99ce19f205ec49b07a10076163847b003902ee06e808b1d49004606380108173020c0438310816f2dd451a8207164902d60f282b2816707944dc401983ca0062001c0030fa5012e0f2804a8163079437e40af83ca0332056c1e5054d029e0f28a04814b07941b840a383ca0ec2050c1e508a102760f2895881370794162409783ca1d32048c1e50e19023e0f28580811b07945c3408b83ca3c5a044c1e509bd021e0f28c2e810b0794682408383ca3a8a040c1e51a1901f60f2861280f70794679407783ca05b2038c1e503b501be0f281de8093000c024406b872a02c2033c06b00ce08040f489ae80d701bc10081f500d501be18881e914ce03b4509406b982e03b45824067936207d44ed402b800e0c3401540638152000c4e0402580c60094100820315562adc21a8a1e804b00941068a868077197401d40639cd204e41028b17195e10d465f40618a2603c202cc199147d014e0d2818f14b5014602881a509a901465ca81991781011e29b804704120834526404f9752081c539404797b2081c5574043875a04b201fc207174900ee1a28560806f15bc18440339f9a0052018c003013900be5208a67034a29ba016cda5002a3df402b4019970e0bec1fa40139fd20e240434011820e38747594003803200442ca83170cf2000c30e8b8900cd000e0018019062e00442ca86790c361c54009802d0299004e00c801104ea034c31883170b2a19e430e80131c723d3437c8cc11d55) (ReplayFast.packedGroup 4 0xa5a00dc01b0081011600d8a368087006c05e403b803600ea01fc01b009500de00d8046806b006c01b403380363b42015c01b015d00a600d85c4804f006c5f3402580361db2010c01b046d005600d82fe8017000400d8bff000e034c00d80070cba000c2e9800b060601f466d84b50fc63d6c012400b8036000c06e8007068a0294005800d00de021427481851d9600fa003c021000200540038a8b11bd005601080150066236a00ac01b0006005433c402180360122004c0730036000c010809f0012000435f81f68013006c0018021013e029401a800101ba0dd4004401580260044483861d0052005446d4021803600aa00ec6310dfd004e00080130062000c05684b10036074c02b8236802700740138013000601dc0068001003612cc01040278026000c00e8fed0122011425980130006006c00086790086009c2418064808b006c13b800101b900760018fdd0039010e00d84b3017d0076001801b0002007411b401380360184000801b1cda138c001801b00621714008801b046e004c00187e71a2201062e385cf011d00fe01f8a09059a0834505403f941e2b4a00fc4f70752147c00f8542805f2e043f3402d803619e2013cecd0c421cdc74c402180f619f2004c07f0011007e1d4877b0d8a05c2009c01b0966000477d40078022)) (q (ReplayFast.packedGroup 3 0x340328d11003600a42ae8017085200da006c4871296005c01b400b8022000c58380090062000401240098062004c007800d0016000c00380631f0212d4050827700320022007c00d0016000c003800f04ee00d425a80090046074a007c003016602c4021400d8016000c547804d012e174c003865d00c600f40c382770362003c0198ecb001a005400483750c7a011400e81f5140e0934512401d944e2d1c595801f138900360318003007a001c32e80331d96003413b8023011a0214013839906ea00ba007c003007a00e4007800d000e00ac01182fb05e600b401f801d193d00ae00380030076002401581591d7a) (ReplayFast.packedGroup 1 0xa1f7400980071aae01b400580071ac6002400180011fba009401082770fce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24438 : (runProg 6 (evenMask 217) (s24438,get4 s24438 0) p24438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  intro h8 h16 h26 h64 h72 h78 h87 h90 h92 h102 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z3997 u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R Z3998 u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R Z3999 u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R Z4000 u8 8) u26 26) u72 72) u90 90)
  have u14 := (R (R (R (R (R Z4755 u8 8) u26 26) u72 72) u78 78) u90 90)
  have u23 := (R (R (R (R (R Z4813 u8 8) u26 26) u72 72) u87 87) u90 90)
  have u38 := (R (R (R (R (R Z4830 u8 8) u26 26) u72 72) u90 90) u102 102)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s24438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4863 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1109,Z6870,Z1109,Z1109⟩,⟨Z2043,(R Z7526 u92 92),Z2043,Z2043⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z5342 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z6977,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2273 107),Z7700,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z615 u92 92),(R (R Z5643 u26 26) u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1514,(R Z7186 u16 16),Z1514,Z1514⟩,(R u49 Z2530 49),Z3540⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z6402,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1731,(R Z7384 u16 16),Z1731,Z1731⟩,(R u113 Z2725 113),Z3814⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4924 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z6914,Z1133,Z1133⟩,⟨Z2092,Z7574,Z2092,Z2092⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z5405,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1362,Z7006,Z1362,Z1362⟩,⟨(R u109 Z2320 109),(R Z7744 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),Z5716,(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨(R u23 Z1577 23),(R (R Z7297 u16 16) u92 92),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2588 49),Z3593⟩,⟨⟨Z1002,(R Z6552 u92 92),Z1002,Z1002⟩,⟨(R Z1833 u97 97),Z7414,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2801,Z3882⟩⟩,⟨⟨⟨Z88,(R (R Z4987 u26 26) u90 90),Z88,Z88⟩,⟨(R u23 Z1152 23),Z6933,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2203,Z7600,Z2203,Z2203⟩,(R u64 Z3065 64)⟩,⟨⟨(R u65 Z449 65),Z5451,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,(R Z7059 u16 16),Z1420,Z1420⟩,(R u109 (R u107 Z2419 107) 109),Z3351⟩,⟨⟨Z776,Z5785,Z776,Z776⟩,⟨Z1595,(R (R Z7322 u16 16) u92 92),Z1595,Z1595⟩,Z2651,Z3672⟩,⟨⟨Z1031,(R Z6764 u16 16),Z1031,Z1031⟩,⟨Z1880,(R Z7444 u92 92),Z1880,Z1880⟩,Z2841,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5236 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,Z6956,Z1201,Z1201⟩,⟨(R u107 Z2240 107),Z7655,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z551 107),(R (R Z5607 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1487,(R Z7132 u92 92),Z1487,Z1487⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3460⟩,⟨⟨Z921,Z6052,Z921,Z921⟩,⟨Z1625,(R Z7344 u16 16),Z1625,Z1625⟩,Z2676,Z3741⟩,⟨⟨(R Z1093 u81 81),(R Z6819 u92 92),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u38 Z1956 38),Z7490,(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2867,(R (R (R (R Z4831 u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4869 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1113,Z6887,Z1113,Z1113⟩,⟨Z2048,Z7534,Z2048,Z2048⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z5349 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1276 u17 17) u26 26),Z6983,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨(R u107 Z2277 107),Z7707,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3250⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5649 u26 26) u90 90),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1519,Z7218,Z1519,Z1519⟩,(R u113 Z2550 113),Z3548⟩,⟨⟨Z990,Z6414,Z990,Z990⟩,⟨Z1771,(R Z7392 u16 16),Z1771,Z1771⟩,(R u38 Z2750 38),Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4939 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,(R Z6920 u16 16),Z1138,Z1138⟩,⟨(R (R Z2101 u72 72) u102 102),Z7580,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R u43 Z3018 43)⟩,⟨⟨Z341,Z5412,Z341,Z341⟩,⟨Z1385,Z7013,Z1385,Z1385⟩,⟨(R u109 Z2325 109),Z7773,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z746 u16 16),Z5746,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1581 23),(R Z7303 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2604 113),Z3602⟩,⟨⟨Z1006,Z6592,Z1006,Z1006⟩,⟨Z1853,Z7420,Z1853,Z1853⟩,Z2816,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5003,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1158 23),Z6937,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2225 43),Z7607,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z500,(R (R Z5587 u26 26) u90 90),Z500,Z500⟩,⟨Z1430,Z7091,Z1430,Z1430⟩,(R (R Z2457 u16 16) u46 46),Z3382⟩,⟨⟨Z822,Z5863,Z822,Z822⟩,⟨Z1604,(R Z7327 u16 16),Z1604,Z1604⟩,Z2659,Z3684⟩,⟨⟨Z1038,(R Z6770 u16 16),Z1038,Z1038⟩,⟨Z1885,(R Z7449 u92 92),Z1885,Z1885⟩,Z2847,(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z5246 u26 26) u90 90),Z175,Z175⟩,⟨(R u23 Z1206 23),Z6962,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2244 43),Z7662,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z558 107),(R (R Z5613 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1494,Z7140,Z1494,Z1494⟩,(R u113 Z2511 113),Z3467⟩,⟨⟨(R Z932 u81 81),Z6065,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1636,(R (R Z7354 u16 16) u92 92),Z1636,Z1636⟩,Z2680,Z3760⟩,⟨⟨Z1097,Z6833,Z1097,Z1097⟩,⟨(R (R u38 Z1967 38) u46 46),Z7503,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,Z2873,(R (R (R (R Z4835 u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4875 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,(R Z6901 u16 16),Z1124,Z1124⟩,⟨(R u38 Z2052 38),Z7547,(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u65 Z239 65),Z5375,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R Z6992 u92 92),Z1293,Z1293⟩,⟨(R u45 Z2311 45),Z7728,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z657 109),Z5658,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z7250 u92 92),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,(R u113 Z2554 113),Z3575⟩,⟨⟨Z994,Z6426,Z994,Z994⟩,⟨(R Z1781 u97 97),Z7400,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u126 Z2771 126),Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4953 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1143,(R Z6924 u16 16),Z1143,Z1143⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7586,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5432 u26 26) u90 90),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1404,Z7024,Z1404,Z1404⟩,⟨(R u109 Z2356 109),Z7779,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3317⟩,⟨⟨Z753,Z5757,Z753,Z753⟩,⟨Z1585,(R Z7311 u16 16),Z1585,Z1585⟩,(R u113 Z2614 113),Z3615⟩,⟨⟨Z1016,Z6719,Z1016,Z1016⟩,⟨Z1866,Z7429,Z1866,Z1866⟩,Z2827,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5053,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1162 23),Z6942,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2229 107),Z7634,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5595 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1437 u26 26),Z7109,(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R Z2482 u128 128),Z3436⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5978,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1611,(R (R Z7333 u16 16) u92 92),Z1611,Z1611⟩,Z2665,Z3712⟩,⟨⟨Z1042,(R Z6783 u92 92),Z1042,Z1042⟩,⟨Z1889,Z7456,Z1889,Z1889⟩,Z2852,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5267,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1238,Z6967,Z1238,Z1238⟩,⟨(R u43 Z2248 43),Z7682,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z588 u16 16),(R (R Z5622 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,(R Z7173 u16 16),Z1500,Z1500⟩,Z2522,Z3493⟩,⟨⟨(R u23 Z941 23),(R Z6242 u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1653,(R Z7362 u16 16),Z1653,Z1653⟩,(R u49 Z2693 49),Z3773⟩,⟨⟨Z1101,Z6849,Z1101,Z1101⟩,⟨Z2020,(R Z7512 u92 92),Z2020,Z2020⟩,Z2882,(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4894 u8 8) u72 72),Z35,Z35⟩,⟨Z1128,Z6908,Z1128,Z1128⟩,⟨(R u38 Z2063 38),Z7569,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R u126 Z2978 126)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5381,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1305 u81 81) u90 90),Z7002,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 Z2315 109),(R Z7736 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u109 Z664 109),Z5679,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z7293 u16 16),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,(R u113 Z2558 113),Z3585⟩,⟨⟨Z998,Z6442,Z998,Z998⟩,⟨(R u107 Z1815 107),Z7406,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2783 u102 102),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4982 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1147,(R Z6928 u16 16),Z1147,Z1147⟩,⟨(R Z2177 u46 46),(R Z7593 u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u1 Z423 1),(R (R Z5440 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1410 u92 92),(R Z7053 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7787,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3325⟩,⟨⟨Z772,Z5779,Z772,Z772⟩,⟨(R u23 Z1589 23),(R Z7317 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2628,Z3639⟩,⟨⟨Z1022,(R Z6732 u16 16),Z1022,Z1022⟩,⟨Z1875,Z7435,Z1875,Z1875⟩,(R Z2837 u87 87),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5207,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1166 23),Z6947,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2234 107),(R Z7647 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z5602 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,Z7120,Z1467,Z1467⟩,(R u49 Z2490 49),Z3454⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z6008,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R Z1620 u87 87),(R Z7339 u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,Z2672,Z3724⟩,⟨⟨Z1077,Z6800,Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z7475,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u64 Z2857 64),(R (R (R (R Z4826 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5306,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z6972 u92 92),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2269 107),(R Z7695 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z602,(R (R Z5638 u26 26) u90 90),Z602,Z602⟩,⟨Z1507,(R (R Z7178 u16 16) u92 92),Z1507,Z1507⟩,(R u49 Z2526 49),Z3500⟩,⟨⟨Z971,(R Z6312 u92 92),Z971,Z971⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7366 u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2714 113),Z3797⟩,⟨⟨Z1105,Z6853,Z1105,Z1105⟩,⟨Z2029,Z7517,Z2029,Z2029⟩,Z2889,(R (R Z4854 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4864 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1110,Z6871,Z1110,Z1110⟩,⟨Z2044,Z7531,Z2044,Z2044⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z5346 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1253 u72 72),Z6978,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2274 107),Z7701,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3211⟩,⟨⟨(R Z616 u92 92),(R (R Z5644 u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1515,Z7206,Z1515,Z1515⟩,(R u49 Z2531 49),Z3545⟩,⟨⟨(R Z986 u81 81),Z6404,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u38 Z1742 38),(R Z7385 u16 16),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u113 Z2726 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4932,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R Z6917 u16 16),Z1134,Z1134⟩,⟨(R (R Z2097 u72 72) u102 102),Z7576,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2999⟩,⟨⟨Z300,Z5408,Z300,Z300⟩,⟨Z1365,Z7007,Z1365,Z1365⟩,⟨(R u109 Z2322 109),Z7770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),Z5724,(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,⟨Z1578,(R Z7298 u16 16),Z1578,Z1578⟩,(R u49 Z2591 49),Z3595⟩,⟨⟨Z1003,Z6586,Z1003,Z1003⟩,⟨Z1837,Z7417,Z1837,Z1837⟩,(R u23 Z2807 23),Z3889⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4988 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1153 23),Z6934,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2204,Z7601,Z2204,Z2204⟩,Z3067⟩,⟨⟨Z455,Z5453,Z455,Z455⟩,⟨Z1421,(R Z7065 u16 16),Z1421,Z1421⟩,(R u109 (R u107 Z2420 107) 109),Z3353⟩,⟨⟨Z809,Z5787,Z809,Z809⟩,⟨Z1599,(R Z7323 u16 16),Z1599,Z1599⟩,Z2652,Z3675⟩,⟨⟨Z1034,(R Z6765 u16 16),Z1034,Z1034⟩,⟨Z1881,(R Z7445 u92 92),Z1881,Z1881⟩,(R u64 Z2842 64),(R (R (R (R Z4786 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z5242 u26 26) u90 90),Z165,Z165⟩,⟨(R u23 Z1202 23),Z6959,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2241 107),Z7656,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z5608 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1488,Z7137,Z1488,Z1488⟩,(R u113 Z2506 113),Z3462⟩,⟨⟨Z922,Z6054,Z922,Z922⟩,⟨(R u64 Z1629 64),(R Z7345 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,Z2677,Z3756⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z6820,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u38 Z1959 38),Z7492,(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2869,(R (R (R (R Z4832 u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4871 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6889,Z1114,Z1114⟩,⟨Z2049,Z7535,Z2049,Z2049⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5351 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1278 u17 17) u26 26),Z6986,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨(R u107 Z2278 107),Z7708,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3252⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5651 u26 26) u90 90),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u14 Z1522 14),Z7229,(R u14 Z1522 14),(R u14 Z1522 14)⟩,(R u113 Z2551 113),Z3553⟩,⟨⟨Z991,Z6416,Z991,Z991⟩,⟨(R (R Z1778 u97 97) u102 102),(R Z7393 u16 16),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,(R Z2756 u62 62),Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4943,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R Z6921 u16 16),Z1139,Z1139⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7582,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5414,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1397,Z7018,Z1397,Z1397⟩,⟨(R u109 Z2326 109),Z7776,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z747 u16 16),Z5747,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R Z7307 u16 16),Z1582,Z1582⟩,(R u113 Z2605 113),Z3606⟩,⟨⟨Z1007,(R Z6715 u16 16),Z1007,Z1007⟩,⟨Z1856,(R Z7424 u92 92),Z1856,Z1856⟩,Z2818,(R (R (R (R Z4738 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5005,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1159 23),Z6938,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2226 107),Z7608,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5588 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1432,Z7096,Z1432,Z1432⟩,Z2472,Z3432⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5865,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1605,(R Z7328 u16 16),Z1605,Z1605⟩,Z2661,Z3707⟩,⟨⟨(R Z1039 u92 92),(R Z6773 u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1886,Z7453,Z1886,Z1886⟩,(R u64 Z2848 64),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5257,Z176,Z176⟩,⟨(R u23 Z1210 23),Z6963,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2245 43),Z7663,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3191 126)⟩,⟨⟨Z565,(R (R Z5614 u26 26) u90 90),Z565,Z565⟩,⟨Z1495,Z7141,Z1495,Z1495⟩,(R u113 Z2512 113),Z3488⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z6068,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u64 Z1638 64),(R (R Z7357 u16 16) u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,Z2681,Z3761⟩,⟨⟨Z1098,(R Z6839 u92 92),Z1098,Z1098⟩,⟨Z1996,Z7506,Z1996,Z1996⟩,Z2876,(R (R (R (R Z4837 u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4884 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z6904,Z1125,Z1125⟩,⟨Z2054,Z7557,Z2054,Z2054⟩,(R Z2970 u26 26)⟩,⟨⟨Z247,Z5377,Z247,Z247⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z6993 u92 92),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7733 u92 92),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 Z659 109),Z5662,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u126 Z1549 126),(R Z7251 u92 92),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u113 Z2555 113),Z3581⟩,⟨⟨Z995,Z6430,Z995,Z995⟩,⟨(R (R Z1782 u97 97) u102 102),(R Z7401 u92 92),(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,Z2773,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4979 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1144,(R Z6925 u16 16),Z1144,Z1144⟩,⟨Z2155,(R Z7588 u92 92),Z2155,Z2155⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z352 u87 87),(R (R Z5433 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),Z7027,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7782,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3318⟩,⟨⟨Z758,Z5758,Z758,Z758⟩,⟨(R u23 Z1586 23),(R Z7312 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2616 113),Z3620⟩,⟨⟨Z1018,Z6722,Z1018,Z1018⟩,⟨Z1869,Z7430,Z1869,Z1869⟩,Z2830,(R (R (R (R Z4771 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5195 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1163 23),Z6943,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2230 107),(R Z7643 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5597 u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1438,Z7114,Z1438,Z1438⟩,(R Z2484 u128 128),Z3439⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5994,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1614,(R Z7334 u16 16),Z1614,Z1614⟩,Z2667,Z3715⟩,⟨⟨(R u23 Z1044 23),Z6784,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1890,Z7457,Z1890,Z1890⟩,Z2853,(R (R (R (R Z4800 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5281,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1240,Z6968,Z1240,Z1240⟩,⟨(R u43 Z2249 43),Z7683,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z591 u16 16),(R (R Z5624 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,(R Z7175 u16 16),Z1503,Z1503⟩,(R u49 Z2523 49),Z3495⟩,⟨⟨(R u23 Z954 23),Z6298,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1654,(R Z7363 u16 16),Z1654,Z1654⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨Z1102,Z6850,Z1102,Z1102⟩,⟨Z2025,Z7513,Z2025,Z2025⟩,Z2885,(R (R Z4844 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4898 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z6909,Z1129,Z1129⟩,⟨Z2080,Z7570,Z2080,Z2080⟩,(R u126 Z2983 126)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5385,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1306 u81 81),Z7003,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u109 Z2316 109),(R Z7737 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z665 u78 78),Z5701,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,(R Z7294 u16 16),Z1572,Z1572⟩,Z2575,Z3587⟩,⟨⟨Z999,(R Z6456 u92 92),Z999,Z999⟩,⟨(R u107 Z1818 107),Z7411,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2787,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4984 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1149 23),(R Z6929 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2178 u46 46),Z7597,(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z5442 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),(R Z7054 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7788,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3327⟩,⟨⟨Z773,Z5780,Z773,Z773⟩,⟨(R u23 Z1590 23),(R Z7318 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,Z2646,Z3641⟩,⟨⟨Z1025,Z6739,Z1025,Z1025⟩,⟨Z1876,Z7436,Z1876,Z1876⟩,(R Z2838 u87 87),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5209 u26 26) u90 90),Z141,Z141⟩,⟨(R u23 Z1167 23),(R Z6949 u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2236 107),Z7652,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u107 Z545 107),(R (R Z5603 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1468,Z7123,Z1468,Z1468⟩,(R u49 Z2492 49),Z3455⟩,⟨⟨(R Z906 u17 17),Z6034,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1622 u87 87),(R Z7340 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,Z2673,Z3733⟩,⟨⟨(R (R Z1089 u81 81) u87 87),Z6806,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R (R Z1939 u97 97) u102 102),Z7479,(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,(R u64 Z2858 64),(R (R (R (R Z4827 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5314 u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1249 u87 87),Z6973,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2270 107),Z7697,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z609,(R (R Z5639 u26 26) u90 90),Z609,Z609⟩,⟨Z1509,(R Z7179 u16 16),Z1509,Z1509⟩,(R u49 Z2527 49),Z3505⟩,⟨⟨Z982,Z6316,Z982,Z982⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7367 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2718 113),Z3799⟩,⟨⟨Z1106,Z6857,Z1106,Z1106⟩,⟨Z2032,Z7518,Z2032,Z2032⟩,(R Z2890 u128 128),(R (R Z4855 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4865 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z6872,Z1111,Z1111⟩,⟨Z2046,Z7532,Z2046,Z2046⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z5347 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z6979,Z1254,Z1254⟩,⟨(R u107 Z2275 107),Z7702,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z617 u92 92),(R (R Z5646 u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1516,Z7215,Z1516,Z1516⟩,(R u49 Z2532 49),Z3546⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6406,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u38 Z1749 38),(R Z7388 u16 16),(R u38 Z1749 38),(R u38 Z1749 38)⟩,Z2731,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4933,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,(R Z6918 u16 16),Z1135,Z1135⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z7578 u92 92),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u23 Z320 23),Z5409,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1371,Z7011,Z1371,Z1371⟩,⟨(R u109 Z2323 109),Z7771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3281 64)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),Z5743,(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,⟨Z1579,(R Z7301 u16 16),Z1579,Z1579⟩,(R u113 Z2602 113),Z3596⟩,⟨⟨Z1004,Z6588,Z1004,Z1004⟩,⟨Z1849,Z7418,Z1849,Z1849⟩,Z2808,Z3890⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4990 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1154 23),Z6935,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2206,Z7602,Z2206,Z2206⟩,(R u64 Z3070 64)⟩,⟨⟨Z459,Z5461,Z459,Z459⟩,⟨Z1422,Z7073,Z1422,Z1422⟩,(R u109 (R u107 Z2421 107) 109),Z3357⟩,⟨⟨Z810,Z5803,Z810,Z810⟩,⟨Z1601,(R Z7324 u16 16),Z1601,Z1601⟩,Z2653,Z3680⟩,⟨⟨(R Z1036 u92 92),(R Z6766 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1882,(R Z7447 u92 92),Z1882,Z1882⟩,Z2844,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5243 u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u23 Z1203 23),Z6960,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2242,Z7657,Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5611 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,Z7138,Z1490,Z1490⟩,(R u113 Z2507 113),Z3463⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z6056,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u64 Z1632 64),(R Z7349 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,Z2678,Z3758⟩,⟨⟨Z1095,Z6823,Z1095,Z1095⟩,⟨(R u38 Z1962 38),Z7493,(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2870,(R (R (R (R Z4833 u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4872 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z6892,Z1115,Z1115⟩,⟨(R u38 Z2050 38),Z7536,(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2942⟩,⟨⟨(R u65 Z233 65),Z5362,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1279 u17 17) u26 26),Z6987,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2294,Z7723,Z2294,Z2294⟩,Z3255⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5654,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1527 14),Z7234,(R u14 Z1527 14),(R u14 Z1527 14)⟩,(R u113 Z2552 113),Z3557⟩,⟨⟨Z992,Z6418,Z992,Z992⟩,⟨(R (R Z1779 u97 97) u102 102),Z7398,(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,(R u126 Z2762 126),Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4945,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z6922 u16 16) u92 92),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7583,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5416,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1401,Z7022,Z1401,Z1401⟩,⟨(R u109 Z2327 109),Z7777,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u64 (R Z3286 u62 62) 64)⟩,⟨⟨(R Z748 u16 16),Z5749,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1583 23),(R Z7308 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2612 113),Z3613⟩,⟨⟨Z1008,Z6716,Z1008,Z1008⟩,⟨Z1858,Z7425,Z1858,Z1858⟩,Z2819,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5024,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1160 23),Z6940,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2227 107),Z7610,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z507 u78 78),(R (R Z5593 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1434 u26 26),Z7098,(R Z1434 u26 26),(R Z1434 u26 26)⟩,Z2476,Z3433⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5867,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1608,(R Z7329 u16 16),Z1608,Z1608⟩,Z2662,Z3708⟩,⟨⟨(R Z1040 u92 92),(R Z6775 u16 16),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1887,Z7454,Z1887,Z1887⟩,(R u64 Z2849 64),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5264,Z181,Z181⟩,⟨Z1219,Z6965,Z1219,Z1219⟩,⟨(R u43 Z2246 43),Z7665,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3193 126)⟩,⟨⟨Z579,(R (R Z5616 u26 26) u90 90),Z579,Z579⟩,⟨Z1497,Z7142,Z1497,Z1497⟩,(R u113 Z2515 113),Z3489⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z6118,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u64 Z1643 64),(R (R Z7358 u16 16) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2682 49),Z3763⟩,⟨⟨Z1099,(R Z6842 u92 92),Z1099,Z1099⟩,⟨Z2006,Z7507,Z2006,Z2006⟩,Z2878,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4885 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,Z6905,Z1126,Z1126⟩,⟨(R u38 Z2060 38),Z7561,(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z5378,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z6997 u92 92),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u109 Z2313 109),(R Z7734 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u109 Z660 109),Z5671,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u126 Z1554 126),(R Z7253 u92 92),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u113 Z2556 113),Z3582⟩,⟨⟨Z996,Z6434,Z996,Z996⟩,⟨(R u43 Z1789 43),Z7402,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2775 126),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4980 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1145,(R Z6926 u16 16),Z1145,Z1145⟩,⟨Z2175,(R Z7589 u92 92),Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨Z406,(R (R Z5438 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1408 u92 92),Z7031,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7783,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3320⟩,⟨⟨Z764,Z5771,Z764,Z764⟩,⟨(R u23 Z1587 23),(R Z7315 u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u113 Z2617 113),Z3633⟩,⟨⟨Z1019,Z6723,Z1019,Z1019⟩,⟨Z1870,Z7432,Z1870,Z1870⟩,(R Z2835 u87 87),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1164 23),Z6944,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2232 107),(R Z7644 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z519 43),(R (R Z5599 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1439 u26 26),(R Z7118 u92 92),(R Z1439 u26 26),(R Z1439 u26 26)⟩,(R Z2485 u128 128),Z3451⟩,⟨⟨Z883,Z5996,Z883,Z883⟩,⟨Z1617,(R Z7336 u16 16),Z1617,Z1617⟩,Z2669,Z3716⟩,⟨⟨(R Z1067 u17 17),(R Z6796 u92 92),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7458,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u64 Z2854 64),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5284,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1242,Z6969,Z1242,Z1242⟩,⟨(R u43 Z2251 43),(R Z7689 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 Z3204 126)⟩,⟨⟨Z592,(R (R Z5633 u26 26) u90 90),Z592,Z592⟩,⟨Z1504,(R Z7176 u16 16),Z1504,Z1504⟩,(R u49 Z2524 49),Z3496⟩,⟨⟨(R Z960 u17 17),Z6300,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1659,(R Z7364 u16 16),Z1659,Z1659⟩,(R u113 Z2712 113),Z3794⟩,⟨⟨Z1103,Z6851,Z1103,Z1103⟩,⟨Z2026,Z7514,Z2026,Z2026⟩,(R Z2887 u128 128),(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4900 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,Z6911,Z1131,Z1131⟩,⟨Z2081,Z7571,Z2081,Z2081⟩,(R u126 Z2984 126)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z5387,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1360,Z7004,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z7738 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u14 Z688 14),Z5712,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u23 Z1574 23),(R Z7295 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u49 Z2576 49),Z3589⟩,⟨⟨Z1000,Z6460,Z1000,Z1000⟩,⟨(R u107 Z1827 107),Z7412,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u23 Z2796 23),Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4985 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1150 23),(R Z6930 u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2201,Z7598,Z2201,Z2201⟩,Z3052⟩,⟨⟨(R u65 Z437 65),Z5449,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1418,(R Z7055 u16 16),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7791,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩,⟨⟨Z774,Z5782,Z774,Z774⟩,⟨Z1591,(R Z7320 u16 16),Z1591,Z1591⟩,Z2648,Z3651⟩,⟨⟨Z1027,Z6742,Z1027,Z1027⟩,⟨Z1877,Z7439,Z1877,Z1877⟩,(R Z2839 u87 87),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z5219,Z161,Z161⟩,⟨(R u23 Z1168 23),Z6950,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2238 107),Z7653,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u107 Z547 107),(R (R Z5604 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1471,Z7124,Z1471,Z1471⟩,(R u49 Z2496 49),Z3456⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z6044,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R Z1623 u87 87),(R Z7341 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,Z2674,Z3735⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z6809,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u38 Z1947 38),Z7483,(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u64 Z2860 64),(R (R (R (R Z4828 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5323,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6974,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2271 107),Z7698,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R Z612 u92 92),(R (R Z5640 u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,(R Z7180 u16 16),Z1510,Z1510⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z6332,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7373 u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨Z1107,Z6863,Z1107,Z1107⟩,⟨Z2038,(R Z7522 u92 92),Z2038,Z2038⟩,(R Z2891 u128 128),(R (R Z4859 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4867 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,(R Z6885 u16 16),Z1112,Z1112⟩,⟨Z2047,Z7533,Z2047,Z2047⟩,(R u113 Z2930 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5348 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1275 u17 17) u26 26),Z6980,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨(R u107 Z2276 107),Z7706,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3237⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5647 u26 26) u90 90),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1517,(R Z7217 u92 92),Z1517,Z1517⟩,(R u113 Z2549 113),Z3547⟩,⟨⟨Z989,(R Z6410 u92 92),Z989,Z989⟩,⟨(R Z1755 u33 33),(R Z7390 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2734,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4936,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1137,(R Z6919 u16 16),Z1137,Z1137⟩,⟨(R (R Z2099 u72 72) u102 102),Z7579,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z322 u8 8),Z5411,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1383,Z7012,Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z7772,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3282 64)⟩,⟨⟨Z724,Z5744,Z724,Z724⟩,⟨(R u23 Z1580 23),(R Z7302 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2603 113),Z3598⟩,⟨⟨Z1005,Z6590,Z1005,Z1005⟩,⟨Z1850,Z7419,Z1850,Z1850⟩,Z2815,Z3892⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4991,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1155 23),(R Z6936 u92 92),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2214 43),Z7603,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u14 Z472 14),Z5480,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1423,Z7086,Z1423,Z1423⟩,Z2435,Z3359⟩,⟨⟨Z813,Z5810,Z813,Z813⟩,⟨Z1602,(R Z7325 u16 16),Z1602,Z1602⟩,Z2654,Z3682⟩,⟨⟨(R Z1037 u92 92),(R Z6767 u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1884,(R Z7448 u92 92),Z1884,Z1884⟩,(R u64 Z2845 64),(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5244 u26 26) u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1205 23),(R Z6961 u92 92),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2243 43),Z7658,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5612 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1493,Z7139,Z1493,Z1493⟩,(R u113 Z2508 113),Z3464⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z6061 u92 92),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u64 Z1634 64),(R (R Z7353 u16 16) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2679,Z3759⟩,⟨⟨Z1096,Z6830,Z1096,Z1096⟩,⟨(R (R u38 Z1965 38) u46 46),(R Z7502 u92 92),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,Z2872,(R (R (R (R Z4834 u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4873 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,Z6898,Z1122,Z1122⟩,⟨(R u38 Z2051 38),Z7537,(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2946⟩,⟨⟨(R u65 Z237 65),Z5373,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,Z6988,Z1292,Z1292⟩,⟨(R u45 Z2310 45),Z7725,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z634 45),Z5656,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u14 Z1533 14),Z7239,(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u113 Z2553 113),Z3572⟩,⟨⟨Z993,Z6422,Z993,Z993⟩,⟨(R (R Z1780 u97 97) u102 102),Z7399,(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,(R u126 Z2769 126),Z3843⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4946,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1142,(R Z6923 u16 16),Z1142,Z1142⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7584,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z5431 u26 26) u90 90),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1403,Z7023,Z1403,Z1403⟩,⟨(R u109 Z2328 109),Z7778,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3289 64)⟩,⟨⟨Z752,Z5751,Z752,Z752⟩,⟨Z1584,(R (R Z7310 u16 16) u92 92),Z1584,Z1584⟩,(R u113 Z2613 113),Z3614⟩,⟨⟨Z1009,Z6718,Z1009,Z1009⟩,⟨Z1863,Z7428,Z1863,Z1863⟩,Z2821,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5050,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1161 23),Z6941,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2228 107),(R Z7633 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5594 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1435 u26 26),(R Z7108 u92 92),(R Z1435 u26 26),(R Z1435 u26 26)⟩,Z2479,Z3434⟩,⟨⟨(R Z826 u78 78),Z5870,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1610,(R Z7330 u16 16),Z1610,Z1610⟩,Z2663,Z3710⟩,⟨⟨(R Z1041 u92 92),Z6780,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1888,Z7455,Z1888,Z1888⟩,(R u64 Z2851 64),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5265,Z187,Z187⟩,⟨(R Z1227 u8 8),Z6966,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2247 43),Z7669,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z586 u16 16),(R (R Z5620 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1498,Z7167,Z1498,Z1498⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3491⟩,⟨⟨Z936,Z6182,Z936,Z936⟩,⟨(R Z1646 u16 16),(R (R Z7360 u16 16) u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2688 49),Z3765⟩,⟨⟨Z1100,Z6848,Z1100,Z1100⟩,⟨Z2017,Z7508,Z2017,Z2017⟩,Z2879,(R (R Z4839 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4888 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1127,(R Z6907 u92 92),Z1127,Z1127⟩,⟨(R u38 Z2061 38),(R Z7568 u92 92),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R u126 Z2973 126)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5379,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1304 u81 81) u90 90),Z7001,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u109 Z2314 109),(R Z7735 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩,⟨⟨(R u109 Z663 109),Z5673,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u126 Z1560 126),Z7261,(R u126 Z1560 126),(R u126 Z1560 126)⟩,(R u113 Z2557 113),Z3583⟩,⟨⟨Z997,Z6438,Z997,Z997⟩,⟨(R Z1807 u33 33),Z7405,(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u126 Z2778 126),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4981 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R Z6927 u16 16),Z1146,Z1146⟩,⟨(R Z2176 u46 46),(R Z7592 u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z414 1),(R (R Z5439 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),Z7032,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7784,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3324⟩,⟨⟨Z767,Z5775,Z767,Z767⟩,⟨Z1588,(R Z7316 u16 16),Z1588,Z1588⟩,Z2626,Z3637⟩,⟨⟨Z1021,Z6725,Z1021,Z1021⟩,⟨Z1874,(R Z7434 u92 92),Z1874,Z1874⟩,(R Z2836 u87 87),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1165 23),Z6946,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2233 107),(R Z7646 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u43 Z522 43),(R (R Z5601 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z7119,Z1466,Z1466⟩,(R Z2486 u128 128),Z3452⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z6006,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R Z1619 u87 87),(R Z7338 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2671,Z3719⟩,⟨⟨Z1076,Z6797,Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z7459,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u64 Z2855 64),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5303,Z191,Z191⟩,⟨Z1245,Z6971,Z1245,Z1245⟩,⟨(R u43 Z2252 43),(R Z7692 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z596,(R (R Z5634 u26 26) u90 90),Z596,Z596⟩,⟨Z1506,(R Z7177 u16 16),Z1506,Z1506⟩,(R u49 Z2525 49),Z3498⟩,⟨⟨Z970,Z6304,Z970,Z970⟩,⟨Z1665,(R Z7365 u16 16),Z1665,Z1665⟩,(R u113 Z2713 113),Z3795⟩,⟨⟨Z1104,Z6852,Z1104,Z1104⟩,⟨Z2028,Z7516,Z2028,Z2028⟩,(R Z2888 u128 128),(R (R Z4850 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4902 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,Z6913,Z1132,Z1132⟩,⟨Z2083,Z7573,Z2083,Z2083⟩,(R u126 Z2989 126)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5389,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1361,Z7005,Z1361,Z1361⟩,⟨(R u109 Z2319 109),(R Z7742 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z5714,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1575,(R Z7296 u16 16),Z1575,Z1575⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨Z1001,Z6476,Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R Z7413 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u23 Z2797 23),Z3881⟩⟩,⟨⟨⟨Z87,(R (R Z4986 u26 26) u90 90),Z87,Z87⟩,⟨(R u23 Z1151 23),Z6932,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2202,Z7599,Z2202,Z2202⟩,(R u64 Z3063 64)⟩,⟨⟨(R u65 Z440 65),Z5450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R Z7056 u16 16),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7792,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3339⟩,⟨⟨Z775,Z5783,Z775,Z775⟩,⟨(R u23 Z1592 23),(R Z7321 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2650,Z3653⟩,⟨⟨Z1028,Z6758,Z1028,Z1028⟩,⟨Z1879,Z7440,Z1879,Z1879⟩,Z2840,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5235 u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u23 Z1170 23),Z6954,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2239 107),Z7654,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z548 107),(R (R Z5605 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R Z7128 u92 92),Z1477,Z1477⟩,(R u49 Z2499 49),Z3458⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z6050,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R Z1624 u87 87),(R (R Z7343 u16 16) u92 92),(R Z1624 u87 87),(R Z1624 u87 87)⟩,Z2675,Z3737⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z6812,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u38 Z1955 38),Z7489,(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2863,(R (R (R (R Z4829 u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5340 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6975,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2272 107),Z7699,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z614 u92 92),(R (R Z5642 u26 26) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1513,(R Z7184 u16 16),Z1513,Z1513⟩,(R u49 Z2529 49),Z3521⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z6350,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7379 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2720 113),Z3813⟩,⟨⟨Z1108,Z6869,Z1108,Z1108⟩,⟨Z2041,(R Z7525 u92 92),Z2041,Z2041⟩,(R Z2892 u128 128),(R (R Z4861 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24438 ok24438)
