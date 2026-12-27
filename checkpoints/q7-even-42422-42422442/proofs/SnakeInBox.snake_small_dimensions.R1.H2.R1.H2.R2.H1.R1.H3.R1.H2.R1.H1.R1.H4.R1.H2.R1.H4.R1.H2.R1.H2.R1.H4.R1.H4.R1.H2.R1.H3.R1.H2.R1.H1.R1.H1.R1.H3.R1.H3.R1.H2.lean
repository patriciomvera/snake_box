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
private def s25420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708756708950046) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 17047683100) (lf 1351843) (lf 1351843)) (node (lf 434205) (lf 1044951121154342920) (lf 434205) (lf 434205)) (node (lf 16577847527) (lf 6493992581253686394892) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111943) (lf 774698303697944592) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824421) (lf 864791195287994408) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980235) (lf 122605479116820) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 7674611236765148987428) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842271574581174410) (lf 105563317043224) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34637904994343) (lf 1144027566593130540) (lf 34637904994343) (lf 34637904994343)) (node (lf 1745107) (lf 116009885696042) (lf 1745107) (lf 1745107)) (lf 3440913)) (node (node (lf 10268893319) (lf 783718697226534940) (lf 10268893319) (lf 10268893319)) (node (lf 133603213631667) (lf 954868686601748538) (lf 133603213631667) (lf 133603213631667)) (node (lf 2056395) (lf 16376496339) (lf 2056395) (lf 2056395)) (lf 3359055))) (node (node (node (lf 1335443) (lf 105565197197364) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 864786796570329118) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 950356287794053132) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 792710504392294412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9597722763) (lf 7600815242275805528080) (lf 9597722763) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 7822338313941447966760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 14161281086) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150688575524852891828) (lf 1071986464693010468) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 97316511015053) (lf 7527028270378879615000) (lf 97316511015053) (lf 97316511015053)) (node (lf 91277957943850287122137102) (lf 1116994973846683694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 974937) (lf 122607358115888) (lf 974937) (lf 974937)) (lf 3440927)) (node (node (lf 720660063086346376) (lf 105564659351580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517816152213) (lf 136353267843150) (lf 99517816152213) (lf 99517816152213)) (node (lf 1013431976714764496) (lf 129753110609928) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 113262583898190) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 139650862923806) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302198343) (lf 134155385012236) (lf 5302198343) (lf 5302198343)) (node (lf 15772246187) (lf 1062942980077600782) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136196747268) (lf 6715425569931664982032) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913991695749628042) (lf 7600842279266732589100) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 116009483042852) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905708437736) (lf 1062947380003225642) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 114910844690577) (lf 864790094702608408) (lf 114910844690577) (lf 114910844690577)) (node (lf 1450033) (lf 864793395116589108) (lf 1450033) (lf 1450033)) (node (lf 1826967) (lf 129756533506098) (lf 1826967) (lf 1826967)) (lf 3457327)) (node (node (lf 1279038238836817932) (lf 123157382332444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100617260679318) (lf 1117009269511323724) (lf 100617260679318) (lf 100617260679318)) (node (lf 1990887) (lf 74770951897096) (lf 1990887) (lf 1990887)) (lf 918841536031588368))) (node (node (node (lf 11208351879) (lf 139651802751054) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 864785697729773608) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035269) (lf 1004417075643023374) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773255855) (lf 1062977065341222932) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 43433863667727) (lf 7600959357463881646096) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125925) (lf 7379535393577343860780) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 116009617260582) (lf 5436416017) (lf 5436416017)) (node (lf 1148555360443678942) (lf 129757942186046) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117110136283283) (lf 1144024266716020760) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751733905) (lf 139654621200436) (lf 106114751733905) (lf 106114751733905)) (node (lf 14564270233) (lf 130856044576830) (lf 14564270233) (lf 14564270233)) (lf 3162431)) (node (node (lf 123705863954577) (lf 116561118134300) (lf 123705863954577) (lf 123705863954577)) (node (lf 3959840811) (lf 1004392885984198664) (lf 3959840811) (lf 3959840811)) (node (lf 15638241477) (lf 134156257394696) (lf 15638241477) (lf 15638241477)) (lf 107212987154460)))) (node (node (node (node (lf 1106053) (lf 954852741804097566) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7379454321087469649950) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 1071979315988381704) (lf 34638576148511) (lf 34638576148511)) (node (lf 15503777959) (lf 8560027917512914272268) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 927820693310242832) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 864793394311282728) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 129757338566676) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 792723698129174564) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 136349642620952) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123601455) (lf 139653010522156) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 950367284923760682) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 10671546503) (lf 105564390883356) (lf 10671546503) (lf 10671546503)) (node (lf 8929061900174174208146) (lf 1008922877246472250) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101305045) (lf 7674476113383164837896) (lf 15101305045) (lf 15101305045)) (lf 3375445))) (node (node (node (lf 872488965) (lf 107215270133818) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 6862999530218191224862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 122604942196748) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020815994978472) (lf 936825693676224524) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11476787339) (lf 1144006673992843280) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 1117005968560472104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 122609506451536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130803) (lf 91263626313766) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697059465) (lf 1144006674529714200) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524477583) (lf 139650863054894) (lf 97318524477583) (lf 97318524477583)) (node (lf 581655) (lf 1004410480854859824) (lf 581655) (lf 581655)) (lf 3195173)) (node (node (lf 972865490711117960) (lf 954857684640038940) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 99517749035156) (lf 16644833472) (lf 99517749035156) (lf 99517749035156)) (node (lf 1013431976446263456) (lf 7674584199774221926408) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 16644595904) (lf 11074183301) (lf 11074183301)) (node (lf 127005338427527) (lf 1144026466141962270) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503843527) (lf 1004392886386851854) (lf 15503843527) (lf 15503843527)) (node (lf 130307833233612) (lf 8781587005880947834894) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112711552868493) (lf 1116992772810129424) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 6715425585324827770924) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 1004417077119418404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905574121688) (lf 1062977066817617962) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10403094675) (lf 1144014371111223320) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 7822257255745224917044) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002143725928598) (lf 116011630624824) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3162419)) (node (node (lf 10551960982613777399822) (lf 900819985864507420) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 135252212498582) (lf 1144030867409764430) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925315) (lf 1071931485487300616) (lf 1925315) (lf 1925315)) (lf 139651064135696))) (node (node (node (lf 7305658333200028598407) (lf 139652205404244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 6715398561528040243240) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668971721) (lf 129757338517518) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712696787118) (lf 129753781895210) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 113810124972175) (lf 7600977371862391160848) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577741) (lf 1116994973712465964) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858284177) (lf 950367284655325222) (lf 114912858284177) (lf 114912858284177)) (node (lf 3252619) (lf 1071986467645800528) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 1117009266021662744) (lf 117110136283269) (lf 117110136283269)) (node (lf 864788446912512144) (lf 1008908583326662710) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 614427) (lf 129756533653572) (lf 614427) (lf 614427)) (lf 3547567)) (node (node (lf 123708011454617) (lf 954873077803057180) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816283967642) (lf 1004396184519131144) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906676901) (lf 6272532573176966791180) (lf 15906676901) (lf 15906676901)) (lf 107213926793244)))) (node (node (node (node (lf 1597573) (lf 107215270019116) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 6420241643651337650206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11732412989545260630046) (lf 1004384090159480844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13282128667113555558440) (lf 8781397853597086302220) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379382255801213173892) (lf 6715326490739862650896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 927847087629516840) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495239061920055308) (lf 122606553661476) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 134706483601589) (lf 1098976176619536420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 26939175837705) (lf 7379409281792660979736) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049810471) (lf 864790096179003438) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771093) (lf 1044957720505810986) (lf 134704738771093) (lf 134704738771093)) (lf 3424537)) (node (node (lf 1253401) (lf 954855485616750620) (lf 1253401) (lf 1253401)) (node (lf 31339638579237) (lf 139653010636858) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 7674485120582419595272) (lf 778319) (lf 778319)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 123157785894970) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 1116992773749653534) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 950373879980359692) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 1062977064804352012) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 1008900884195016720) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 139653010489384) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 130856850292846) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783987) (lf 129753512656934) (lf 17114783987) (lf 17114783987))) (node (node (lf 97316510998665) (lf 864785696656031768) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384971431) (lf 1117009267498057774) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777863) (lf 129757338796080) (lf 1777863) (lf 1777863)) (lf 3162407)) (node (node (lf 10671579283) (lf 810743593928343580) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 7822338331533634011208) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 747672309095251976) (lf 876647) (lf 876647)) (lf 734170311808974864))) (node (node (node (lf 1006706695) (lf 136352865214536) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1144030864188538910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 1004396184921784334) (lf 44535120437257) (lf 44535120437257)) (node (lf 1067481769849749676) (lf 6567779561946705330196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046280383705464964) (lf 1116994971833417744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 1008905284120641580) (lf 3288703013) (lf 3288703013)) (node (lf 5436465229) (lf 129757338697764) (lf 5436465229) (lf 5436465229)) (node (lf 16846315707) (lf 1062957276010676272) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 1116994972370288664) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 954868686199095348) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272277) (lf 15839420472) (lf 15101272277) (lf 15101272277)) (lf 3178809)) (node (node (lf 8191075032088930599054) (lf 139650190983196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 31339638497305) (lf 139654621462612) (lf 31339638497305) (lf 31339638497305)) (node (lf 1597603) (lf 1062957273326321672) (lf 1597603) (lf 1597603)) (lf 878304192119652376))) (node (node (node (lf 40134926016521) (lf 684626310076760080) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 1116988376374165544) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 950349691261059092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944145) (lf 129757942644840) (lf 7449944145) (lf 7449944145))) (node (node (lf 113811198697611) (lf 1117009265484791824) (lf 113811198697611) (lf 113811198697611)) (node (lf 1062946280693907596) (lf 1008916279237083180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556881) (lf 1044957720237375526) (lf 123709085556881) (lf 123709085556881)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 756691601501437980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92484965266054652776169490) (lf 139650863120438) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2056413) (lf 134154580262992) (lf 2056413) (lf 2056413)) (lf 3293509)) (node (node (lf 1008911880453079192) (lf 139651667558428) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1126002723126591642) (lf 116007603994632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074085041038983332) (lf 1062927586780364812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 107214866432028)))) (node (node (node (node (lf 1597575) (lf 123158389948460) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 1008900885134540830) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953452704) (lf 950350790235832332) (lf 12953452704) (lf 12953452704)) (node (lf 136904835899593) (lf 7674611223571009454092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 6346436645261274316816) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 7600959370658021179432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323589) (lf 122606956314666) (lf 130306155323589) (lf 130306155323589)) (node (lf 134705544077493) (lf 129753378439204) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389090457605750792) (lf 6420223625954293252120) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34637770711055) (lf 1116992774823395374) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117540287063797563540) (lf 1071979318270083114) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440925)) (node (node (lf 10330573028832560988180) (lf 783720896249823260) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639461) (lf 954875284074168396) (lf 3825639461) (lf 3825639461)) (node (lf 2089183) (lf 7674512142180183867400) (lf 2089183) (lf 2089183)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 109964049014856) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 1116994972772941854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 129757338501132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 8781316789903305113614) (lf 16846282987) (lf 16846282987))) (node (node (lf 42334217707533) (lf 864786795630805008) (lf 42334217707533) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 6862972516317008347180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 1004393987374891044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 1062977066549182502) (lf 16577781943) (lf 16577781943))) (node (node (lf 114910844559501) (lf 7600842268271616311320) (lf 114910844559501) (lf 114910844559501)) (node (lf 1071953480082866342) (lf 139654621151278) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 2023635) (lf 134155385307184) (lf 2023635) (lf 2023635)) (lf 3162411)) (node (node (lf 12550627467) (lf 123156979630108) (lf 12550627467) (lf 12550627467)) (node (lf 34638307680295) (lf 139653010751560) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990885) (lf 7674611221371986198536) (lf 1990885) (lf 1990885)) (lf 878296495001272336))) (node (node (node (lf 10134560903) (lf 136353133649996) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 6420241649148895789096) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 116008006647822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773485263) (lf 765693304674533396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 123158188392464) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 1008906383632285740) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465169) (lf 1004396186532397094) (lf 5436465169) (lf 5436465169)) (node (lf 1148555360443678942) (lf 134152364425266) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 83417800140907063963435012) (lf 136352327991320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783057) (lf 1117002670830846004) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101272265) (lf 16376291384) (lf 15101272265) (lf 15101272265)) (lf 3178813)) (node (node (lf 88521357598865) (lf 123157785034780) (lf 88521357598865) (lf 88521357598865)) (node (lf 1405154423310975000) (lf 1004380791356112904) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149)) (lf 918841536568459288))) (node (node (node (lf 92918464454791) (lf 1008889889078575120) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 7600869298665473605672) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 1004399483859370004) (lf 1663051) (lf 1663051)) (node (lf 860241) (lf 8560036937906308562980) (lf 860241) (lf 860241))) (node (node (lf 113811198828687) (lf 139654620905488) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189349415) (lf 1117004869317263404) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229322190992) (lf 1071979318001647654) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244301)) (node (node (lf 3691192343) (lf 954849988058529820) (lf 3691192343) (lf 3691192343)) (node (lf 133602945179827) (lf 139653010604086) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826971) (lf 1071984269629177960) (lf 1826971) (lf 1826971)) (lf 3457353)) (node (node (lf 303139) (lf 136353669611548) (lf 303139) (lf 303139)) (node (lf 3959791645) (lf 936823494854443016) (lf 3959791645) (lf 3959791645)) (node (lf 16040927463) (lf 8559955859918876213260) (lf 16040927463) (lf 16040927463)) (lf 113262784528412))))) (node (node (node (node (node (lf 90119) (lf 878296495940796446) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 6420223629252828135454) (lf 1368227) (lf 1368227)) (node (lf 368669) (lf 1044957718224109576) (lf 368669) (lf 368669)) (node (lf 16040911047) (lf 738667308461096972) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 783705503086903312) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 7822239234749645635624) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 950373880517230612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842271574581174406) (lf 918817891967795224) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 1117009267363840044) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 122606955462698) (lf 1728707) (lf 1728707)) (lf 3457297)) (node (node (lf 12282175639) (lf 810740295393411100) (lf 12282175639) (lf 12282175639)) (node (lf 6863008549520194945170) (lf 123158188736570) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1663131) (lf 16376496351) (lf 1663131) (lf 1663131)) (lf 3440975))) (node (node (node (lf 1597587) (lf 107215270084660) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1116988375703076894) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1004399483322499084) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 7674638245168773726220) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403029131) (lf 7822176171160722800656) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 1117004869048827944) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130306960629901) (lf 14966587454) (lf 130306960629901) (lf 130306960629901)) (node (lf 1103514964915290292) (lf 792724797640802342) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114908697059469) (lf 7600815246673852039192) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524510375) (lf 1144016571610906670) (lf 97318524510375) (lf 97318524510375)) (node (lf 729111) (lf 116010288398384) (lf 729111) (lf 729111)) (lf 3473695)) (node (node (lf 972865490711134356) (lf 900814488306286620) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 134702322573477) (lf 139651802726478) (lf 134702322573477) (lf 134702322573477)) (node (lf 8302034753247350751392) (lf 6125057697579801018376) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 116561118781524) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 7822320294045380313118) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893181639) (lf 116009215311886) (lf 13893181639) (lf 13893181639)) (node (lf 9224444023324234301610) (lf 129751901995022) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743115) (lf 6862999522521609830416) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 1008901985585709100) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 122606552809508) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905708437720) (lf 129753781043242) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7674638247921714299016) (lf 1116991673835356184) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941189333009) (lf 7379535397975390371892) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023623) (lf 1071972721737187378) (lf 2023623) (lf 2023623)) (lf 3178801)) (node (node (lf 1302559) (lf 136351521865756) (lf 1302559) (lf 1302559)) (node (lf 135252212596902) (lf 1144030867275546700) (lf 135252212596902) (lf 135252212596902)) (node (lf 1892547) (lf 936823494652919816) (lf 1892547) (lf 1892547)) (lf 954852740864573456))) (node (node (node (lf 13355835527) (lf 123159530725460) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 1116987276862521384) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 1044951121556996110) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983758) (lf 1071986463619268628) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 96216999387275) (lf 7822320286348798918672) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125901) (lf 7600896322462261133356) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858317001) (lf 122606687027238) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 130857722298430) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190661) (lf 7822338305145354944536) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544936) (lf 864793395250806838) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711884953) (lf 130856849883198) (lf 16711884953) (lf 16711884953)) (lf 3211583)) (node (node (lf 123708011454623) (lf 15033958428) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576115755) (lf 950350789967396872) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638241445) (lf 720654015100207116) (lf 15638241445) (lf 15638241445)) (lf 92369915805724)))) (node (node (node (node (lf 1138821) (lf 136352529367070) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1008898686111252510) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576082975) (lf 134154579673096) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266164902) (lf 1062939681408450572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 136349105750032) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 1008908582387138600) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495239061920104516) (lf 1071972719723921428) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 139648177504280) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 139654621134892) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531272257522516036) (lf 950373881993625642) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293461)) (node (node (lf 12282224791) (lf 900812289282998300) (lf 12282224791) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 1117009268303364154) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305037) (lf 1062926487000285192) (lf 15101305037) (lf 15101305037)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 927848738104918074) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 7600869293167915466782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 116007872479244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 129751767826444) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 6420241635954756255760) (lf 13624270987) (lf 13624270987)) (node (lf 102816082665643) (lf 1144027566324695080) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 127557510103144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114800375) (lf 1044926379994841126) (lf 17114800375) (lf 17114800375))) (node (node (lf 97317584773263) (lf 6420241640352802766872) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221927) (lf 7822338317239982850094) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038938879508502) (lf 1004417077924724784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3227941)) (node (node (lf 2080612379) (lf 123156845395996) (lf 2080612379) (lf 2080612379)) (node (lf 134152566751396) (lf 17047486656) (lf 134152566751396) (lf 134152566751396)) (node (lf 843877) (lf 8560027915313891016712) (lf 843877) (lf 843877)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 17047224483) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 1117005967889383454) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 950350790370050062) (lf 13893165191) (lf 13893165191)) (node (lf 130307833233580) (lf 1062977064938569742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 112711552835717) (lf 1144014370574352400) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251173) (lf 864790096044785708) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 1044951123033391140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114816755) (lf 1071986465095663658) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013707411) (lf 864793393237540888) (lf 12013707411) (lf 12013707411)) (node (lf 3288670225) (lf 1008908583192444980) (lf 3288670225) (lf 3288670225)) (node (lf 5973385289) (lf 116012436029496) (lf 5973385289) (lf 5973385289)) (lf 3195187)) (node (node (lf 10551960982613777367054) (lf 918834384642424860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339772813353) (lf 139653010800718) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925283) (lf 134149545852936) (lf 1925283) (lf 1925283)) (lf 107212584484888))) (node (node (node (lf 1122313) (lf 16644833475) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 6862972514117985091624) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 1071972719321268238) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712428351662) (lf 129754184548400) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198713999) (lf 1117004867438215184) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739076749) (lf 1144016571476688940) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573265) (lf 950373881725190182) (lf 123709085573265) (lf 123709085573265)) (node (lf 3318163) (lf 134156258181224) (lf 3318163) (lf 3318163))) (node (node (lf 810731505810817156) (lf 1144030863785885720) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446778294416) (lf 1116994974383554614) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1558297153620230170) (lf 129757338959940) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3178821)) (node (node (lf 123708011454609) (lf 139651399090204) (lf 123708011454609) (lf 123708011454609)) (node (lf 137451504287914) (lf 950356287525617672) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443547845) (lf 6567680478356856487948) (lf 16443547845) (lf 16443547845)) (lf 98966985670684)))) (node (node (node (node (lf 1138823) (lf 927836092177694764) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 6641602572536254922782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953452704) (lf 116009215295500) (lf 12953452704) (lf 12953452704)) (node (lf 136904835915977) (lf 6494019602851450667020) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454313395251101828) (lf 864777999537651728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 123158188589096) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724082885) (lf 116009618112550) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905641205973) (lf 1044925280483213348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 7600770210677578252312) (lf 44531361882121) (lf 44531361882121)) (node (lf 34637770743823) (lf 1144013273075974190) (lf 34637770743823) (lf 34637770743823)) (node (lf 134705007206549) (lf 129756533440554) (lf 134705007206549) (lf 134705007206549)) (lf 3522841)) (node (node (lf 13745439023113) (lf 123156576927772) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579221) (lf 954873085050912840) (lf 31339638579221) (lf 31339638579221)) (node (lf 778271) (lf 1062927586511929352) (lf 778271) (lf 778271)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 123158390063162) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1144014371513876510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 1044951121422778380) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846266603) (lf 1071986463082397708) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 1116987275251908624) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 139654621102120) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 16376291488) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 134151559168038) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697043081) (lf 1008900884731887640) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384971407) (lf 1144030865262280750) (lf 131403384971407) (lf 131403384971407)) (node (lf 2023641) (lf 1071972721602969648) (lf 2023641) (lf 2023641)) (lf 3211559)) (node (node (lf 10671579275) (lf 105564793585692) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930803) (lf 1008918480139419720) (lf 34638441930803) (lf 34638441930803)) (node (lf 942183) (lf 7674593206973476683784) (lf 942183) (lf 942183)) (lf 878285499884830736))) (node (node (node (lf 2617319431) (lf 139651400097864) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 136354475524126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 950356287928270862) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307430383788) (lf 738671706507608084) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 918828891648401546) (lf 1144016569597640720) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055082509) (lf 1144013272941756460) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523155985) (lf 1071972720797663268) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250171) (lf 1062977067220271152) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 1144016570134511640) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526737) (lf 123158188687412) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564368585) (lf 15839518776) (lf 14564368585) (lf 14564368585)) (lf 3211577)) (node (node (lf 999887088878043286) (lf 105565598990364) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11511025036863824265240) (lf 17047683296) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8929278100447367282850) (lf 8781532959386884407304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 105564056256536))) (node (node (node (lf 40134926082057) (lf 6198790635077291409424) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 1144009974138388520) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 950350790772703252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944113) (lf 6494001601647080685604) (lf 7449944113) (lf 7449944113))) (node (node (lf 96217938911367) (lf 1144030863249014800) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062944631225090188) (lf 1117002670293975084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085524113) (lf 129756533407782) (lf 123709085524113) (lf 123709085524113)) (lf 3293449)) (node (node (lf 954862087250813060) (lf 774706000279355420) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 92487031319406406334308386) (lf 1144027567264219190) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1810587) (lf 129757943062632) (lf 1810587) (lf 1810587)) (lf 3375433)) (node (node (lf 1008911880453079184) (lf 954876376337989660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1126002723126591642) (lf 122604673761288) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 8781289767206029213708) (lf 1892455) (lf 1892455)) (lf 12886237212)))) (node (node (node (node (lf 1204363) (lf 139651064381486) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 1116987276191432734) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953452704) (lf 1004393985764278284) (lf 12953452704) (lf 12953452704)) (node (lf 136904835899561) (lf 8560054939110678544396) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 6420223621556246741008) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915957384) (lf 7822320299542938452008) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724033677) (lf 116010289201200) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117027414004498644) (lf 1062963872275234852) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035389090457605734408) (lf 6715371531134182948888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 61027123585063) (lf 1144014372587618350) (lf 61027123585063) (lf 61027123585063)) (node (lf 9003002018649834406036) (lf 134154579951658) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522845)) (node (node (lf 10330573028832560988168) (lf 810742494416699420) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639445) (lf 136353133625420) (lf 3825639445) (lf 3825639445)) (node (lf 1826975) (lf 1062930885046861832) (lf 1826975) (lf 1826975)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 109964250579016) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1144016570537164830) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1071972719187050508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 6272631653468280750094) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 1008901983706660880) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810658) (lf 864786797509853228) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929432590) (lf 950352990869733412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372063017957968363702) (lf 1071986464827228198) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 97317584773257) (lf 1116988375300423704) (lf 97317584773257) (lf 97317584773257)) (node (lf 8781442908838841073806) (lf 6863008549512073887796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728663) (lf 116010422566962) (lf 1728663) (lf 1728663)) (lf 3195179)) (node (node (lf 837756402512576650) (lf 136351119163420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407757334) (lf 139654621364296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 1062942979674947592) (lf 1876163) (lf 1876163)) (lf 878304191582781456))) (node (node (node (lf 11208302727) (lf 139651668533324) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 6641602578033813061672) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 122605076414478) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773485231) (lf 801722101290909716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603766799) (lf 136352327925776) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292621) (lf 1116992774689177644) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 950356289538883622) (lf 5436448841) (lf 5436448841)) (node (lf 140204511772894) (lf 129754317963314) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 83418980840616371454885892) (lf 139650862874648) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 7822338320538517733428) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950553) (lf 127558314950718) (lf 16711950553) (lf 16711950553)) (lf 3244349)) (node (node (lf 106113677910169) (lf 136351924568092) (lf 106113677910169) (lf 106113677910169)) (node (lf 1531963) (lf 950340894362599432) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 1098992667415150600) (lf 6778560549) (lf 6778560549)) (lf 954852741401444376))) (node (node (node (lf 110510650499207) (lf 1116976280135467024) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 1116991674909098024) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 950357387842568212) (lf 5302231115) (lf 5302231115)) (node (lf 860209) (lf 1062940782530707492) (lf 860209) (lf 860209))) (node (node (lf 6420178585566483398790) (lf 756688302966538264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994347) (lf 1144026467081486380) (lf 34637904994347) (lf 34637904994347)) (node (lf 1008921229322158224) (lf 950356289807319082) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293453)) (node (node (lf 3691241495) (lf 136350045290524) (lf 3691241495) (lf 3691241495)) (node (lf 102816485367955) (lf 139654621216822) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728715) (lf 134155989573736) (lf 1728715) (lf 1728715)) (lf 3375437)) (node (node (lf 319523) (lf 139652204494876) (lf 319523) (lf 319523)) (node (lf 483373) (lf 950373879711924232) (lf 483373) (lf 483373)) (node (lf 16577798375) (lf 936836692819181580) (lf 16577798375) (lf 16577798375)) (lf 15033983004))))) (node (node (node (node (node (lf 155655) (lf 878304192522305566) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 6641584558137745408030) (lf 1400995) (lf 1400995)) (node (lf 1423169371576303644) (lf 129756533161992) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 16040911015) (lf 738667308863750156) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 837748699420655632) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 1116992774420742184) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1044951121959649300) (lf 1679437) (lf 1679437)) (node (lf 16846348531) (lf 1062942981553995812) (lf 16846348531) (lf 16846348531))) (node (node (lf 7600842271574514024582) (lf 954846689523630104) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060967) (lf 1144030865128063020) (lf 61026184060967) (lf 61026184060967)) (node (lf 1990867) (lf 116009885745194) (lf 1990867) (lf 1990867)) (lf 3522833)) (node (node (lf 10671546515) (lf 819747494782369820) (lf 10671546515) (lf 10671546515)) (node (lf 8929061901273753084066) (lf 136352328269882) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2056347) (lf 5460866824533992112136) (lf 2056347) (lf 2056347)) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 139651064447030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1144009973467299870) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 950357387305697292) (lf 1663171) (lf 1663171)) (node (lf 1049465172316979368) (lf 1062946278478315532) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 1008898685171728400) (lf 11476770955) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 1144026466813050920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 116011631378500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117027413064843444) (lf 8560081975002093977638) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88520417992841) (lf 7822176175558769311768) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524510351) (lf 927847088032170030) (lf 97318524510351) (lf 97318524510351)) (node (lf 680007) (lf 122607358165040) (lf 680007) (lf 680007)) (lf 3522847)) (node (node (lf 972861642219094152) (lf 918828887084204060) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134702322573461) (lf 136353670496340) (lf 134702322573461) (lf 134702322573461)) (node (lf 1013431976714764448) (lf 6272631650169745866760) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 116561320345684) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 1117002669354450974) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 122606285078542) (lf 15503794375) (lf 15503794375)) (node (lf 130307900154029) (lf 1071934784022233102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835723) (lf 864790094165737488) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 1116988376642601004) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 116009483092004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1121531563521933528) (lf 129753781092394) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422724115) (lf 1144013271599579160) (lf 3422724115) (lf 3422724115)) (node (lf 3288719401) (lf 7527109350565335220276) (lf 3288719401) (lf 3288719401)) (node (lf 1630359) (lf 14160478264) (lf 1630359) (lf 1630359)) (lf 3211569)) (node (node (lf 10551960965571011592206) (lf 139650056749084) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135252212596886) (lf 139653010784332) (lf 135252212596886) (lf 135252212596886)) (node (lf 1892515) (lf 1044909887320424456) (lf 1892515) (lf 1892515)) (lf 954870333050617872))) (node (node (node (lf 11208417415) (lf 123159530987604) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 1144008874626744360) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906181) (lf 1044957718626762766) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712696983726) (lf 134156257493012) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387271) (lf 1117002668414926864) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390243469) (lf 7822257251347178405932) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 116009617309734) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 1062963874422718532) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235077) (lf 1117004867975086104) (lf 117108257235077) (lf 117108257235077)) (node (lf 797232803100295312) (lf 7527109351664846848054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 680011) (lf 16376291390) (lf 680011) (lf 680011)) (lf 3244351)) (node (node (lf 106113677861009) (lf 16644571164) (lf 106113677861009) (lf 106113677861009)) (node (lf 102816351084699) (lf 1004393985495842824) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413)) (lf 107213658325020)))) (node (node (node (node (lf 1204357) (lf 139651064250398) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1116985077168144414) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638307647519) (lf 1004380791624548364) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908841) (lf 8781388846397831544844) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 139647640633360) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 1116994973444030504) (lf 97318121808009) (lf 97318121808009)) (node (lf 12248998395249496195084) (lf 134154579771412) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905641320661) (lf 1062946280088928292) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175854089) (lf 6198817661073102192664) (lf 26939175854089) (lf 26939175854089)) (node (lf 34637770743847) (lf 6715425586424339398702) (lf 34637770743847) (lf 34637770743847)) (node (lf 12544182333624451366932) (lf 1004417077522071594) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3375385)) (node (node (lf 12282159239) (lf 918826688060915740) (lf 12282159239) (lf 12282159239)) (node (lf 1482805) (lf 1144030866067587130) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 8781280757807751200776) (lf 14832804045) (lf 14832804045)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 954865386523361338) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1144013272002232350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 122604942245900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 1062957273594757132) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 6641602564839673528336) (lf 11476885643) (lf 11476885643)) (node (lf 96218878664843) (lf 1117009267095404584) (lf 96218878664843) (lf 96218878664843)) (node (lf 8707854107422429315212) (lf 15839420576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 129753512607782) (lf 16712130791) (lf 16712130791))) (node (node (lf 114910844559503) (lf 6641602569237720039448) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403519221903) (lf 1117005968963125294) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777875) (lf 1044957720908464176) (lf 1777875) (lf 1777875)) (lf 3260709)) (node (node (lf 3959660571) (lf 136350984929308) (lf 3959660571) (lf 3959660571)) (node (lf 134152566751380) (lf 17047683264) (lf 134152566751380) (lf 134152566751380)) (node (lf 876645) (lf 1062939681140015112) (lf 876645) (lf 876645)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 17047249088) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 1144027565653606430) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486430125394151096454) (lf 1004393985898496014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1067481769849749676) (lf 1071986463216615438) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774698310208405636) (lf 864793392700669968) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1044957720103157796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114816747) (lf 134156257673258) (lf 17114816747) (lf 17114816747))) (node (node (lf 12013756563) (lf 7379535382582227583000) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 1116994974249336884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385241) (lf 127557509644344) (lf 5973385241) (lf 5973385241)) (lf 3227955)) (node (node (lf 86441664369572064459407374) (lf 123157516566556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772813337) (lf 136354475966548) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990851) (lf 936823494652968968) (lf 1990851) (lf 1990851)) (lf 774708756306296856))) (node (node (node (lf 22541666230281) (lf 17047486659) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 864786797241417768) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769540) (lf 1071979316391034894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9372022478413690945710) (lf 15839002680) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96217938911371) (lf 1117005966949859344) (lf 96217938911371) (lf 96217938911371)) (node (lf 792728653582860428) (lf 136352328155180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 1004417077253636134) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 134156392431726) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 139653010358296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 1144016572147777590) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 129756533751888) (lf 1810643) (lf 1810643)) (lf 3195205)) (node (node (lf 864779649745617040) (lf 954875276826345500) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 137451504287898) (lf 1004399483054063624) (lf 137451504287898) (lf 137451504287898)) (node (lf 16443547813) (lf 639588117061419020) (lf 16443547813) (lf 16443547813)) (lf 107214463729692)))) (node (node (node (node (lf 1204359) (lf 927848737165393964) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 6862963501421172195358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581232) (lf 122606285062156) (lf 1581232) (lf 1581232)) (node (lf 136904835915945) (lf 765688906225369100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767399558) (lf 1116979578670399504) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044931881915957412) (lf 136352328122408) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082829) (lf 122606687879206) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905641205941) (lf 129753378390052) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44533509398537) (lf 1116979579207270424) (lf 44533509398537) (lf 44533509398537)) (node (lf 61027123585067) (lf 6863008546213539004462) (lf 61027123585067) (lf 61027123585067)) (node (lf 134704470204565) (lf 129757338746922) (lf 134704470204565) (lf 134704470204565)) (lf 3375389)) (node (node (lf 31337759285257) (lf 136350716461084) (lf 31337759285257) (lf 31337759285257)) (node (lf 3557187621) (lf 136352865189960) (lf 3557187621) (lf 3557187621)) (node (lf 1843423) (lf 1098956383530893320) (lf 1843423) (lf 1843423)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 136352529596474) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 864793393640194078) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840311429) (lf 1044957718492545036) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726091) (lf 134156257427468) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 1144008873016131600) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167055019) (lf 6641611587432091074604) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465414) (lf 16376389792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783975) (lf 8781532975879558823974) (lf 17114783975) (lf 17114783975))) (node (node (lf 97317584773261) (lf 1116987275788779544) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403384938639) (lf 136354475655214) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777815) (lf 1071979318672736304) (lf 1777815) (lf 1777815)) (lf 3227943)) (node (node (lf 12550660251) (lf 927837185984806940) (lf 12550660251) (lf 12550660251)) (node (lf 31339772796967) (lf 1117009269242888264) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581)) (lf 107212047613968))) (node (node (node (lf 2617368583) (lf 954875282128011340) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 139653010407454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1004399483456716814) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 8781388850795878055956) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 900825488254631952) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702989) (lf 6863008545114027376684) (lf 3288702989) (lf 3288702989)) (node (lf 5436465225) (lf 1071979317867429924) (lf 5436465225) (lf 5436465225)) (node (lf 1144052310303654074) (lf 1071986465498316848) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 46732801155093) (lf 900825488791502872) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 136352328220724) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711885013) (lf 130856044576824) (lf 16711885013) (lf 16711885013)) (lf 3277113)) (node (node (lf 999887088878043278) (lf 918836583665713180) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1405154423445291048) (lf 950336496316022792) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069)) (lf 107215269855256))) (node (node (node (lf 79791760605864921497911300) (lf 7526956208386795044880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 864790095776350248) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769480) (lf 950352989795991572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909393) (lf 747687701855387684) (lf 909393) (lf 909393))) (node (node (lf 113810124955783) (lf 136354475409424) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062946280693858444) (lf 1144024268058198060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322191048) (lf 129757338714150) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178765)) (node (node (lf 1237015) (lf 783713199668314140) (lf 1237015) (lf 1237015)) (node (lf 92487031301390908245950482) (lf 1117009268034928694) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827027) (lf 129757943160936) (lf 1827027) (lf 1827027)) (lf 3408201)) (node (node (lf 8265006124671624741008) (lf 139651801792540) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 3959857181) (lf 116007604043784) (lf 3959857181) (lf 3959857181)) (node (lf 7047274535) (lf 6124985642184786214924) (lf 7047274535) (lf 7047274535)) (lf 13087801372)))) (node (node (node (node (lf 1335435) (lf 837768497676632116) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 1144008873955655710) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953452704) (lf 950352989259120652) (lf 12953452704) (lf 12953452704)) (node (lf 128108474212521) (lf 1062942979943383052) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885787659) (lf 6641584550441164013584) (lf 2885787659) (lf 2885787659)) (node (lf 1044931881915941000) (lf 1117002670025539624) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323533) (lf 122607358967856) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117027414004498612) (lf 8781587017975575740452) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 79724190736521) (lf 6862945483724127797272) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049777679) (lf 864793394713935918) (lf 61026049777679) (lf 61026049777679)) (node (lf 9002984002601856041108) (lf 950357389721616432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359007)) (node (node (lf 88520954929301) (lf 819749693805658140) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 139651668508748) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890896033) (lf 8781316786604770230280) (lf 123709890896033) (lf 123709890896033)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 112163072270412) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 927847086958428190) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 1071979316256817164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 1062939681542668302) (lf 16040943787) (lf 16040943787))) (node (node (lf 80999653353768227677749252) (lf 1116988374763552784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 7379481350381815316524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967751) (lf 1004396186398179364) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905775554793) (lf 8560081977201117233194) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114909770817673) (lf 1144009973064646680) (lf 114909770817673) (lf 114909770817673)) (node (lf 1071953480082866318) (lf 7600878312461798129716) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1827015) (lf 116010422616114) (lf 1827015) (lf 1827015)) (lf 3244331)) (node (node (lf 1946378261) (lf 139649654046748) (lf 1946378261) (lf 1946378261)) (node (lf 100617327796375) (lf 7822347340931912024140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 7674638242969750470664) (lf 1876131) (lf 1876131)) (lf 105564056190992))) (node (node (node (lf 13355786375) (lf 954876381639639118) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 6715389554328785485864) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 116008006696974) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452495) (lf 1098976175545794580) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789811215) (lf 139650862809104) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577771) (lf 1144014372453400620) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388905489) (lf 1004399485067329574) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204511707358) (lf 15838199864) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 99516071190675) (lf 7822320290746845429784) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390276241) (lf 136354475704372) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272217) (lf 15839420478) (lf 15101272217) (lf 15101272217)) (lf 3277117)) (node (node (lf 123705863954585) (lf 139650459451420) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341811) (lf 116009215262728) (lf 4228341811) (lf 4228341811)) (node (lf 15906709733) (lf 1062977064535916552) (lf 15906709733) (lf 15906709733)) (lf 136352529317912))) (node (node (node (lf 92919001325703) (lf 1143997877899690000) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128457) (lf 1144013272673321000) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 116008409301012) (lf 13893214411) (lf 13893214411)) (node (lf 7047094321) (lf 6494019616045590200356) (lf 7047094321) (lf 7047094321))) (node (node (lf 7600770206283894702214) (lf 774702701744455704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 1008919577772015660) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229187940496) (lf 1004399485335765034) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3375377)) (node (node (lf 10268893331) (lf 139648580173852) (lf 10268893331) (lf 10268893331)) (node (lf 133603213615283) (lf 900825491073204282) (lf 133603213615283) (lf 133603213615283)) (node (lf 2056403) (lf 130857723125870) (lf 2056403) (lf 2056403)) (lf 3391821)) (node (node (lf 352291) (lf 16644833308) (lf 352291) (lf 352291)) (node (lf 483357) (lf 936823495659749384) (lf 483357) (lf 483357)) (node (lf 15638257863) (lf 129753110642700) (lf 15638257863) (lf 15638257863)) (lf 16644595740))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564056305694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 6715371534432717832222) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 129757338468360) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577781927) (lf 7674584201973245181964) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001391241) (lf 105562780172304) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 1144014372184965160) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 129756533260308) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 8781415881189735350308) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 123155503087640) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 136354475638828) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728659) (lf 122606955511850) (lf 1728659) (lf 1728659)) (lf 3178773)) (node (node (lf 12282159251) (lf 837761893560287260) (lf 12282159251) (lf 12282159251)) (node (lf 8929043885775664726162) (lf 139650863153210) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956932425629850) (lf 6051162634893771505672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3539279))) (node (node (node (lf 1089541) (lf 105565599850554) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 6715425577628246376478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 116007872430092) (lf 1613893) (lf 1613893)) (node (lf 1117020816129196200) (lf 129751767777292) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624254603) (lf 1116985076228620304) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 1008919577503580200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8117504253868195217548) (lf 116012436684880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 801731996895559718) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 1116985076765491224) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221931) (lf 136352328171566) (lf 131403519221931) (lf 131403519221931)) (node (lf 778311) (lf 950367285326413872) (lf 778311) (lf 778311)) (lf 3178789)) (node (node (lf 972865490711134344) (lf 927836086473162780) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 134702322458773) (lf 139652205379668) (lf 134702322458773) (lf 134702322458773)) (node (lf 1013431976714698912) (lf 738665109437841416) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 15033983168) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 7822338308443889827870) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 950349690858405902) (lf 13490512007) (lf 13490512007)) (node (lf 130307497500845) (lf 8781532962685419290638) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743109) (lf 1144013271062708240) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703019) (lf 1144009974406823980) (lf 3288703019) (lf 3288703019)) (node (lf 8191291231262545068174) (lf 122606552858660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905708339416) (lf 1062963872677888042) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10134659219) (lf 1116992773347000344) (lf 10134659219) (lf 10134659219)) (node (lf 3288719377) (lf 7600896326860307644468) (lf 3288719377) (lf 3288719377)) (node (lf 2023575) (lf 14965784632) (lf 2023575) (lf 2023575)) (lf 3244337)) (node (node (lf 10551960982613777399830) (lf 837769590141796380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1107986125593821334) (lf 1117009269645541454) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990891) (lf 129751499341832) (lf 1990891) (lf 1990891)) (lf 136352529252368))) (node (node (node (lf 13356032135) (lf 136353670520916) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 6641611585233067819048) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 129756533211150) (lf 128106595131529) (lf 128106595131529)) (node (lf 1076488969238724782) (lf 129753379242020) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 96217938927759) (lf 1144024266179149840) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577765) (lf 1008908582655574060) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 122606687076390) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 1071986466840494148) (lf 3227907) (lf 3227907))) (node (node (lf 117110136316053) (lf 1117005967486730264) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544912) (lf 7822257256844736544822) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 679963) (lf 16376389694) (lf 679963) (lf 679963)) (lf 3277119)) (node (node (lf 123705863905425) (lf 17047224348) (lf 123705863905425) (lf 123705863905425)) (node (lf 138001260109995) (lf 950352988990685192) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 6124958620587021942796) (lf 15906676933) (lf 15906676933)) (lf 94568939094044)))) (node (node (node (node (lf 1335429) (lf 107215269986344) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 1144006674932367390) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1432179320012849198) (lf 950340894631034892) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7047028777) (lf 1062940780920094732) (lf 7047028777) (lf 7047028777))) (node (node (lf 6198790635083801870468) (lf 6641539514444890226704) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 1144016571208253480) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495239061920104460) (lf 116009483894820) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905641320629) (lf 801730897383931940) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44533509398543) (lf 6420178589958019465240) (lf 44533509398543) (lf 44533509398543)) (node (lf 25841409253391) (lf 6862999539014284247086) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531272257522515988) (lf 1044951123436044330) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408153)) (node (node (lf 6715326495144419672198) (lf 927833887449874460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639475) (lf 136354475753530) (lf 3825639475) (lf 3825639475)) (node (lf 123160135106764) (lf 639585917635510280) (lf 123160135106764) (lf 123160135106764)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 954870335869190202) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 864791194616905758) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 1004410478438940684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 1062963870664622092) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 6862963493724590800912) (lf 13624500363) (lf 13624500363)) (node (lf 129204361732267) (lf 136354475606056) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898083468) (lf 130856044986478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130743) (lf 134151559118886) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 6862963498122637312024) (lf 88520417976457) (lf 88520417976457)) (node (lf 96218744414351) (lf 1144027566727348270) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827033) (lf 129756533489712) (lf 1827033) (lf 1827033)) (lf 3309861)) (node (node (lf 3959676955) (lf 139649519812636) (lf 3959676955) (lf 3959676955)) (node (lf 134152566636692) (lf 7600977402648716738632) (lf 134152566636692) (lf 134152566636692)) (node (lf 942181) (lf 747672308692598792) (lf 942181) (lf 942181)) (lf 3383707))) (node (node (node (lf 1105927) (lf 954873083104755784) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 1117009266424315934) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 950352989393338382) (lf 1646665) (lf 1646665)) (node (lf 130307833036972) (lf 129753110708244) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 918813498284261508) (lf 7527109330774125920272) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020251149) (lf 7527082324569524437036) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 129756533391396) (lf 1712209) (lf 1712209)) (node (lf 17114816699) (lf 1044931877552980016) (lf 17114816699) (lf 17114816699))) (node (node (lf 1220629) (lf 1008908581313396760) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 918839889180065844) (lf 97318524526761) (lf 97318524526761)) (node (lf 5973286937) (lf 127558314950712) (lf 5973286937) (lf 5973286937)) (lf 3424567)) (node (node (lf 88521357582479) (lf 136351656099868) (lf 88521357582479) (lf 88521357582479)) (node (lf 31339772715033) (lf 139653010849876) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 7674728314962298044424) (lf 1990819) (lf 1990819)) (lf 878296495538143256))) (node (node (node (lf 40133852274697) (lf 17047683267) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 7600842277067709333544) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 116009215361044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909417) (lf 129755526725700) (lf 909417) (lf 909417))) (node (node (lf 113810124955787) (lf 1008922874427899920) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693907620) (lf 139650863038508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724066449) (lf 1044951123167608870) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 954862087250813074) (lf 139654620971032) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439284441139) (lf 136352328237110) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810635) (lf 1071979320820219984) (lf 1810635) (lf 1810635)) (lf 3227973)) (node (node (lf 1008894837821472912) (lf 136353132675100) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 137451504222362) (lf 950357387037261832) (lf 137451504222362) (lf 137451504222362)) (node (lf 15369543845) (lf 7674485122781442850828) (lf 15369543845) (lf 15369543845)) (lf 102265520603164)))) (node (node (node (node (lf 1335431) (lf 123156846370860) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 864785697058684958) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581216) (lf 1004392886252634124) (lf 1581216) (lf 1581216)) (node (lf 128108608430249) (lf 765688906628022284) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399556) (lf 1144001176434622480) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560081976655523119240) (lf 139650863005736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 116009886548010) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641074869) (lf 134151424901156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10035389090457605750796) (lf 1144001176971493400) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61026049810447) (lf 864791195690647598) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 1071972721200316458) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3391773)) (node (node (lf 10330573011789929414664) (lf 139649251344412) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3557187605) (lf 139651400073288) (lf 3557187605) (lf 3557187605)) (node (lf 1827023) (lf 7231790284410349322248) (lf 1827023) (lf 1827023)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 139651064479802) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 7822257243650597011486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 129756533194764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 1062930885449515022) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 6641611572038928285712) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204361715851) (lf 6715398563727063498796) (lf 129204361715851) (lf 129204361715851)) (node (lf 100948774286038799349235726) (lf 950350791846445092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114783927) (lf 8781587019075087368230) (lf 17114783927) (lf 17114783927))) (node (node (lf 114909770817677) (lf 1144008873553002520) (lf 114909770817677) (lf 114909770817677)) (node (lf 792729753094504590) (lf 139653010538542) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728711) (lf 134154580000816) (lf 1728711) (lf 1728711)) (lf 3260711)) (node (node (lf 12550627475) (lf 954858784151683100) (lf 12550627475) (lf 12550627475)) (node (lf 34638441930791) (lf 1144030867007111240) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925349) (lf 1062940780651659272) (lf 1925349) (lf 1925349)) (lf 774708755769425936))) (node (node (node (lf 9597689991) (lf 954875284275494988) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 139654621020190) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 950357387439915022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449731119) (lf 1098968478964285460) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 927847086018904080) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3020201997) (lf 864791195556429868) (lf 3020201997) (lf 3020201997)) (node (lf 44535523123217) (lf 950352991003951142) (lf 44535523123217) (lf 44535523123217)) (node (lf 140204578889967) (lf 134156257722416) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 46732801187861) (lf 954868684320047128) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524493969) (lf 139650863104052) (lf 97318524493969) (lf 97318524493969)) (node (lf 14564368537) (lf 130856849883192) (lf 14564368537) (lf 14564368537)) (lf 3309881)) (node (node (lf 999886538786652302) (lf 954865381221548060) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1405154423445192728) (lf 1004379691844468744) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 7047258181) (lf 1062963870396186632) (lf 7047258181) (lf 7047258181)) (lf 900827138058944536))) (node (node (node (lf 79791760605869319544422404) (lf 7822104113566684741648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 7379508369780556333096) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 950356288330924052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 909361) (lf 747687702258040868) (lf 909361) (lf 909361))) (node (node (lf 113811198697607) (lf 139653010292752) (lf 113811198697607) (lf 113811198697607)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 1071972720931880998) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195149)) (node (node (lf 2080579607) (lf 927828389891653660) (lf 2080579607) (lf 2080579607)) (node (lf 102816619602099) (lf 136354475720758) (lf 102816619602099) (lf 102816619602099)) (node (lf 2056415) (lf 1071984268823871592) (lf 2056415) (lf 2056415)) (lf 3424585)) (node (node (lf 1008911880453030032) (lf 123159530078236) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 483381) (lf 122604673810440) (lf 483381) (lf 483381)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719)) (lf 112163272884252)))) (node (node (node (node (lf 1597579) (lf 878304193998700596) (lf 1597579) (lf 1597579)) (node (lf 125905424130181) (lf 6641611579735509680158) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 1004396184787566604) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 8781415867995595816972) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885804043) (lf 7379454313390888255504) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 1144024267789762600) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 14161281080) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117027414004367540) (lf 1062977066414964772) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 88520417992845) (lf 7379454317788934766616) (lf 88520417992845) (lf 88520417992845)) (node (lf 61027123585039) (lf 7822257252446690033710) (lf 61027123585039) (lf 61027123585039)) (node (lf 9003002017000365523092) (lf 116010288349232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408159)) (node (node (lf 88520954912905) (lf 837764092583575580) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557072917) (lf 954876383585796174) (lf 3557072917) (lf 3557072917)) (node (lf 123709622460577) (lf 936836692550746120) (lf 123709622460577) (lf 123709622460577)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 112163273834572) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196615) (lf 136352328040478) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 134154579705868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846250155) (lf 747675607630135310) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017446539126980612) (lf 1144009972527775760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 7527055302971760164908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 1004399484933111844) (lf 131405666967695) (lf 131405666967695)) (node (lf 1121531563521933528) (lf 1062946280491581482) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 114910844559497) (lf 6862999526919656341528) (lf 114910844559497) (lf 114910844559497)) (node (lf 1071952929991475342) (lf 1116992775226048564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2023647) (lf 122607492382770) (lf 2023647) (lf 2023647)) (lf 3260715)) (node (node (lf 1946329101) (lf 105565196288028) (lf 1946329101) (lf 1946329101)) (node (lf 135801968418983) (lf 1008922878454431820) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 7674647250169005228040) (lf 1925351) (lf 1925351)) (lf 107215269789712))) (node (node (node (lf 10134610055) (lf 136353267867726) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 6862963506918730334248) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 122605076463630) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 134150351159316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863553039) (lf 7527172381168909221904) (lf 43433863553039) (lf 43433863553039)) (node (lf 95119232770189) (lf 864793394579718188) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 950357389050527782) (lf 5436448785) (lf 5436448785)) (node (lf 140204243271902) (lf 129757942186040) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117108257235091) (lf 1117002668951797784) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 139653010587700) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 15839518782) (lf 16711885001) (lf 16711885001)) (lf 3309885)) (node (node (lf 106113677910161) (lf 109964048269340) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341803) (lf 950349690455752712) (lf 4228341803) (lf 4228341803)) (node (lf 16443580645) (lf 1071986462813962248) (lf 16443580645) (lf 16443580645)) (lf 139651064201240))) (node (node (node (lf 110511187370119) (lf 756683904920027152) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999369) (lf 6863008542915004121128) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 116008409350164) (lf 15772262603) (lf 15772262603)) (node (lf 1657385142991847472) (lf 765702100364902436) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7600842263877932630150) (lf 837753097467166744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026184060971) (lf 1117005968828907564) (lf 61026184060971) (lf 61026184060971)) (node (lf 696403) (lf 950357389318963242) (lf 696403) (lf 696403)) (lf 3408145)) (node (node (lf 10671562903) (lf 774711497837576220) (lf 10671562903) (lf 10671562903)) (node (lf 102816619585683) (lf 918839889582719034) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728667) (lf 130857723224174) (lf 1728667) (lf 1728667)) (lf 3457357)) (node (node (lf 417827) (lf 17047486492) (lf 417827) (lf 417827)) (node (lf 434221) (lf 1004417075240370184) (lf 434221) (lf 434221)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831)) (lf 17047248924))))))
set_option maxRecDepth 524288 in
private def p25420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130e7ba82011ec63dd42614f85850a19ec6ea4f83836e0fb27c0c7310f521d0c1a644c38016130a7bfc5e90c953d5e3d2875a9dd73bac16184771b7a375c1638f569efb0bdc0fd83b7046a08cc2fb80551bb20ccc6c84f33884210fe250843e8e9311dc6de82011e660b0c7758229008a0b546c447138f521d22376c6ed0e253dee2c084aa9e6b3cd43a44f339e66376a7bcc421087d3dde2fc86249e6b1ea43ac4f339e663cd47bac2e11bad3dce03082509ee31eac3a24f6f9bb2364405486689e8f17fc6ea4f358bda144c100822704520e9c1d180451b32370c6df8d89037e3cd479bc3dd1b993cd60ff84050eb21b8c3a48f47175d3cce2f68513040236e40fe8f331e6a089c11483a7074601146cc8dbf1b120f847ad4f359bae36e42f682011e6a0f6c1f08dbf07463cfc006822a9e6b0bac6c48f331b7207f42898f35074e3d6c6cc4f339b7211dc6de8f2305fa3ccc0308d909e6b0bac6c48db903fa17b42898201045600240248d991eb63cce6dc84771b7a080417b8f2305fe09443028dd89ddb080479945139dda144c0a58f368a27144c79a83db071a08047b74f2f8f521cc2289c38d040207f40ff8db91b7e3dc46e18f2f04320e6c6cc8ddb02963cfc34182b105660f9c1f285129e5f0e341008f2e9ee307f46dc838d0402375c2f482e1044d3cd61c68f350402375c2f4822b00923cda7b2c201009a17bc1154f359e6a3bb62268dbe8a231ba439a44c384023bb2226c38f1b85018e28885150a9211c421180630986180c2264f35871a080479a8d9900923bb46e18f351b320e341008f651ed73db47794f659ed636e479a8d990296012412b838d08ee0ec47b88f650e721b8c3a883d7032205aa31ac6330c6a161a7b2c4771eca36f27b8cdb91b7a0bec6e64f6b9e6a36640a5838d04023dac7b7cf3f1bb53dae10c83e707ca0ac41598f6b1edb1a0c6ed4f6b871a376c289c2011de6052c0248bfb17fe092c21285870a2605c2125c5d3004a092c2e980250d7206341e44f69840217b4341822d001a0e1a7b3c6830d393d967a08d8905d6375a7a0c09d05920a8223bc2011e8211dc1c68f2e9e931ccc798c7ab0e7511de6e684771e923cc27a1c28104020c8c7b282290b6a16dc7a14f4985023d247a0820103fa07fc6dc8dbf06463d9411485b50b6e093c1bb8f5c9ecb002400582510b7e0af27aec32305753d267a082011dd6089a798cddb08ee0a047a48d991e82370c10085ed0452089c0058045074636246df81bf028a0f741d983710e921b8c3ac8405059e375c6dc863706460af25d7c14506e11d961868baf1b7111de6e68ddb0bda3d04100847707b60f746df83a31e6111de1008f411b6637347ae8db9175e370c1db81fb08ee3d9419383251bb236442fb80550e9708ec39a86e90eca103a23bcdb31e82370c6e683b71bb617b40fd8f491b32080400580a9045208b46c88257051e0e8c02a8dd51b7e11dc0a2874a9ecb08047b1c2bd1ec318dc6eb4baf85ee0c6c18c8bae9ebf0af431e8dd89ebb3d046e18dcd1b660edc6ed85ed03f63d246cc8201061a0f7c7ad8d89008a08a41168257051e0e8c6ea8dbf0bea051411a874b8e960dc27adc1bf013a0b3c20282a11e9a1d627acc3d50e921ea43a84f579b723d5631b864a9ea70edc6e64f51884201342f7843a9e9f171c325470b884201342f7843c8dd71bac3854f4d8f521ce27a5c6370c993d267a082010092375c2f4822d074e376a3a5c7330f561d2a7a3c3b31b993d1609a8d9e9e870944257c013057912a6257856f09513d061738dd68e0f0f7c6e646fb8f321bea0adc031037e108404e81fd07c2051415387390dc61bd438380c102b61214284843e8edf1be43d2876e9e7f1a0c1c44f3d840201342f782289e771e943954f398c8202bc15f4f2f9e5e3cde6cc8f358736370a799c5ed1e631a0c1c4800d04593cbe0248eed845a3bae2f68dda975f36446ec80a911c318f415e46538b1215442d1464f8c9e16dc329471d8dfa040e3d7871c82030404009810291bf238427084db11bd23865d788df09a223825d7c4df09b22eba474ceed1dd5237e47484d511bd3cb602985f5046d3cae531860f15e53bb63378eec9e5302bc2c34f278d06177c34d4f25815218dc1604a458c0a18c433646298c5229123bcc7a30ef13c8e6d98dbd05f236e2314c60f1419189e31485b50c4d3c862ca85010aa2152278fc5950ab6169278ec59509ca11f42634f1b814a0b6c0664465866234a222ec46508ba1522694c63d0ccd349e6948d270a9130ae6158c2d0a911aee31f82bc8d0b15242c386850ba61b3435d4f1987e23c5e36986d10ba53c560c281d70366009223bc5f5047111c623b853108e13c4e21085150bd610fa489c2f701b6244a31dc63b0c72161a2b0c5610349244e48780df12253c462b081a69e1f1eb43c54f0d8a1a0704785c78d1e131e9c38c4f078ab216542738f030ade1682782c16703493c0e221859509ce131a780c6cf0db919ae2ca84ed0b161682334c63d05810fae2e085c70d12199c37043e98cd616fc33441a98c82161a0d0c1a90a6a06820d8c3eb0b0a0fa20c2c1850362075a77fc33504a93bf62ef86209df706d40e94ef992b22dbc1e68b549def05ec0e340a78146029c2c34ef583fa0c541ef82a29de7052c1c34ef183f20842777c043019d) (q (ReplayFast.packedGroup 6 0x37342168dc3040e11dc6d48bff07ce0e645358acb0e4e0ddc3d48ad70e620edc7d88db315762bbc2578dd90dc20c7c3038fd2895f181431e84af04a920466e6842d1b86081c23b8bff1f86296412b8f8d05323e6c53587270f521cc47cc8adf10220f7c6dc8fb11eba0ae455d8f910026002c054840b077a3c5450b4f999f86095c1038f9b14d61c9c3d487391b8611dc7c682991baa10b46d483551bae3e646dc83df1dea2ae46ec83130c0a36440308fbd1dfd3e6631b8f5c9f1b095c7e1842d1b86081c23b8da9051236cc1db87651f960f5252ccf8d1b9a10b46e1820708ee36a40fc8a5904b609d47e48db31baa36e47d68d910626027c7cd83df125e0a841e7873b0f561d8c2074a599b9a10b41038a591b723e6c1ef8a5e94b3081c6e68f991f8610b46e1820714b23ec439887a90e4e29aa52cca5905720aec3b280130b7e09446d94f8d9f8637341038f9b1f1a3f346dc8fcf1f9310b46e1820708ee36a412d82751b6637542ff8fc89f9b081c7cd8dc3085a11dc6d481f917f62ffc1ef8a5f04b609d46d98dd50bfe3eb46c88313013e0a8439d87ab0ec63f341d8840e9f9b081c129801500ce0194574838b0ac61a1c2a44f8d9f9a081c7cd8dc31b9a06447e1842d04ae0d5453587270e521ea43d587310e721d4c1e98f8d07620edc6dc8db307be3bd455c8dd9062618147e9cd911fa3018412a4fcd840e3e6c6e68fc3085a2b7c1ef8db91f9a095c7e7ca6b0e4e1ca43d487ab0e621d4c7c64fcd9b8610b41038f9b15be0f7c6dc84771b5229847e6825b057636cc2df8fc89f3711dc7cd8da89f9b11dc6d48a6115be096c1ef8db3064636e27a7c5b91e9d3f2e0fc87510eaa1ea43cf87310e5a08d411985ab0002084a7e4c3230572004c1284f8d83223f0c2168dc3040e3ec415c82bb0036171c7c6838a9f87370c23b8da9073a36646ed82071f853eee2f5869c9f6b18c41794fa9840e11dc6d481f91f76093c00a80610b8218141c58d911bb20f6c04f862d062e0aa27c6c3b107a510b61038fa91b6610b47d68dd500c20ca47a38fb51b720b0c6e184771b520e647c682551f7b0ec47e04f8d80c23d1c6e184771b520e6453587270f521ce47c64fbb9e8e370c23b8da9073229ac39387a90e72081c1288f8d8c0a3e327d6c3290bfe0a247b94f479b86081c23b8da904ae09d47a38250885b3ed46dc8d91085a0c4c6e6442d9f6a36e404f842c94d711dc6d481f914d510b616184771b5207e46e683df05421ce43d4842d1f753ea67da8db91f5a370a2d6c055061e07e42d682370b5616c41078fa91f7916b60fc87310e661ea43d587270e76083c2d68fbc9f5b11dc6d4825b058607e46e683b707323eb43d4872714d708346ed843f1bad299e5348a6706ee29aa7e3c3a51bb51d763cf875c9f8b17e43324fc382960e9479f4fc183f217641078fbf87aa1ca43d587529f7b027c18782a49f2b0edc7ca4fbb9b120ba46eb4fb98b12146a7dbc55f0c3e1b127dac2dd1bad3ece0fc825b063608d27d8c4771b520c8c6d98dcd04b63df27d2c0a91f493ebe3d4872704253eb639887391f293eae23b8da9059607e477a82a11bb2027c1968d909f533d343934fa788ee0b5c6d44fa5864a0af27d1cf2f0e4d3e8624b84a30b0d3e7e0a58f9d808605aa7ccc4771b520b5c7cc8d889f370b5c1658d891b723e666eb80a50c6e3e4a7cbc05504753e5618683df05460a842d8800304753e4e16d82be8d7b0bf404f86bc9f23081c2df85c704aa00541c54707813e1c1a7c6cdd91b9a3bd63168ef49e2706fc374470788ee36a438386bc88bb081c17b845d0026006c12a85c10715117617b82071e26095400a8061071636442e382fd08b93c4e17b85bf0c0a0b046ec82ff1b711dae23b8da9004e00e401b8dcf1b3214540a58170887f179423b8da9004e00e401b80331b9e36646c484210a2a10fa374c09b021602f2372c7390e620a8c15085b1000608da35ec1f9058a0a8222ec2c11b7110b604e84771b5237340fc842d07be0a82216c73d0dd21d342168db30e761b94399872708ee36a40198dcd08ee36a40fc845d1de216ac11a83b71b85117623b8da9089b096c6e1442d8ed61c9c23b8da9006637347898dd50bfe11346df845d071a1af47788f8d1bae376c6e782570d06177420f8625089e10b428486a29f1f177c3124f8d871a11dc6d48ddb1b860e746cc814b1f17012c28a81708d7b0e3423b8da90baa176c6ed8dcf0d061a8c28a8dc3073a366222ec5ff040611dc6d481f917f62ffc10a820d0baa176c12b8ddb1b9e188c31286bd08ba0ef40328252889b1c9c23b8da9006607e41f1844d042a16bc1b98f898766370a7c2c3911b853c4e39384771b5200cc2ec8ef104ea370a3a4c06704a51b260258f128d831b0429986c8898718c43254477898611dc6de8f850e913c8e0dc81b700493bae0fe83df1eb5144e027802489871d2412b8dc31b6637341db851308ee130c6dc81fd1e463bac11a86e38dc61cc27a9c00305491bde3d586f69dd711dc2d884c31e4636e40fe8eeb1ea61c1c1514f539b863d4c3a482570a261ce4371c6e30ea20f527a9cdc31ea636ca7c3c62d1bb13dd61978061057a16fc12a4f6382160d32261cdd70e92130c10e8f751ea9130e7ba84c30bc63d546eb44c389861d2423b8dbd1baa0a6c19886731bb1) (ReplayFast.packedGroup 6 0xc941dc8f971b21018e6e682a705ee06146d983eb01ae1c9c3d487390e62370c23b8da900c636f413681f9076e3df411a82331b7216c47a942a788ee06146d983eb01ae1c9c3d487390e62370c6d481f9054e36e47ca8dcc858b157c36142a7854e0f5c6c842a7830a36cc1538fc307d6035c39387a90e62370c23b8da900c636f4136820703f20c0c2d680551b7208dc2fb8dd90cd202941ea8d88830b373415383eb01ae1ca43d587450e4e1ea439c8dc308ee36a40318dbd04da081c0fc82c5076211741a681851b12042c6c883bf066a0cbc6ec8db90c5a027415243bf80c20e7414e824c830b0fac0c283bf1b72018c6de82a7058a0ec422e83eb01ae1c9c3d48739040e11dc6d481f907be3ea4150829d013e0e746c843eb80c636f423b82d11b51061603182c507620fac6dc842d1b220cd40c2442d854e035c39387a90e72018c6de845d0e0d0fae153820708590b16153820707d60bdc1628db9065e36441ea8d89085b10446eb43d59b8611dc6d480631b7a09b41ea44118c6e029417182be858b370c03182c51b790fae0318dbd077e36e46e182c588ee36a4162826d054e3f0c7df80d6877f370c0318dbd08ee36a413683bf07ae36441f580a51b120f56169810b01ae0f541a643eb854e081c7b082c087af0a9c1038f251bad0f567b88728877f0a9c0318dbd040e0c241838f6e854f370c23b8da900c636f413682071b9a0e6416880d70e521eac3a982a706020c241838db31bb23644302806107aa3bfa153c4771b52018c6de82a71b720b4406b87270f521cc46e183991b9a0f6c13683bf1b660a4c1db8f7d14cd0efe1538db9077e370c23b8da900c636f413682d101ae1ca43d587451b9a0d3408383db0e4e1ea43b0820717fe18141988465081e0ec412a8009002601840338d91098e042c23e80cf1b110efe23b8da900c636f41538db905a2035c39487ab0e8a370c6e6826d069a0e643a987270f521cc41f383e5040e2fec5ff8dd91bae19cc31b8dd50bba19243258fa1055636240858d91077e36cc1ce83d587620f521dfc3b70bee3eca1cec5ff1fa10a9e6e180631b7a37341ed84771b5209b410381f9058a0bec15380d70e4e1ca43d487ab0e721d843728745054236cc1a68099013e18140838d91066a018477f80fb0762070c20842a780c606166de86771bb1035e6e184771b52018c6de826d073229aa056c0ad0b0d018e40880631f4e362423b8da917f62ffc1658dd71b720f941f38fa11e8a018c7d38d89085a370c10384771b5207e405280d10732009c0238dd71b9e18dc2ed82bd06463ec46d9873104b63eba069c0d30016035a031cdc308ee36a41cc8811030a0ddc1d880631b9a10b46e1820708ee36a41538a5b06aa2ad43b28db305123f046ea42a7902206141bb83b107b637342168dc3040e11dc6d481f904b609d46d98dd51f5a364415382f7064636e404f840f05421d9c3cf873e854f370c23b8da904b636cc1038f47156a004c189831f1ebe36e20dec2f706463eac6dc418590220f6c21681bd04ae0614153838d14d60dfe2028f570e550a9e1bf899a830b018c0de836106aa20446e6842d1b86081c5ff82a71b120efc1bf8ac9115a2ad41db80b7081a36cc5678ad314261b3c0da839d070e006c0c28f7507dd0e7610385c10d0e0fac12a847d00c2019c263437f9b86081c23b837f1b510a9e1538063037a0d841aa825710220f6c6e6842d1b86081c23b8da903f23c6c0668db90026006c04c80a11b220c4c55b82a1076e1cf46d987a5051209543958dd50b8217641c3838d041d0a9e03181bd06c2095c40883db085a11dc6d481f9004e0e741c6820d0e561e943ad8405077e0a9c6c4439d801a081c7b68386854f009c0058dc308ee36a40fc8043008e034c6cc8dcf090a0e7420f85db041a1ca439787ab0f321d4c3b8842f02a60f620dec06310220f6c6e6842d0682370c1038bfd08ee2fe41eb8a5d076e36cc3ac838d14d61c9c39587a90f4a1ce43ad84051f8e36641d781bf037a36246cf81351132046c37e8dd70f5e17943ca856b054e0024129862f8b7e192a153c4771b5207e478d80cd1b72026431782a68eb3370c10384771b520dfc52d43d787b610b46e1820708ee36a45fd8bff04b609d46d98dd50bfe093c129832306b20024009801500ce01946dc83d70e721ea43ac8931070e16e434386250c46157c2a4493187b60e3420280cd1b120efe0df8fc71b31018e6e6842d1b86081c23b8da917f62ffc03183bf15ae29841e783b704ea24c46d98aed1baa158c2ff825300ce01942a486ab15dd1dae2b181a487af370c10384771b5207e412d82751b6637542ff8fad049e364417b809f05410efe408842d06ee2b2c1decdc308ee0e646d4406390220f6c6e6842d1b86081c23b8da903f2095c50b8db900c636cc1db87650dca1ea43938ad706ee0e6423b8da903f208343b58dda80c7095c50b8db910220f6c6e1820708ee36a40fc82891baa176403182f7047a0cac6ec862d05461cf43d2872b041e0e341bfc39d1ed63662031c4771b5237542ec8a171b7220446e6842d1b8607e45fd8bff14b20ec41bf8377077a0efc5658abb073a0c4c18a8d991bb636446ec876b00c6084439487ab0ea60f5c0c8816e94b337341038a5904aa18146ec8315157529666e680611b220c4c55d4a179022))) (q (ReplayFast.packedGroup 6 0xa82151c1fd054510ae20f842a841f07e4107421583f2085225bc591096d143e27f850e8a1713fc28541cd8b2607320e2c5930389072e2c981ca8977164425d44b58b2212d225cc5910971084e0fc8212841b07e410640078f4a001a3b6c7ab0ed91c263d587088e531eac394477d8f461dfa381c7a30e0514ae3d3852a8ad71eb42b547558f5a1df2379c7990de51b9e3cf87548ad71e5c2b5452b8f2614aa003c6e7000d3e562fa823983f608e27c8c17b038f164c0e34a5d8b2a29727a3c5631e8d0e0e1038382873b080c1ce4f8d840a3e927b9c2031ee50f5e10283d69e4b08147924f3f840e3cfa776c3a31dd93da61d18f6888cb181423246bb840a1aea780c5991e0119a61028668845b0804116422b840208aa21bc421086d10f6210843c8d17141434542278402089a114c20104510896100822484a7080c12942558406095215cc2050571169e2ca85a68b4b16542d245a38b2a168a2d0c5950b4109461018250849f080c127424d8406093228fc5010a3d146628085188a3b140428e4483884a120a21cc421087110ee210843a898f165c26345a98b2a16a2160c20505810aee10282ba857f081415f42bd840a0af2264c597099113162cb84c48997165c26544cd8b2e133236cc5990db11b762cc86dc8713081c1c4438b840e0e2a1c3c207070d0e1610383849de7081c77941d18b3607420e9c59b03a507562cd81d48dbf166436f4f6b8ab23daa208c20508213e261018fac9e73081479c4f4385b23d0a335c5590cd53e1e00580fc83af166c0eb4f85838a15a425b4f7d88fa12aa7bac03b011d3dc61188dae9edf04f404a4f6d8b2e110c2a446e5879e05e43724f6b8b2a162c27685a28e2f1c5c3be4f618bc618927afc18303493d760bf8a649eaf11f47a9c58b09ca129221fc59503ba10fa533c59302ee071a3bbc20114cd1da63d387768e371da438d4f478d5e1b1a6fdc0b71bf508ee2cd823a8a1b13fc2864f4582a61b9279bcaff09ce2bca78ac7770f4e1c02784c44108b13bfe3c086fc9df7158c3614ef784020eaa6edc6c70bfa15226ebc6ab0d85370e1d58dc307590eee390874f077537562ee85d2833305dc0cc4dcf916a02dc57d42a98b320aa26e6c4ff029e143a6e1c04904511ebe2c9840d1ded1c163b487048f031ebc3c04dbf807603323acc2050eb12b5e2ca81dd15ad36f62918521077536e605b84d3022d36ce29a85470d8536a607381f694c3153453047418f461d0228dc5010a351c460cb80b70e223c240e04d918b36062c0da81d69b1302dc0e043c38b2a0aa21e0c3c10a8e0f0a5ffc15302ee1b925fec5710ae60fb25fdc59515ad2fe625f810095af15742d2465b8cb62b3e35886b50ba51e163d1878494c701bc0cd4a6182a606623c5c78b14c51b6e2cd86cf14c21b6a28dc1670a351d2678b874895970ddc1d64ac98a0a161a3a4c3ed07de0e043a44abb8bfe189255bc6af0d8529ae037819694cf178c1134a658b363bea530c53f0a8e3bea52fc5011f711c963b4872494bb162c27885a28e9f1e9c3a74a5b8f4e1c4252cc6ad0d52174a50bc59903a6161436d499b8d9a1b2c2e946e18b321b3c370497f8a02163428d49318a02146a470c5dd0c95145e28085168707052c1c14097889a1c3a04ac0950012025a44cc5dd0c49204619583c88f53183436347958cb6197c2e9478d8d1e1a542e9478b92fe299432983fd14bd1dc636385df0d451d9e1bb81b08ecb0ddc1f647638ac6068a3b0c6a70d8d1b962a684ff0dc91d6631b82bc8e9b04240e0474b86ee0f123a4c2b50ba51cfe22184748e770d6420d47398c9e1cd605b8dfc8e63116c395c78b0e2f1eb43ba47078f4e1e32372c50f03321a1e3c587ad0e1d194e36786098d5617562cc86da8b5f060c0d1445d81ba0462226c7ad0e2d10fe0bf8efa885f1654329442d8d56103e34b83eb8aaa1b0a108c03904210f5e052833111c10efe30486070a910ef631e866485531b3c11dc6b70db5061610186090e91035e2e585bf00b60942031c4771b52035c6de82d1077a061406b8dbd1b9a0bdc0318dbf08ee36a46e183b304da29ac39387a90ec2103a105c0a5019906f62ef8622830b018c79b8dbe81af376c0de80d70baa375c0c282dd1ea906160de80d71b9a0bdc0318dbf08ee36a46dc83e3030a36441948db304760ee439e87a5041508ee6e680631b7e0f8c17b8faa841716bc2d581f90e6a1d3411a820b06e506166e680631b7e36e41f184771b5206f417b81f9013e0aa439e873b0f4a1eac6e187350ec606120decdcd05ee018c6df84771b5207e431585b1037a36cc1dc83bf1bb20c9c1968db91b22375c1f18055013e179411d87330f561cec15083d58586192a1dfc62b0c5a36e46eb82dd054f179432541bd86460cac7c38db881af37340318dbf01ae3e246e682f700c636fc23b8da903f206f46ec832706560cb46dc8db31b220f8c02a809f05521cf43d28735089a08ca0dec5b31b9a0bdc0318dbf08ee36a40fc85f71b660c8c1948db91b220f8c04f82a90e7a1e943a68f8506e5035e06b8dd6830b373417b80631b7e0ecc7d88db907c6103a06bc43f1b9a0bdc0318dbf08ee36a40fc83dd01ae0b2c6dc8325064636446d9805507721d2a06bc0631b7e11dc6d483951b9a0f7417b81f9042a1c9c3d487310e720a8c0de8db91b66) (q (ReplayFast.packedGroup 6 0x38e07180e500492ae60228ab8a0bf028407f465b8baa196c36e41df83be106282ec1b503a9416e25f84f8a0b300ec067505788f612e282ac2ab0361414e0db83869f87136c23d8fc2a08f162c823503982f6110420690389fc73f8c2d2904b8a6614d450b4fe38ae615c47f185d4a093156427985a89e8b05e47a2504789e2169a81cc0e1202f411c0e64e7d8852405a709c6cd0db1380679d86f88bfb17f45c84dff9bfe0b4416582d71c2537fe6ff8e01059e39f26ffc2c705aa37fa80ec147031d3cde0248f318bda08b25bdcb7b1b9e2c842048a229b9f10342038a3a8bfb102452a446980963de222fc46908be15222fdc5fd0bf61522572c4db0e612b7e24787170a1d2ae62f482eb045926a6214850c90070d6c1aa86ba90030fb435d81b08eb30b8c3ac47cf85560fba3e6c35b05e91ede15985d28ee33cc43a24173935211b20b7c173001a05ba285c50b0ee21edc58247b987020ddc35147b79606194c1fe8ae48ee32684285904915721edc49b87cf0f9a24d435b85d50d96156c3b847b79342142c8248ab903c607ac3db474d8ab62ada38dc177035615340a98fa70a1e1e243c881030e361d340e247b78f6e20044018a1d0802284c50d855b20791ede3dc87b707862c2c2ad8dce8f6f1edc1fe8ae88f7322cc45a86530f6f05dc0d5854d02a6156c35786c30d8e177c7d3850f0f121e44081871b038a412c0e081090baa1b7c3db87b920752ae655c8935126e156c81c4ab983c607ac2a6815315be287455c8a1a95bf15340a9817720a622cc56f866b15e601bc7d34adf916605dc0d5864f01a62be405b84df15be407479b8e2ea0a7156c82a8dcf0a9a054c55cc6530d562ae42874dcf82ee06ac2a6815320a6193c6e780d315f6407426f8adf160238bc2738af4a0ab22d432983fd115d2ae63c4810307fa285456a88af035605dc0e280dd1571414e2c5866b0b422bd426784e500de2c047f3c4411fcd414602280cca09f0d8420a504d868e0462824d049160d3dfe31b8f7ea0934124285418d8bfe0634128504b87fa2baa824d0490ca62c22824c3fd15cd411e7ed84baa08b15bc2d0504386fa174a4d5c0a5057926a60208f78934717b434d47e981c207123f3c07102311cae29884c48a1726844d588fd1352078c4b981eb1102142c4ce89ad0fd21f9c2ad86af0d861b1c2ef860d0e56268c309865d135d1cae2a6817709c201bc3958429134a162c2d084e515de269a285c9ad11fa153427f89730b2622042ad89af0d56194c4cf81af1fe61c7c787856b0d8e142c82289a309c201bc82150458cd6187c32789a501a61e2c24383cf1c4d410e2ad86ab0ca61b1c4cf860d1fe61cac39084290ed2269422c858b0882168427289a6a083186c36047718d6e40f43b88dd695c70d1c06d8118957340c47f98ab915c640fe33086dea07b1abc6eb86c70baa1b7c34a903b8bf2266a81cc7cf0f9a40de35590358baa1b7c6eb86c70d9a1b2c819c5f90bbe174a818c40d01b6072a817c99b0db140b60d7840b039140ae022822c8c3b185c30e85d2a0531794813c6310ba540961aa8414a0471b3c1f64ff181ba3fc425c50218c3e1b1a80fc0dd038919764cd85d48cb3197432c85d2a03b137c23d80dd2037071438f8755091d406601281b301de074280bc50b0e2e12427facff503893e1e0048f86a02b170434e50138bd610da808c0a10199403e0c181a6a01b110c262500b866634a20c0c07d03021daa804c6a90d15401e0238438a00b151c0d15003808e17ac21e5001887a179c25540f383ae03b607680f300493ffe35586d89ffb186c2e94ffb8bde3de2793c3a91e4e0eba7fcc547034d3fde0bf81a69feb14a425b4ff3881206bc7c84ff18ad207127f7c44309f13fb6318864c9e1b15447864feb80b60a527f4c58b1e3d1ce606987388e6310a4398850c9fcf05dc06e81971fcb296c2604fe38a8e074a577c44101ba2bbc2604fa79f4e143a577c76908b12bb62c084ac934326845764adf8a9e10a40a98fc30ad21e924d0c9a115de1aac1fe8fdd15bd3f860488fdf802a05aa7eec6cf0ba93f6e3c287229fb312740684fd7894a011c21e4fd5808603327e9c6b306f21a2a7e8c1b503ad1eae00d816a8e57116c395850a89831c843c187aa890718ec26084829f9f110c2634fcd82f20f340cd4fcb8bca1b120c3c18d030d3f262ad85a09f8f05dc0d581c49f8710a4286848b0e2f1df43c7445788ae1c5c2454fc1885239ba7dfc5eb08753ef623e84c48d4b195c25d469f8d4a16e434f4fb98ab616a27d9c63b0ccd3ec628f8faf9ea20eba7d6c6b70ba93eae2ac85a09f53178421d4fa78d0e065a7d2c23d07913e6e2c485510b413e6602685ef04593e5e1d08285078d3e4e1bb83c09e83155436085171262186c7a04f858a2e24c40b4843a9eb7150c3634f41809610ea796c58b0b41001e00386f89e1b16242d24f05807a010428c4eeb831a2ebe02e85488f5b10c428b4187830e009225ac4d1091612d43c0877a82b70e5c0ad47ab8b223e123d3c2751f8107f60fe8f5a8f4b13fc78647a385f63baa108c5db04211e7e1028f92895f0814257479983fe2eba3cbc26b1e591e4e0fe8f408eff155c78241c98b260722119c1fb04650dd60ff837486e707fc1b9437183fe0dc211bc1fb046d08d60fd8234854b07f415242a183fa) (ReplayFast.packedGroup 6 0x166c6448d0d18c20476050811c9a1b165c2ca849d026613e2630c67d1a1a31842d68cec991318c42cb85990c0a198a108cb7300060ce4161838d04220b8c61e8bd70e8e30d42ec820f0e4e3cbc6448c1b9a56306c198866c9a57165c2cd85f5046e013c02a8c0d01520ccc0824c898b2e16642cd82f7148a306c1818c0d01523222108cb73067208446bf82f721f1349e2cb859b1913015c0824c41825e32c2108c2c3071a08443938f2f1afe11962cb85990c7a0fa42328663066617cc63490ff19e9304667890ff18c908460fc8211041a083c01b85d91821307e31682a4823b047486c4c11991235d25b9c677000508ce02a831d0bed000e119800321ae0ba46af47cd98be0ca467342338006349204fc05b0049000e53785790aee166400183ef07da0aac1bb823318461f3458d85970b322cbc64e8d21076e3374867866d18aa34d487a84b1013d1f363e68d21076e3374867866d18aa0c7c69a47cd8b32166c51985970b32166c5b980e118aa327408f81008467166416e82db0466304454387cd16e130462cc859b081a34e2119c5991a4d000e19c8a6f071a000c60f82dd05b630443938f2f188234ac17b8323064a306c6068055046534ae2cc8d2b151e1f345c34d2b8b3234ac2cd8d39941e1f345204d2b8816349e53987cd165131062cc859b1b9e31045128c7988122c8a620c2db0646306c1db8c28983f000c61182e31a61027e09b8d2a80070ce453782c3071a165c2cc8c1f18460bbc67e83df18821c9c7978f4d1dea34d41f482f705460a842d88003013e08dc62a833519b931060fc853d0a7e15042978211041a349c01b8d3909421b2463c4c1f86720e348728c110e4e3d3460f4c2f8b3229ca60fc2c31dea307a608c1f905860844106820f005a00dc2ec90f719120ba46178bd71822439c6204c89980e32246c18d6b21cf145485f4c1f983e0ba468a50e5867229bc161838d0b2e166487490eb21ca34442ec820f0e4e3cbc1f4832d18a20bdc19590e719b143fe02a8236a1cb0b0c87f80d90b5a43e419590e505d2306a87fc5970b3643fc1798c6902420cb408050ff8b2e16641748c0d065a0fa287bcd7505d230d2878c121020143a619c90e921d730f41748d7ea1d30b0c1c685970b321d1c1f4832b065a3454872cc690b5a33d219cca6f182e43a4878833919aa33443a3c5f90b2e1664318866286731d1c65e85790aee16646638339197e0d3c1f783df151d0ce632a85970b360d0419e83390142018487280fc8e8f32f43a38cbf21f2335417f90fa8e8f1d1c87b85410a5e04d409881a721d51d1e65e85970b32166c3a3835f06b604041f48c4919aa43f618b8a0311351d1e65e82c30b2e16542cd8cbf05de43e466a862d05fe1d1c0808c49013e1dc408790a919911d1e17f862d0586165c2cd810701861dc41a68003013e1d1c6248511020a018465c85f78bee08da87dc5990b2a2cda87cc5970b320fa287bccbd0b2e166c0808c4921ea0c4c66350f58b2e16642cd90f3944a2cbc06e88bea1e329bc6668c1721e219ec65f50f185d23342877c6450ba543b605080fca1d716542cd81f1192143a65378c1705c63342873c0550bea08da336c5970b3219b2872c11f192119b631e86050cd9438e0548668a1c3165454950df834a07c2537c2170b3216545584a0b8b3616545054a038b2e166c50180dd14dd43764c483fd1511436e08788a4a1b3015c07e48a58b2a229286bc53d0a7e15042978c2aa1ab027c17e87718ee20d32869c6051ee54346019820ca19f165c2cd80a900c20412696cd2d1a9e34841388cc2a19b158c3634d2da19a34b413a8cbea19b09b413d8ccca197349467e83151a693a3e31b82dd1f191dc63b882a49cb70ccc15e4e539ca6396c1cf8e8e9ca70e5c1ca8e52a19315740f38a5ca18f15740f481a2a18b1a0c1c350838076047484150c389a213545d950c18c62192285fc4670bc2010421e4f0b8a1e3c2c6c44e7d8a9639f27e5c5dd1f9542f631b85e905c2193206ac2df008a035285dd0bb07960f3449350bb92860f3c53d50b9864e0af26dac351082936ae6da8e931cf2099c6d54db5a172096c1398db4a173371412e8eaaa16f003c00e80cc9d7b3af416382d11d053af674582cb1d793a0631e89aa9c0f0b3c1658e069c33386416b8e80a16b0ebc859c14b071542c685882cf05ae3a12858ce1d0596382a857c1210272131a856c00b003605b2855cec5059e38aa854c49d09f1429e0cf808ea14b00fc851c5e9045142861ad8414a13f076c0e9509d8662093a84dc0b7023542661af841493ab13942d048cf8bda089a442c885017602d44674885910a02e44ea5097a12a10244bd80b5112942564ed80b511a1287e2048407143d029e0538fd4a1270c9c848c63d0575423e03e8024a11b0a34112508b814e418c06650898bd2089a843c04302e103d636e86df0d6a266a077c0f501de0092842c0472107028406750818092013428c507f8b861724333507d8b6e199a83dc1b107da06e415e5079840e08140d8881c8acb1c8c3c287210b260374220852b0aca12da83bc6611e0141d62f2869ca0e715442c4906d8a2e41b44985071836a07ba837c9310a2e052c836c04b02d541ae2b8857307dd41a61df8254a0cf137c05b8e229c2f06fc70b50658b7e1882831c043008e1462830cacf0dbd)))) (q (q (ReplayFast.packedGroup 6 0x3d0c2f4860b0ba5325665c85770af2330c1f68ccd21f2000c31b82bd003e0df4102853d0a7e0d8c64a85e9051e174c7a1860a999b000c4d08bed0746360a661c003198532e60018cb91987084415d86371abd32e600183630d7a04ec09a89a10af215dc3b283ed18120e845f68637057a004c61c88e1053130e612a85b50c952fb65f68c389933165c2cd90f0992b000c61789a08eb302943ac4c9185963452321c6430ba51e5e64e82d1192107ee0fd87969913357c2088d070596331c640c045214531861638c6098f3029415c4c6d8bc63196022822897cb09cc12d8be498c3357c2088d0698ab30a416b8cc298830b546924c2f982a0b5c6484c238bfe093a60bcc2f18460b4460b4c2f85ae0b5465f4c1b835e299a608c5950b3607cc04381f0980f178c6034c098b2a15042cd852f21bd301e1488bf3807e08a2553c28b154d2fb616b8cd0914322846618bf304ee353a5ecc5bf0c99000e0018bd906a222922d6c2af055a09242d6825297c300c4789426f84de2f8465f827317d92f8613c826d17c109be6908cc304de2fca601c46b01252f6620a8bd88493170c124802497b3000c2bc85770f9e16644f383fd170d2dce2cc884c964b16642cd8b2505c70b8c5204b258b322dc2553c5ff151f016c12942fd8ed23c22108c5990b360bf410884f894df18141274a458df61d7a505c3171a0d19a612b8d5704ea09cc6bc86691811280e12b8c5b189209d41398c650cd22f6245cc8b9063a0c4462848b9989a0c5c66c4003800622921d2c53f0a820f2218ac0610499000e001841485fb16645c340038006165c2cc859b07d243ec452835f020231b463482dd18a20c5462f400380060e9417e83a509f11e4e59280dd11710e961d280030b2e16643c98d07062e0c3c6b18ce7148a357a3c9c2dd1abd0e9600185970b320e9418f831307d2346416e8d7e874b000c27c82fd86be43d2001c00305fa105427c43078b32166c5128c7916350bf61d2830705fa341a1d2cd25062633f2001c003074a1e4a3b2c5790aee1d92450c8a104fe09cc66648a1980609d45f0489b8bfe16c23c9cd2d1142226c690825b04e61e4a450cd2d04ae32fc661826104f232e43348be09137095c12c826d04de338c3348bf28f27095c6968cdd0cd22fb23b8c05b04a11d1e02d824c874b000c17082d9074a33d46988d5304ae09e413d8c0700b609442ff8d748cd3016c232c5ff04a10e9669882611aa5013e23280a91a4e0a4a001c8a5214229bc00185790aee013c1f68377052e19a40df8c81074a359a334ca6f0aee15e402783ed06ee0a5c1f783db00060b0c1c684050eb63cec8688cc705c2357a14bc5990b36283c539840d150d013e53782fb114a165c2cd804f052e4264080889b1406317a14bc2fb0b32166c14b8c5f141e165c06d80e12132228214bc5970b360404054835f0cd20a5c6b142fb8b3230bc505840b151d013e53788a50b2e16642cd804f06be04041f482fb185e0c261848c51063e3462184c315062631b217dc59b0b2e04046838c5f21fa358a027ca6f000602cc16185970b360bb4178877105f6341c0278747020e280c0808c5e809f165c2cc82ff05f2013c6b142fb8b2e166461782fb06020c2466c8a451a311dc62cb85991a4a33f4617830d2196291466e4747869a1d0c7a6853f0a5e341c04e87710f2618b41f08d631a7e1d1c1d083a319021b140df899494df36d445242339f4608ca151ca6f052f0a5c18482a2852f0a5c6924a6f98da358c1838d34914b16642ca8baa8d7b16542cd81f28b6309442d6c0190ba513e62cc8b2888cb0cbc867433980a617da171c409170d0a8e17b831f063631548678cdc852f0bdc185830518be433c6734211881629020fcc60504a104762cb859b024e0402031c3b70469013e5228ce680070ce453782c3071a165c2cc800306822dcc031802d041a1c9c3948f2f1e9a1d14027811d05ea30f43a38c3518360bdc1f4411d8586000c5b98063071a0ce4016820d0e4e3cbc394874514de3d3402782e3023a0bdc2cb859907d207e2107c053047107e6161800316e6018c1c68339005a08343938f2f0e521d145378f4d009e0b8c6bf411d869a165c2cd8107021a047408083331afd04762328c6c809f01ac1a081f905860bbc176811d041e16b41088747052e013c31887470b2e16642ca86630be630443cb867d19da127464a813709f1013e3a3806b0b2e14f42ca852f009e2294064811f024611d465490c3154d013e08381150b36165c05080fd009e18c42cc85950cc617cc11b8ced093a416a108ccf900a608dc2d88211054516b62cb859b0b5a028403080fd020e0d322d6cc8918da1af4108c3df1ac5083e2cb85991a321d1c688879719b2291419a8c51021a0d3208ec5970b360bdc08e80a1020a0404030811f192a0be464c406396e6000c1a0833914de0e3410882ef00c60bb208ec2f70b2e166408e8a45041e314417c8c4c841f0bf41818cd8823b346417e8c6c80c70b0c0318d1918123104161811d18da16b467c803b0b2e16541078d790cfa42a46b7420f80b60a2c049846b21b635ba08ec5970b360472031c5970b361d1c0318d111806083c08e8c64841f1d1c2d68c8919e1018e2ec820f0e4e3d346308be900c62f6435e83df17ed018e2cb85990b2a19f41f48063093a048c82d4c618b2e) (q (ReplayFast.packedGroup 6 0x181484e49d58b1627525fbc17f213d2fa631e90b881ab029406a4be5807e42325b9c55b1bad12be19884ae83eb15440fa4b6d83c63f8a597c3a71e6d2c9630186669647060c863424386ee087410d8242890707a478640ab8b0e02ac24144b588f612d2575c3af07521a0c34d4a0b80de4132501c5030846158c3558548917310842128f52914b15442c485168d1710942e484230b8613ac34584c691431084212858b09e2129244dc4210846170c2dd855909e611b4237808b0c451f0605d87c090371aac86647cd884217342dd85570a32145c0b3869c8f3f13c42534797884a17242e685030046007c0dd86bd8daa161a345c0eb0cca1312336c665099919a600885bb0c9b0a3411446398cae206a319ce071c3117f626e8e7c89f3166428184230d6e13e22a0c28f1b8514fe1478c6c8a7b155428c452f8ac6140c21186af09f3060c2a443d782fe1d8a1d2c3170ba50de60c583c886b70b7432642a3854620ca18bc86b10da194c41983fd0ff50c4e2af90208613063c2a443078ac6375a17dc28f0d810a8e329886c852f08b41ad822a852720fc214884484df216c429842910d10916052879e84870f0412182451e463c5c1f64241a182192431986d88423153c0a98fc283eb162428c413ba03a051c004816a825f18547fe411d8bf218e42e940798ab640da027c0a90c7a396a001c00301ae1052001c0d70006268408e8c17009e0a5c3cb812f04dd013e06b80031342047460b8079009e4382041c0470bce3cca03cc0d70006268408e8c17010632fc1658cfd00f234c2041c0d70006268408e8c1701060b1c65e807919a1020e00182d1134101e63b28410809f035c00189a1023a1e5c06b80031342047403c804f010630442a0852f0d7a069a041c5950b3607d43cb4079964a04ea027c04f05f60df41bd8079040e047406b85790aee0fbc05282b516e60094108808304820a4a108c0250ba6010c04183af0bbe0a72027c11d0006035c2bc857707de13e4740804f054501e608e80031342035c2bc857700f20a4c11f80610276084427c83ef07ae0a8a14bc11d0006268406b86bd0f2d04ee66382d11a49047609d8297023a3044604411d87420c1c00189a10af215dc29f854107e20bec1e28b25023a341a17dc0031342035c17d4307874e0e8409d821d0402000c4d080d7060e0c2415f86371b050c2629f85770d16150400f80a51b0618dc15d85d304820f1c5928c4118590c1e2bb83a10af20fb214bc0d70006268414b8cb507460bee2bc857707da14fc2a083c5164a3184692413b8006268406b813b04520114024803f18120a5e64e82d5182904ee2f485ed1b0504761678c2c81af047406b80030af215dc2cc8595114a0d5414b813b07de3224584413b9a8e0d5400185990b2a0c8c673813b15610a5e06b88a5023a000c14b835506b2165c2cc859b1a0e30b4167878b143a22d458080dd0f9a04ec6a3429786aa0d642cb85990b360c941918c5f19ce351c09d88a915560374507413b84d2096c1338d5b198e301c5fb411d914a035c1ac811d0af215dc09d876507de0c9419185970b3216542cd8a5511ee2f2c5bc80dd189a0edc62d413b86b2165c2cc85950b36295447b85fd17962de406e83a506520c8c628411d8af215dc2cc8595053e0fbc082c3df1721035e00185970af215dc2cc813b052e2bac1f78211060e0e9408280d706c20a041f48309023a43d41658c48823b165c2cc83e9061243d462840d780060a5c2bc857702760fbc1088307074a0414101853f0a820f141bc8aeb05f6047450183131a0632f41398c9104ea2fa468880d70bba226a189c5790aee0fbc189859907be2c8a08ec2970af215dc09d83ef05f6000c18383a50a7e15041e28aeb0a7a0e8c08e82290bd2360a08ec045007e047418b866904fe0b3c6144669859e2f5a18bc2cf186904765f48d1104fe340a082c5970b360474080836105f604147b98f890b6a08a445043078b32166c1838c951b9e102c5b641058b2e166c004800b02090a5e14b85970b36317c080812b19450a5e14b813b000643ec87c8a0b1a320c3c16782cb19f230f466a8d7f0502320214bc13b0006166456380d90a7e166429790f9052e0c5c45c8d030cd21b1c58546698bfe0a2429e82510f1632f402d827317d10a5e68c830f19f20a5c29e828919aa19a43c5453d8bfe0a042f182290012094214bc5970a7e166c29786c715fe038450d413b800615dc3368e8f0c6e43e415d907b057a1d941be80130016007c052853d0276331c62f8d63185a0b5c14b831d1872339a14bc599158d04ee001866d21f218dc15d857720f60df415e800b003e14f40528e8f15d604ec62482d7181904ee33690f9000618dc15e80a5057615dc83d837d0016007c29e8aeb052e0c7c09d4297987a0b5c66a413b95d6000c33690f90c6e0aec2bb907b06fa0af4005801f0a7a02940098765188a165c2cc90f5165e413c2588c2f052e093409d814118aa2f94664453d8bd214f45f6c28f045119b65f68d5f18d243ec18f83191afe19b467a4bed9abe2bac62280030b2e166c0548f8d0202041464c85b7209e00241148bec95d7000c2cc8ac7000616642cd8a1d00061664205840d15d61d9456e4c958b32166c1838dcf146531160018cb9192a3a0464c8ca31962311418f84f88a7b18dc102853d0a7e) (ReplayFast.packedGroup 6 0x432e033825091df01e44774e918a7614b40d24da98bba1b02062c0c501960092471c1d31b52075a451c6ab0dbd21de19785ff1ee5190e28185050af615f432145bf8b7e228c039806d11c516fe43b895c846715742d441858b7e1892032c18504a601942a442138466084a72ec4cd09ed0e5e1708c06872b0e5c1cf83951cb90e5e72b83971d21430e009800b011d4306009800b04a20ab411450b98bb2084a107c3b5041d421612d8212a1074214841846ea16b16140eb50a783c241227d5c4f31f55298e2a78a6288af19bc22b4fcf83d22fea3c0c781020606ac7e74c1589d630520acc14502b132468538c9109f911162228472a153007c00880d0a14f157c2ad84fca1473d9411585e308e5083e7978713041e16cc1ba42a185423d2411a4a1783b605fc3558a169b4308046d0822aa13f00fc2f1822aa13b02a415c41718a0e14040b850578d060e12692c3a71a4907ee2eb81fb1c1710ac3b687328a53415c70545238a4614a422c451b8aae146a031c26100c53b6631f82be9d2f3a5c74883991db13a5e1c783951d2d32a66538ca90b0d3e963578fa4a11b1adc2aa9034a11708c4190507b898a132422580faa0b71a8c29e869c817b00c40df80bc80ab015418182369d133a2474982651ce9415e16882d71c49382e74682d51c1536e631f82ba897311ec26980df09723bfc6dc4a0b829205aa2b5c5010a0a1a8a292c4e1141512ce29284b30ad530560748c1503c215bc2b984c70a8a074280dc47b09a6037405b81ab2035413e229842a8c83190415e49a393460eb2826c55b0b4a15c43044d0381a61cd2359c3c10b821acc6814c3983061abc61c50378c32184c4cd4fe58f02040c7f24fe381ba040c3c086df0caa3f8a00bc017003a03ea3d6c6930aaa1eb260ac1e1182926a62a589a88b5b080c2d642438402090a818c5012115056e167815a8acb135c2b250218d6e19727d3c54d1f4d3b6e76d84a6a03b187c23950158746401e34186a29eb714c47ad4b2d81ba036c596472581ba1c9425c5005993a0fb2800c6050ccd3ff62f686a295371ab436348a3914601bc54d4ffb8c261b1a7fcc5e50d453fd6453806f153932762838505070d2a4623e8c9c94db29b40708a90833701b40cd4ff18aaa25fa0cdc3cf03353fbe00c801f084603ec2634cb5808a32d27f5c40b16c5317e24080b09347268c1d44433840e317a07bc4330a3103c607880f69fcb03747f1cff10a5212ea7e9c0db1415138e23e84e320192b262e98f1715913f3e23d80dd1fe93efe20681ab1f213eee2998ff89f63054c2874fa9801e00840b54487890e13fa7bcc5e71ef13e8e0248170939710a44e54e4186a639027a9c37720a93cde11082ec9e6b098c19c4f33840e08140d84f2980c2094a789c5e70bca145a1ddc17b081a1ebc11883ba9deb010c0b647258f0e1c940e24edb8bce192a760c21705560bba736c5cb0c951a9622086a48d231a447e94e5b8c9e39b2727c0570049390615582ec9c3302dc21487a49c0f400425341a1810a058c0d04dcf8936401a6afc71d023107266af81c89b4316ec01242158bb2085247ec8fd042e23ea6c1d063019d35fe35b83c89afb13942d14d798aba168a218c431114935d628c8fbb126135be155906a996b0b7c65a44378bce10da49cc0db01ba24e262dc55918b5297e2a88a5e9ad7156422184e708dd359e37e81189ac711047f2417389ce110c2ac81730e7d1bc637b86f09abf1c7408b4d5b8cb21b6225bc59308f6037426984b7038a14942b5871e98b7139c2d046218bba1882575c3af0bca2baa268c4d101c2316a6abc4d101c207347ed8c5a9aa7022c23a4d4f808a328a6a3c5b5202934fe1cf8e9699bb16d466e46bd8b9a172421286bc9a73170c128466d8b86108c2e484250cd934d65bc840d166d34c61468cc89a5b0b74327492580ae03ea43bc92500e221da695c04d1ff5349e2db85bf0c453496024822a9a43012465c4d19a16a0eaa68ac0a101f534460a583889a1b09341278065077d341e2a88a5f1f7e07d2681c25100ca0f1267ec201040a0bb2644cc890b4933e62308fa899eb052c1f64cf18d9e0fba676c0db068e045a673c5e90455338e31b864899bb16fc3244cd986a2104a66ac5330a6a0f12223c447010211ca668c057011d331e6638e6c999b16dc2e3869a999317b41728c64998f393c0ca8da099873cd42024cbf8d6e1b7a174c2e90c9d31a63418c68997b18dc15d4cb98bd208b265ac0a501a132c615883ee994717b41154c9d8896133207bc0f70049325664a829c9933102c60d4c959fd60242648c4731fde11c2644c5331fb931a62f6869c98c316643678f2907dd154e49885531f61317e10083a898b7195c82b4c558012002c07d473f8ab2139c39f44b788f603740e28fdb096d314650e8b0101ba22d2626ce8d05963afa624cd730ce635f2622ce3d059639021efc3df1d8a0f8476d43df87be0f7476040c78846140c2a440c38186031c0124c4186561b6261ec533200930e61038203078d30d629c850507120f1a617c47508de30b62f08f7889ff13fc2b54c29875e0ea4341838a89d303ac2748fce982f1adc3588386982b13ac2d185310a6a131c2c181d08b63080c2d84ae58a962b92398c54b0e610d6e31b835a8493080c1244c11807a429a606c17b2061280e2cc8a029813))) (q (q (ReplayFast.packedGroup 6 0x24d42ac8af316da286c20a834115fe13544d38adb079e1e2c1b0835511661c4403786571acd269e29a85331f5a32fc1e486cd06564002409c13b06de10542d2858b135a193c57c8813116641241b08e7092e7162c7e74937816e378a497c1eb083524b62758232916b420479848af86de3e6c28585a6915b153c40ac06f15dd1dce6b38afe8e6315744ea413b93420dbc398813b03d23f3c241858b0ee62c1457d89af06de193c40988b520922bd48098fc09027041c681477386de117e0f4904c839306ac06d81c882770dbc09d904d06de156c09d85a50b163ee42678f0d135e24dc57d8b050a9a3ec43c7877d08be22d478580b70ad2123a22fc36f1e1a2c140a9854d0ab616942c58afb1f7241242758af51f862c0209dc7310a161a5c3b9813b135e1004569413b8a161a5c346869306de3e6c2c4850103c6156c2ca86ab0d8e04ec22f800f1f52341a22fc36f0a161a5c2ca81e30a0216247cd86930d1a156c35586c7027601e4011801102d6341a09dc6ab08be1184309905b1f5204ec0a39021002205aa3b9c36f0a163e6c26787310d2e078c0f5855b0cd627545088653102620543b98acd07ee2b823b9c36f0ab61aac363860d0a9e01bc3b98973134e05dc57748158ca622b41fb88ae9027194c49683f7125d1dce1b7855b0d561b1c30687731026205403c47738a9e3c243b98fe314260fd450a4a11935e24dc45a8a1d15a62bd4580854f00de05447f3473186de156c5b9874d0d8226bc56e860d0e62187c57a8a11126e05e42a78ae503d6078c28588b5143a16247a084e100de2bbc8724ae586de156c7dc8f0d0b4a2c142c5815315f62b94108806f160213ac45a4a1186de2dcc36087310c3e2bd40f48fcf09063ee42c58b05099e284457d473186de2dcc2ad86c30d5a1b04306874d15ba36cc3c58ae7160a2bc40f48fcf218e3ee40d3858b029e133c035846b15f61cc457a4af186de156c49b83cf0a1616942c58e5a95cf3e6c45285e108c218921f9c325213906a60d483f286df0dbc5844ad9a1660e2c1d7800d17d915062a083aa95a300f47f04ac58e3a1492440c1e51101025e04b8a6094df00bc56241c9868e02dc0e4436f86de2c1a40cc519102f1a5c0b543cb8032008c0c780c686df0dbc35583eb079629bc4d048118aaa1b1a32ec06f0882037c26b81191dfe12ea1b7c819102e1aac408865d0b6a170456886a30aaa1b1c30a85f90dc242341b74ad193421a5c1e58a6f8a16105a32ec819102e1aac53786950cb929be3298ad107ee2b9a50cceab04e23a8a1e5cb070d56433440b88191df6177c458436f8f162b64573871115a2415c1d8823107960dbc5378ea6926713bc25548b18d56228c81d85d49023204440c8817160e1aac678481191621adc65f8ac713422064583908d219e142c29a8811083522c640b881915b224cc0bc89a1160e194c3558ae71146433c81f86550abe155457e8af10a16412c20d8a1906b206bc2049009116129be2cc8a6f21b234320cdc1790335093e1278a6f0c0e1b7a873c07302a61cc2738c6271e5639c26b3c0dd1fca359a872c9d51601438619581f8841f05141075019812239a600980cc95770a2455d49efa03237f2481c2cb1cd1193601f864c90eb0654438c875017202ec438487590ea02d448148eb91d602d405c89eea0330b3c73448eb91d602ec445415d82ba39ae161864e83470b0c069415d858605740d0c0d31bf9057673482c91cd501f60bf81a1157a069c0d184f700fa057480c50df869e0bb2806c55909ce4114806452383d2105a0e5c4e115c6036c37e870102061da429181caa1b7110426b84baa1b315f47ff508b9a3e34741da8cda8a1b054c2864f8583d63c7a592c5890aa21a5c4528b251f092b7e2b48ade9e17054c2a68f0a9fe31a5c7f8505d8076024400980cea09f162c27284a6a06f054c0e04cf999f21b02119c1e704653c46196836894231b0477d860d1421021604281a48a371a5c28d4d5b83620fbc0db90c49a4b053c6c447158f021c52678c563219d039e073905c987b157c3558dd70d8e1a5434790371ab52c962f086be963b17b469281b120d60e8c3418f6520b52c5e2f68d2487070e841c14ac7840e080c1e04ac58bae413a561c1b519e12b062d98238957f1abc2b18f470d86177c8034abd811a3c4255ac3432115284661e8fbb029e01ac39849999e7218dc05682be9257081c10283f29157236c1a38b268edf0a4c41d40c18ede0302317c5b50c5d0ee658e8a2108122c5a186c3e3061a0ee458a463b8a9218ec592471195861c444958ac703d22682388cac30e2226823b0c6af081d1c460c88ac703d6078c28588ab142226647cd8177157a2b1455a8191158e142c7cd84cf1332078c50881ab02ee07ac455855b0a9e01bc3b084e50e222afa55ac99903222b1c285814f02a2297c34b8ab48ec322ac037854f02ee2b0480f8aef0aca18343b04abd957a139c2768ac120362afa563cac5209a2b1a0e8c1350242074272fc00d071534fe69f8e5ea1af0a3c3bb5017851e1892658c0251e4632c2804c44109ae037480b4f5da19a177c1834d7d89b23f920ecc1d91eb923ce0ee823291e3174c3118f170d1e0df480441d583c60752477c6af07891f162c58d7c8f8723c43e287c311de23ca867c6df1bae1754363865f0bbe266a3a5c6af0e95) (ReplayFast.packedGroup 6 0x284e1658d12942314042838ef492ab31fc0ca8bf4926f31dc0ca8bea841f083c37748e39c4a0b3c75f48b985a6333a450c5e50ad5226e2da85b70cc921be38e8ae290d3006400f80fa8393137c0e44015802a006c07d48678cca0ef47da47df9a7e0e6c1cc8e568e631cc40f643398c5a0c4419c8f490549044e014811300e90a1e14387de90a33b543378ed28c7306d48114527869218e2259c6cf0cb507ee29384b2805f00bc0fd450d8a9a143241bc6ab1eb92036283880c906b0b847bf48298c622382412c54d1f61202e212880a8cdb19b4063468b8d16031a29fc2e50a7d19061758c80815f02bc32047ad8b1a1eb240ac8b9018d092e563824a8d7b140c35e481183723182406c53b1869202e7f780c6900b1ab42ff90cc8fff16d42e086ad0c2a204435147fd82ee2052123c24707911fe629487e985ea04ea03bc19500ed1f7e02d90e08fa30cd4869426b9d2609ac73a40f78b1a03da3c0c7d10f023a2413082691d151f463e88a1904da09d475247d19cea39cc13d8e788f03096412f87808f930ccc87147c1869e3b023ddc0b50f811ed62ae81ec8c7302d408b448397ee15cc7e7423d8a2e0e9c28c4211836a3f742a388e281cf120c40b40c7818e039c108823d100a194c40640c78c72031c3f4884c818f18e41088653062e1ed40ba817b018e20923dac6390422194c18b87ff0ff21ed47c28fcf0f921f7c40b871b10d11ed621085c90b7616242c5885b0c92406c3e481eb209209bc737473583d6412231cc23d106e0c5c108823d1052039c22f87f10fa2255440b8571105e3e1438d87ba8547153438f8f0f1f61039e0738211062e0a8c5b687c9054616ec2e481e31e3e162c3248011003e033c5b687fd0e6a1ffa151c23d0c71039e108823d054608f40738639909a194c41440e783c216ec2e4855b14ba192411e87f90842170c5b688370cc641243da80e70c723b9a3fec85b16da20fa3f4c653042112ee08c867309751f863078f088f8f163429e421184221f1c3eec3170f9b108421285c90b7613c4450858b0fc2129a108c31704221f1c0f3889b10a2216421085c90b761f343248fc110cd1f2e0bb81ab0fd108463fc87c7062e1ff43ee88591092226c428821110a6219a3e3c84910d6006400f87c701fa2db443747c78ff208f441a87c710d624dc3e587dd0ffa07544058177035607143918785203621bc42c866b1e02214432a90da926f036406e880b03ab06d40ea47cb862e1fe449b880b0032007c07e8a1314221ff43e38011003e1f2c42c4a1383d2212249bc23d106a10fc43547cb819e1f2a429c1eb1e1908f611e83fd0ff91fde0f590468fc3032432547b583c2411c786826e8e4b07d459788a4847708ec0c590b48b2301bc2c8855f10751646210842300d601bc80e883a89ff42c409d423d862e1c9411e84ff1f9e162c22f885a89ff08f47e7857317ee165429787f90b2211ec3da845f0ffe06b427f871f101a3fcc41247cb81ba24da3dac48308be21a211ec23d0f6a0ff43f047b58e4a2db41fe87fe8e4b0ff43fa423d8ff208f43fb872507fa1f2a392c85308f6284c0bb81af0386156c2ca86ab12aa0f2c2b88cbf0b42195426787250f69284e0d784b70f91214e40b81c303d63e14824857112aa214c3ef49558ab616543558fad0795214e3ff88690422214a3fbc1af0faa12dc3df83db109a1aac2ea86df0ae2195440b8fab12aa211225bc177096d08f60d781c307b61fe400f80191426041c06e80fd0fee08f43ea817709b2407c39187850e0619ac50a423d8b16156c2ca85c90a06008c00f85c30b7619ac0dd86bd0d560f2c65f86c720fe18941aa90a1047a0afc19b4a1394261fde1fe87f69427156c2c58a1b14261efa50dc58b1e3e07ac3dac3fd0f69285641d844100de12ec33b8118942713c42d04a118b162fea40cc4210022008c2aa858d1032145a40bc4210022008c0fa88171149031e35780c693bf155434b851c8ef71a5c3bd485f8aae14623e6c5890f991fe63fc885e8ef7155c3bd40c78b2a156c06349038522427a430c5cd0b761a8c183482b9206399a3fcc7f910c20ff441548618ca621824d7c5d10b7617242e183a48aef15f42bb8548934f2e8c32b8b28915b05dc4564955896a277c4d38954896b110421484b4934f08441fe8b7c926b17b480a48b385b219323bec4e50b4d12363be848c915f3bdc6e148139dd63c14047478184b63b3a25ec4bd07d11dee0b3851c8ee7059c7f84567865a0d9a295c17720350dbe0c58fa4827704ec1b744c180de037457784c10c1a1b1c35385650a56159c80f471583561c546c447118a9e29aa1b7cb0b06de2682247c47b09a61e0405b877b091d0dbe388813b06de1dcc45981eb208e396a3b9c13b06de2db450d87110ee6162c7e788af126a139457f88130cd62bca409c0dd02ee13846b18a628ee7041c09d87110c9e2be44d680d3016e389a388c36f102607a42858f9b099e10540f5834116da04ec50d89ad116624d44d3871106aa1e2c1e7806d15b61adc65f903f0caa1dca4d3c17703560dbc06d81c50e461c0c2928ced15e602dc3358af8902710541b78b6d02763c345818a1b102614cc2ac855d1fba2bcc49a8ae9035e269c81f871108160734459904706c22be44d6878b1e56136c87341cd82ee036c56281cc934f04ec1b788130aba)) (q (ReplayFast.packedGroup 6 0xddc25782c905aa0562164c5050a0640ca150c5050a0e14e429d9091071607f619883c882b30a543c0878a821f07f4103810f05920a7c1a080b302b20f64128867b1909056615080b3087207f4103810f053e0d041d18159042e0bc412881bf1af614b429c86c504f6265221cc1fd040e043c14f83410166056417882510cf63532150c2c9053e0a82019c033006231c2020c5010a6e14b4020443784f63302020cf79086e010423a436d891235a2150c341016628620fec1fd071a31ec3d18d3c821f07f4150838d0f4634f41c687a3059202746a28d61021e1cf479d8239198a0e8c6b242a1813a0b24645810f0e7a3cec0fe8c7b071a31f411c8c71074632320fec29f0afe15f41b683e107e207f415082f98cee322a150c3e10afe02cc2be829f06da0fc40fe8c7d08660eb4164809d068210e42f985f90c0a3214639827b05f20ed4150443987220f66178813a83fb0b2404e829f068202cc1c681bf133e0bb410b898703fa0d0c05e8a4508090e46282850320510dd629c853b07890dce1328cca85ff088c09d4239806609b41064159859204ea087c2ff183d00ae2f680058d8e1a82000c005197610e447e8005197610e42d58c7519fe0e4400082571a020dcc21c838d00ee33ec0028cbb040206545f38a1b05060a446278cd71a1e0ed4371833480030e4412b810f18ea33fc0a28d0108720e340158cd7076a0f4c3a887531e5e1c4c384837502b216cc000823880570e4412b810f19fe31d46808439071a001465d828317ce00ac0ac86eb0eae0f621c8c00519760e441b9479987660f746618798821f0dcc0028cbb021e0e463208d12821f001465d8439042e31d42be857f07e233fc68083730a7614b409d83f907220ed466b8283050a2f9c0d28d0f09620654087894c872310e412b8d01071a3d643cc4373800a32ec467807719f610e429c853b1a020e441b9826119ae2a9c1e285ab8746346a1b9c9ad183a10e40028cbb0afe15f41b98c75037e346c1d18cff07e216ac4c34373800a32ec467803f06e50e460028cbb119e00fc2808507072201dc67d8d011a1e09ec4d68c1d0a7214b463a81bf0d8e26524d6c8cf00ee33ec60e82d50872001465d85390a5a085c1418291143a31d40df8a6307461b144d64a6399ae340429c853b19fe0f1c1da899c943b335c6808005197614e429d852d074e0e843628cff078e0ed456d4a15842e04ea467c439000a32ec46788fd874e346a467cbe700ee33ec6808279183a0b5421c8005197614ec2968c75034a06fc185c19511f90c16185830504c63e02414c261076a2a02092c12519a11bbe13c90dc8963140429b852d08e611d424d8d2a873b14042838fa2841f15fc2be83ee80ef001465d84b1073a2f9c0028cbb0afe15f429d852d1a362cbc63a80771992233c60e83a3037e33fc1f88d01034a06542d588fe80ef0e745f380051976346c5978c750056095c140828f19ae340468780530bea083c684845300ee1bbc797823907620ed47b48cfe841f014c0028cbb165e31d401585010e163e64227838d074601dc1078cfe8b570f74682439d800a32ec1ce84b185ce344a1cec005197619342f68d1a866b17d402a430b860a3cd2145c56d0a5a1682128c5f904a1080e2b6852d027204d42d1410f8a0220a2017c453005d00de0a085a0805b04d40fb40059a0208240028cd7040616ac2588cfb05a209b450a85ff005a1cb439486e70e8a00dc1a682f7021e313c1858d17143a094628285030bba409a087c5ff0a020e747b983b105160f4c5f38191032a31d464b8a1105da142a01bccfb021e313c0308037066a19dc68b410f820e042c086810f183a2f9c685803b00b60a2c60140378bfe094412a828b07622f9c1e981110322065401b8c1c805b12c467d826d05a216ac016820c942b12c467d82d10412285450ec2ef0275285650a8d0e94330bb409d4a15896233ec0028cd70406141428186731a2e346c30290288963001466b82030a0a140c2588d170c0a344c31885d30bca346a509c6310ccd12c632a800519ae15ec29b84b1099a3e2450944b1942a1954258800519ae15f429c852d0db228643b885ff1a1e1b1c13a8ab2943319542be85390db212c45f382731556195c5394a15800a335c1448a138cde343a258c4b106b20d442bf857d000a335c29d832903ae313c29b857b0656133468b85391882314416b8a13183a19d468582e9893a0ba2258c00519ae15fc2be853b0652075c62785370af60cac2668d170a7231045208ba3192e12c406e8d0b02822372414c44f08a611546848dcf1a1516ae1c684399a362284689439182da067c64b43718a02141c01e8a14845f15ec280856d1c0e10e201bca1118e9001612d822f0a0214e429d83c906e200143998729006e176c2ec8d091a26343c0418c1d21a20b0c32788290932345c33a8d0a806f001439987290a7214ec11783c906e24214016c027005a00dc5f38c7506e7286464b40058a7214ec11783c906e234141db825b0a020014389872706e63e5411c8d0f0b56421401c802d1a1242fc5f3437384b614040008053210a42e45f385db1a1e42fc6844371871a0e4464e8cfe800b34141db85390a7608bc1e4825b0afe15f4282850707320fbc1c58cff07ba0dc41b980051581286e01d85030a0e02847274a198a02141c50ac19f02d9) (ReplayFast.packedGroup 6 0x2f74652845109122eca185c1210256304a181c50702d90c062f1901685f3157c23742d38d3224c2151c6cb0d9a1e548304259943e0964513427da1762cfa138c7df1a223a5a136d0110012417a12cc40908162c3211ac565203d08360048fde83f7380405f415782ae05444ab415980161eaa073c15907fa08343678b4101ce28a45b68b4a81cf08d4367820d16821aac0ac8571035609b47e7855b1f0a039c49f88c3167605dc0fd840d04b22c3c5a4903f0546407c5a341fb8d9e15c47e7893f02ee16840d581fb168a406c0e48b47207e2c3a0fdca670e461c0c3c2871f02ee133c27689d516862d1c2a7806f201203740fd84bb0ff909b6367820d16950966367881f103a423459d85710d56155412c86cb081a228c3ca8b0e84b307f434986be846b1b3c5a6820d880205620ffc3f713a505660ff820d07ee08d2073cac70d961d3403c815901ce1a8a11ac6cf13b21fbc3f88078841b27040ff87ed0fd601e20ffc9c30d9e0fdc4ed415582aa27820a2c145156d07f62f085df0a2d074e2108a03033a14f20e6c40b039905fe20581c882b31aac2ad8b73028b177c363410f82fe07740e9410b85da02f66ff813a813f17a42f287de81373b6c327409989ca11f47eb8f7c80ab158c55b405186da35b2003c09b013e0d0405987e900aa0be41c68007013600cc04f8145041a1cb43ae805107b60c0a028c38d021e000402a8007013e026c0198145041a1c9c797872d0eba1ca43a280510c6e1cbc37d8f25058202640ac810b0179056602a867718d5014609d85050a0e0bdc1558f630cf619dc6358d77065e01440df8cf71ac217cc202823507ba0ec41c58d42828b026c02a867719a5027e04d810f00020b0c45c809f0bba3d5204fc09b00aa0b4c66986731995026e04f80550136312204fc0b301360b2400382d5013e321c1b681bf1ad20564148814482b33014748830b1aa1027e003809b05aa02cc2b6857b059212b404f41458a0226442148d6d08d6262a04fc295131a085c4d2409b821e00c641a8000800f043c00080310136018c003825904c2330204dc00704c23542018c00704c23544161800704c609641308257198242945f8400785aa001c6798031021e0004031c2e1027500c60038cb704da3382003c10f0002001c01885ff00a2018c1368d5080c717fc6678051840a141428180628063001c0188437199500c613682711a99001e087800103fa056412b800705aa08e410282ff218230142818507007e027a003c23904ae09e413e8d59037e0b5401880b3074634ec6a681ff028a21dc1648c591a92026c02886e9083e001a164c57b0a0215b4695870b08c212aa11cc2050a0a140c31b85e90ba507f62ff81fd04f209f46a641fd8bfe07f4600827b17e107f62ff85b504ae043c000803f04520b846b9827b1aa105660ac85ff190a09ec63e4159821e00040ac825703fa2f6c13c8c7c83fb08142818507007e016c01290c10bd2321a0acc2050a0a140c6388271190a17fc64380638c6e375202ac06300aa31f2031c159037e018c0878001040a0d0402780b30f920bd4128805500660b0c1ed82c903fa0c041c6840504721d6a180c25906e507f61c681fd196e0dfc10642c98c0a0e441d741fd84ae1f441804159837e07f41648063021e00041a080b3066a0bd40ac4335840a09441d783910c0a0c0665b827119dd0b2616a8063006601541c68c590dd21be411ccf3b21a233020fec05500c600cc16a810f000208140fe8259071a08343948745087231620fec2d5068202cc62386e90df214440fe8ccb04ca0cd20fec2510fd1018e02a8c7d021e00041a0850105aa06fc031804f13423164209810b1102142a031c2e11aa1015616a8055021e000431e82050a0a140c03186050662174c10e82230bda3024565909080c7015408780010c7a0814282850300c6174c10e82230bc608dc3c5406380aa043c000838d03fa0f6c0318c73095e06fc018875f0df61ba4625804f05c233ca031c1fd0bf2015409d8237021e0004102838d0a06141c170821704420ac4155802500c6015c11c8295837e321a11cc52d0a7606944c088fb06022552031c3db190e0c0c0df875f13021bec180806283fb043c00087c90bf217cc2da8055040a141428185070a7214ec1e4838b03fa085c84887950472337c67283b307ba2b5211cc5050a0e0e2c11c83b715b908e669e8c7f076a06fc4ce41fd8a7214ec1e48237021e00041c6878b05c2088411c8d5d0f1608142818507076e0c0453481fd055a144a11cc5050a0e14e429d83c90716337c67283b307ba29fa11bc26104f633ba0fec53b0afe075c28082370e661cdc79786f70dce1d0c03183b7069a261454183d30e36281a031cc7f17c2317202ac10f000218f410283410166141c0ac82c3075e0bd416483910be6181414a878100c630a40fe805480c70ea41c683db06ee018c11c8c71196e33140df83b71309018e393872d1e5e1d742578063060631fa031c30100c512be6398303837e101202ac341021e0004102863d075e0b240ac80b305ea0e443028781052a17cc1618033071a141c3e48c2907620c0c11c87270e5e3cbc37d84af00aa1ba40df8c72895f1e9c631430398e2311c65b81bf060626020fec5390a7607f221cc3031ec50a8629d83c882b3043c000863d040a0d041d483af0542))))) (q (q (q (ReplayFast.packedGroup 6 0x7344f4855918b6139c221900d0ade131c06c81c50e461c0c4fd8661136e3154571806b185d07360ef8979120a073420c89b6839b06bc0e64419825e104c0ef8979035e241425b89f313f216ac4fd4409925e11621afc9f309d63ee44fc41a18c9e06820efc12f0826077c3e180b706be159422c81e314ca14d420485a5083241ac69682db1bf910263e187390825077e2b2845906be078c532853503aa16a409681de86bf0d7c2b289690ca625aa1afc12f08260d7c3e180b70aca137c20484c5080a106a262cb310ca62cca204c12f08260d7c3e184df081202dc2b2845909f22edc2958bc909ce316c6b784c48b67139c2d4440581b610146764503881a0722262c12f0c9e034c7174409825e104c1af87c30aca116422784dd00de102428185b309ee41dc5e88f1f0ae215cc3e787388813113c2048653098a293a281c35f0f8601bc097841309ba113c05b8db50f8604bc32780d30a0638bc6c583551edd13e63298f01149e19842478bc688131024528435f8aca11640f5835f09f241245db44f988b207ac32990491769106e527865314a10d7e22c81eb0aca04bc2ec835f17a23ee426784eb1792294459984f91fb612ba1afc1eb08263f7420d853306be16a409d864f027202ec6fe45d988b207ac39d452b8a5629422d9cdfb20ba367a2d5c6ab207d159622c83fd105a20bc5c68079171514f60f5841684831aac7e58240835b06ac0d68a368a0704ec32780d30692389227ccb330f962f22260c5810b060fb225dc3fd171112e60738fac825f12e44b984bb10ca218c0978bce897712e44b98bcc897312ec22c858b1fd212e46448bd0897312ec22c90470f863fa43358bd116da12e222cc51308b112ee26084bb0a7a049c28144bb898213e429e858b0cd607ac0f187c31486140c3298fc9099e12ea281c66b1769130626084f90a7a049c4ea85331fba2f42260c4f90a7a078c281865314a214f42c585031f92133c2ad84f90ca607ac3e18bc9098225aa281c53d03c6293c4b4853d09f22f444fc81ab0a0514f627c8513979e194c5e644c182ee153c2c9844109811446270854f00de037428888ac89f311640f587c303c613e4335858b17a2049c7e484cf14a212ee4b58bb7179212ec2a7806f01ba1446337811889f311640f587c303c619ac25c8127018e13e409380c70d56156c28887db206914462c58fc9099e049c33580c703d61f0c288884f00f1144606386ab0ab61b1c30688ad10ba01e225ccb8b12d227e45da8a4f0a9e01bc262851116ea12e43908a5b07f2066c09d90a11559144635b8cbf207e19545e380dd023111662888b888233138422090db0f061e1c3b4870508b219ec08c451187fa27da285c695116108d60bd82348a0705dc0f587c30ca61b3c2ea866b0a661a9c5da89d50a9e08d45e3440988122cca27cc80900f22942262cbb508122cc225dc96b176e2f244568a508923158c61c84f9092112e65ba8ff3149d12be07086a48923158c81e821488ab2afc1e24439899a031a21bc2a50f82415432386452085032e0658f36855f191415782f0883f16d43dc86c088272efc2098a4717322db45e144139732104c4b18bc103d2107a209cbc11732104c3e181eb083f41345e1441393da104c5958b991b6a100c57b44139732215c42a80db08122f0c7e38bb10e461c0c200840316b62bdc8508aa100da2f045718c3d09b22ef2204c4e101b63f4c202c71d1f8d0fde71882d71d3d0bd612f8dae85db0bd41768f1319c50f762a780730fc10f6e41383fd0fe5055e0fa849b1f3505560ab815512010f5e1ff8b4107fa26fa1e9c2850bfe3ca21dcc423084a131406343b782760ec61d88e8d058e3a121d8c2d118990dfe1bf813a86f70dec7c143919c420b4470242138bb6084a010c00f004205b42194097835605dc04b903686ff238c16382d51c390dce26d842909210db645a8516869b1abc6d983c8865f18c47e2430b80360034066403d807a05aa181c5ed20550b36155813a854b197c35a86e0836701bc50440ff80ae040407f81b317ee430a0b9c3e9113605ca117c657097108ae0248d110b7208aa10ac6ab01ce17520fdca8b07fa264a097c81b106e22c2093c55b13a9048615e80af057606e42c341138772044c203840d1469044e7f58a2e817f04bc360407783ba0f5a020c5e905ce193424c807680671524185832f0256152409380410066012c0d38501060500ce280812d024e04842bd856d095600cc03bc2e70e163cf41478474806704ac2b68121025a15ec2558e8f00021214093810700ee3e2405f8033013a32ac64782cd03f6176413b8ef0817f00cc04e8bdf18020b3405f86f91e7608541c688a1181501de095812717ba00cc095856d024204b42bd84ab1d1e000404e8485020e0a941a6822f089e324c029812b025a041c6538c8f00ee0974089434d80663a3c000809d090a003c1288c9300a6329c64780771956097422a8113817e1bc408942a5890a01dc6498033013a02fc37a8f4d054a32ba020c32f025615240968121024e1404695834d001e0db45ee8c8f195a3a3c02080011f12094404e8c93195e097419c436d8a0234ac03bcc8f059a01dc7478cac869b1404617822e854b18b418882a4865f04ac0968549065e329a19ac5b517b10cbe2a4830b024204b42bd856d094e049c237812b0b46) (q (ReplayFast.packedGroup 6 0xf2440286fa875721a4336438187021aca158ca7b0c1e2d62125c2d91639088e3578555079108867998cb082d30e84382851c82c3031c075843881cb0ddc1e080e5003234e2072c76705660ac41bb869101ca0ea41d5816902c21a6412540e58ece0ac43b28f330442088c0c380e48eff0d2c3f344398b7610e232fc8cb0f5e22fa2abc2070402197a042c5570efe021484747e180e21f82427c5c30b9219941dc482f82ce10ca3b9c1670d2e1dec3b98fae905b081c77b4465880e1b8a20fc0611ee6119420f482787fa2e123f7c3fd16c51e6634c8169075d028e05187ee844b0114112439387261e623adc2db0eb5028609180a08d1b1aa43464481803a1202339c34b0ce506a636981a8903f1ab46ed4041808234aa3ffc7ff1a8d03b607c80c701d9093611883cf1e8a3abc34b812e83130c5412681891fa1149e07085268d2b1a5482043799d5239dc1398db0847708ec1bc45558a0215542a4423b997e1f4411d481d849e3aa23adc0a50eb51ea6563903c8e3b42443ae43cd879a27422b4c4cf1f3604ba246c78f0ad21232284c4f30465118645284610d810f8e284815307c5149e2578fdb205913663d484d6868f06ac06e901f0e3a149a02ec3470cae197202cc5511e0a024402c805d1e41065e2a68153032d117626c845c90270f3c5b7480984e629b23fec5b720c90b8e1718b708e2b140438a47f38cae12d23f8c1dd0aba3fda26ec8db172a13745cd47cf8f9e01b4038895e8f9f2394039887a8f0f3fd449345d98df22a7a2a2c5450bb10b861708f3c8ee3151c3b546078ee2181c02d84650f9e1e1a187c30f005d1fbe18581ba8fdb10cc3c645b1884610942d840a185d602847ec47eb8bca36a23f4c00d031d1f6e2358f6e8663181419883bc8f9f3d1c40282548f73002473447b7814a0b7c82847ab8ed6151c866436785860d9a086c10d21a91e9e02c8bae885700fc651405385860332014c0530051015e01f842b08d613ec049805715211e8e3268c070f2b17b43604781815e0fa41de804f0f011e4e2b88f7a8f1715c457643e382aa25021d9c3b307c62d8a3c3c6c70abe02523c1c5e31eed1d6e2288f010eb510e62e68425083610e23c0c603098d00d604e80348ebf0f444ac475d9e0236e436e475b9db21b7227fc2f309fd1c9e2fc83bc8d1b1a341f54343936626241a18886844b31b411282290d2a1b0215dc2c305750a76393829c8eaf25d439988828ea7191c29889d480eb011402684ac805300a403a437f8a6214cc305902e85e30bc41bf45f78ab61b1a02fc05f01f910e621184388bb718c416e8327197a0484367889b0c9503fe09f832d097e03fc1b44451864e18f43a840398bb600e412e805308a2382c2fb475185b626aa02bc0570ea510ae2358750818317a4173864c806b00d4060842a8ea704a404947518bf20a447b04745897e402a3a1c8d906962a4a1b5c2c306d51cf64d98347110d16ce2ac85b28e772f2c32b8b36836706cc4888071121906ce03681b28e731ce43c980db01c2235a39cc893147a037c51047378e66222407088828e67036c06e89b48e5f26f432b89f48e5b27c421489ea8e53157c55b46d5911a02e44f8463f8c7e1b520b5c16b141633d2260c4c11e7100ee01d90188e4f00ec64a47159e260efa389c2c30a5237fc7898f4a8df73c5c37d4709973613b45ca46b9816e2312123c6b9048d086610c813a81a7034c2c690308c4707f4311470592fe3d4237fcf0f084e143236dc1e10db51bee3db83ee8df301bc038892889a7134c38a46f7823e40420a2c6af028908ae1d0822a825b0e8c6344087865a04b45fc407d810e01f21c2cad90709135e26b88ac8d231b4434844818372120456446f59f321c92378cb2d1446037c52546eb8d3210c208dc06f09ae046a374c3e50b0d0d761ae813a8cb7108c212843885470a8c32d46e78362414c1f746e58a02204a0dac1b5125603ca2d8c4c7018d0efe31a864a810f021c7fb40e586ee1d9c1e08cd506ea0acc1df85b081c7039407180c304423902371c2311d511a1e5bc8ab104622cda04cc58b013119ce26f854b00e2183c214909b1e2a116a32fcdcd0751191e2728fbc8be7060c3a545498a9217661df90ca85fb0bf4380458f842e0aac86f45658b160bcc25684ab09da1c2a295c1b50f9d144e3618f8f0d8d13e62ee8aba88ab1abc0c18454898b152c70c44bb8c8e43ba042c163010912be26a84ae896f3f7478086b51a51120e2c584e51ef9117e53086870a190de635b8378876f3f742a38fd085df0bbc1db445982a61b9220dc661018e1e5220cc99b1ffd102632c810087bb13541ee40ab8b1e02aa1afc4f11e59043e56b8573021d079626b8b9e83bf0d1c11741c5825e2e920d6c4d11fb61f2a097c12f035a27ec0e2812f08be27da0d6c12f13f106861188eb2825f071409785230a2504be0e2812f09062f3450b8bce825f06840d6812f082607140ef87c3016e0ff451b8b1f09be0724676840d0dfe2d9c2268b891a4a2c8a0efc1c5039b079420b41a1897617640e281e9025e104c3e180b719b206820e2c1df08b207145b689fa838b077c0e289d703be27ec0ef865313f107160e681df12f206bc482817708b204bc20981c503d60d644db840b1aae0d7a0e6c409038b077c4bc87c3035e04bc2098905096e27cc0bb845909be) (ReplayFast.packedGroup 6 0x24643488c0d0cd61c8c48f8785095e248c093892680cf017c0fd8ab10ca62aba02fc41700be02ac0758db500ce078c0f4818901ca060c1fe8a3a8307019c0c1818d00da100438d812f0ec2062a0c6c3fd11a5039620b805f0156078c0758db500ce039452b855b0d5e1b1c0c684011459039607580ab1b6a105c02f81e900ce0624072855b0d5e1b1c0c68401118e01b40c5c41f1625039602f8417015607a40758db500ce062407288f8831306241fe8952831336d44b7855b0d5e1b1c0c684011289019e0f181e90552019c29a81890316071c0cc83fd11a106661fe84b883170ff44a841898d6e10d4363412590f61ecc03c40eb9b6a105c02f80ab01d604940c581e303d206640c48a57033623e20c5cdb503d206844b7412581d6105c055805f024a36d40f181e90b2a06bc0f181e90316066c0e3c3fd1471066e036819b079e0ff41dd418b83c6062a092c0ab1b6a105c0f181e90b2a04940d7c55b0d562dcc19086c6824b21ec4a38915082a093c092893a81d736d420b80ab03c6017c0758653034206240ccc8cb146601b420f8b1a8313105c02f80ab0342156c0f18595079e06640c48a2508022ffc097840f162506262ca855b03420f3c03681c703c607a40c481ae838f181c5f88d0c835f08c420a83411b5e025486184e30cd629341178a4883330f3c44b8199025e14046868765117d06862ad81e303d2165443e8917127a25240c4c41501b60494206831518ba3432092c23101b6103471f8c551d620494173837881d736d420b80ab03c607a402f80eb12de295c0c1c8f900da107c59c40eb882e017c05581e903c603ac6da85211fba3c0420a824f0a661ad40c1818b00da0624518819b883e2c620c4c3cf1b6a105c05581e303d2017c7a2812f0b1206243118daf1b963714125825f1b4d062e1e488bd119208c440e840d112906267cd8589012a138c231866b142634a411e905905e5060e48a893b128e103411881830342092c1bc4183812a138c335869281d703ac2008b6081d736d429086cf1fba3c0420a86b50d621b9c16e8d2909c603ac0c1806d080209f46e341838802250a075c87b079207e476e40ab8156105c07581ef030608ec0d7805e8157105c07581ef030602ac6da818a8307105c02f80eb03de02ac0c181af042a10b4097869907fa11644a741838ca636d40c4896d166e2de4200824d16bd02ae02f86b300be105c07581ef1b6a1054200886b17a602ac5ae40eb81d6105c0ed805f17a6066c0d780550be636d422a83ab0305066e6da819a835f0ff45c8419b81d6105c0ed8a5500be03ac0e48b7881d7017c0cd8653060e206c07583fd0ca620c4419850a8337105c0ed805f11ea066c15486b2833736d45bb8b3514a6036c7df840d0e461d0455a86551e021aca02fc417068a07a40e3890b035e156c0cd86af0d8e18340a28db503c62234036897d082a017c04a8abb1eee0f0411183d1138a0ddc4ee89bd13d6102c0e542239b8236bc6e4831b1379017e20b81af038e0d140cd8db503d2242c0f1897d111a01b432f855b028a1d34335805f13ba26f4205835080bf0b6c563897d1216223403683ab0ab61abc36385950702063478b86fb138a1a8c110857307a2088c3728c5b00be1cdc6c7435193ba26f44f88c1b01b6137c6af419b882e0d140f181e9038e10541a8819b11190d164ff81c7835e105c3558db5038e078c2ad86c7086a06bc35581c70ab61b1c5b9841703c607a42cc832187960c820e3c417035e071c248823b03dd071e0d786531b6a071c4ec824f120e26e44e683cf08c9071e6da81af082e20dc40d83070ac61aac10a860911461a3c2be86cd1eee17e43338f6d033a10cc1d241af835e28020cdc19b13a106be20b854913fa07a40f18db5068a3eb403389db121215c429a81750b42133c445806d137625ec20581af10de071a1a2c9fd1b6a0d1420b4549855236d44fe8345849e07a40f18909139e26ec4bd840d0689138e04a89251e0d12e6036841f164110d62ad81451f5a12e465f87a90b023ddc06388691e0503962008b6101ca1c6c097440f8d2e103c36086ad15cd107e0bb80db1f8e1c843918a5b0e06065c2b48ae287930f3c464418b8b36062c11186af079223bc20f8d90868b0f3c37142db8d5a157c7fd40ab83b6166c8388ac30d9e3f74799837b1e020edc15984b705b60b7416c85390d6a2b3c3a280ef0f3202ac21a84a883f31ebc3b3840d080223020c6c74b031a3e4a0cdc90b137a25f438283cf081a30343908a5b0e9e36f40cd40679f5a1b342c0857d197e1adc2cc8d7f0fa207e4302854900ce199c2cf84c686430854285842d004107261a288f7166e1a1c69a81c901b630345e287230e061d0419086550e76138c5dc877f89c21dfa3d7c401111d1d9e20088b68cdb22a4543866d14e51d96118840d1d511c363678f2307dd14863678220877728e40d5870d1f221c8452d89511642066c29083ba8e1b2dac2068b208e0b26f411889d08d670ff45c7469987fa2da2075c40107fa2d2a071c0eb018e038a1a2c345069622ea349c96510f6259c24789148cbf0d141a588828333054c2a681ab03321c34081865e8d23243448c891b0a062482336c5031549068620681a08aab100453e4221803e004c005801b044114768378f8320d9060e1c081831e66088c35786930af2))) (q (ReplayFast.packedGroup 6 0x6d21e4c01109750f0e00884368777004452c40bf802202fa079c01101e50a8e00882a280fb004403e43b9802212ca1d8c01111e1090e00882428757004456440c38022030a0c3c011030d0476008811c80f3004403c43a580223c8a1ccc0110c390e3e0088658870300443c6437980222b3a1b6c01113350d660088f1686a30044342434f80223c621a2c0110ba500960088024862f0c5c02f8333880604ea190c95f0c1e249a18bc73510a604bc0e6890b0a9a24bc1b0899706b20d040f589eb00e6183c3fb89f10e5a136c22d87750ed21d543d0848b0cfe11e432a872f09d61cac2d443158b7a39b2183ce9505e739ec1338dac84b70bcc6e3825b1b6d0bce139825d1d590b6e02f813b17a627f47ee83f9171d0aae296853b034d0a4e74f82cb1d9109be008870c849f3a7c1688ed28397017c0e5813a842f04ec27f8be90a5108563638ba883a7158c36241a58b1a1f1c83a851e83430fac77d816e82c30b9479e415185ca0a0463240fb802218bc32585cb0c621062068ce8705ae387a067c05f03f204ea063ce9b05ae38ba055c05f0c9d024605580910402081c4108e970b9e16f410a869c817b033c27f40ab8122212a049c205040233f405e409180be04ec1ff907900be172c10285bd040e192c1ef40238b6a41f200fc2d71d05006668c88af1cbe08a2008c011084217242e685d1003e170c2dd809100be192c1d2855110a6162439288151b0603ea008c0110032024c42c83170f9a008c5b6809081270c5c2e485bb109a216c02f864b1029004600c88490b7612142e486490b9a006434d80c700221094211801f00be04ec04982bd1d9a0b1c1678ed71c6a42bc06840938b7612142e48649062e174404981610d15024e02f84850b76004485481a101f5024600c88488047031c2e685d1084616ec3238f1d0836005a00cc0190fba0c5c00c80c70b9216ec275868b0b620ee432486ab1f723f7408f812b0f920bc200cc1a501261f540d287bf00321fd40a7842102a6054442289df1045006600c80110126024404781a50b9217342e885c30b76203c03680228123069404980c7002200640e980910abe187c05584e7108d074e0d285c90b9a17442e185bb0b22008e1d281a50126031c21080110046205c6b5816d1076365c270829309ca36620d2c093084200442e4801f0b76017c06681a5042e0af4427824f102e206432484fd05e20d9430f8c910cd2074a127c5bb00be00441278093004605b409781a5042e213c26783ab0b92007c15e80cd0276031c32582f10c9a09bc09381e30b66331c3ec87d710e239f2137c1a510d9093e2e4805f0b76192c0e9c05f03a5085e02f85c90b76085c32581d2842f017c00885bb0341074e008801f019a03ea0d2c01f00be194c06385ab0572004406685c90b76192c17880fb0d560d9414786c70ab60c5a0d0d0250451024e17980930342069402f8563018e17242e185bb0f8a107432885b301f61e8c1808fbb219906960d0805f0276100c3fd41a1834210043fa41a181260bcc2b184210b9217342e885c30b761efc3fa88230ef60e9406384210b9216ec3e2883f0c9202dc26f8e2f1c5a139c3b74093862a024c0f483168127024c0f940fb8276172400f84ff0a52068415e409385e6158c06385970a5e10942e48423003e170c2dd8019060e024c07d880b099a3c0c2ce866514061aac0e9819d219a144c4308649034a0c0410b82bd05e106960118fdd1851024e17983070b9216ec190859d0c92031c179832109ce158c0088023003e170c00c824f034213fc180809304de368436386c10a8e0e9c0d2426f802216ec1a786c1219a08b41d387708127004400c828d0125093e17982f106420c1c2e8824f087209bc155813b05b638943dd87f484df031c2cb8796849f031c2cb8023003e12fc451824f055606ec35e424f818e139c21080110276093c16d872504de3b42190c3070b9216ec2d883b906660cb432482f0860f031c2108425209d0bce2b180c70022007c06680cf00be0c1c17983158b9a07744d743078022007c2b180cf018e1f1418b42f393aa07ca16dc3490f7d093e0e4813a849b1274796424b97022df42148b7e8477091c3a442318b161df2111ca7504462622117ceb904ba3772111c3f51511082e71e82d71be107e673382d71bf9072e2948c7907610726294820b076105a61d18168838f3cf411e41af9f320db20d0c327064a196a0cdc5d911510666787844d206e121c286405fa132017a0c8c58b09550636729839907360e3c728418b8eae1ccc06f897683132b7c7854183945a251438d89c4802f005c434840881d7185454d40e58d521b0a055c423084211b2033c8cb112e103445f405fa14202ac02f841700ce07a40f180e501d61abc2ad86c71b6a10d42aa840f025e24a4507871b115103ae07280670156017c55983c307fa2a32072c06700be1f8c3f280e500f2265a072c05f132902ae02f841700ce078c07580e5015636d450788a9032229cc336841f0cd61762075c0e5082e019c0f185950156064402f8db5035e229c5388a0d150a107c2818ff50cd62a8a072c41700ce078c055805f130a25c443f8db51302036c60687230f0a1c0c292898b0cd6263426f84d115c6263c03584e70e7e3c1c6b58f9b18aa30b2055c05f082e019c0f481e311f621cc486891b1b6a) (q (ReplayFast.packedGroup 6 0xe4c7fc8d37083e1cf44df852b03fd107e2008b528727017c280852d142a2ea4309841f126a1d0c63b8d1d1842347c69181bf07250c3e10085070a760314187807f0ac2017c16f82e505d615fc2be85010a0e421c1d08a150c1f0fc469784599aa21bbc602430f85d6017c17484ed09de07dc656403583ee32942808507007e015c0b68cab18de175c187803505d632b201acca5090a15ec2b684ad1826018c00081bf00690c3e01c810885d315ec29b856d0a5a1294253846f08da121c17542d1825e255a10fc21f043615ac65942a7851e1b1a084c5010a6e14b460982cf05aa32b40008c9b0bd201044598e8f17ba310c08482a7051e0daa153cbdd194a14dc2968cab08e6114c46a40398a02068c2428039008a1edc65684590002020c2f48c43194a0b1c64d853f018205446558bdd061e324a01ccc8f195a1bdc00082d11936068c24e8501010612142bf857d0af615b43ac80a5064e0bdc191860f17ba32a46528c8f195e00e464941058a5a15b417485a10a72041431b82a70d860b6a082c5390afa17542bf800107de0b2c0828cc485af040434886b3059e0b5c71d471d859e3962372c3270779034606882cf059638320b3c16710bd0ac63728ef51eea0ebc23882b08dcb0e3474b8f9f0fbd037e00f80df04ea0b2c37240df8e3a0b3c06f827f1b0d1c76372827f1b49026e30e8631142611f404d43a5874a161a38bce9905ae38aa38ac2b907ee09d413f8dac8e270424033408f8f4e023a352cd5104d233ca2e3c2bf0b6e171c00c45218a42161a334c53b0a6e141c33442f38cbe0bcc04a846b052609a435242f38cbe096c179470d9d8e0b2c74d47059c5e0b3c76346fb9056017a37bc2cb191d1bd62f4804904511bc676482cf1c611aa60f581a2803f007c16786a88dcb39fc16b8e148dc7068c73586cc8dc33b2c1658ea08d9b38cc16b8ea08d7b30dc16b8cce8d771654280858901591ace6f482cb1bc91aa61658e088bb33464073451f8bb2188c2ea86470a72204215cce2705ae3a5206fce150596380a056c0af0a3e02b415c401f803e386a06dc0db01be28aa352c2751cf51a7676282cb1d31096616182591452103459d430784b60c1a1b9c9a90e2e0dca161c2c300be2c42161c2c3136101662c48058883f0a4420f4271871a09c20c5c1070315135626a87e0838f071c0d745578aae024234cc4d50d491a26260805e844b089402f463f8d1218fa11dc2050475028602280a0804300840484693905e0242148c82d0121081e10386830689015e14880568a8320b42a046918de223b444a80e111791a2e0008687858e34ba342c82713c919fe54a881312b107960f28b928cdb244c49c890e8cd301a4012414b8fbe3a5c0b7814b20e5197e76182cb1d2918fe1f3863e8cb702bc323907a8cb316843da85a68c9f193c5aa44cb8996132429890448ca32f545eb8586847717e411d464f8ebe2a52326c19f03ed018603090688c970de437046498bd20f52322c64513c50cce20183328c8f18f415e464587fa2e0a317c5e9098512a625484a70bd211fc1ea433387f6274a161c2c30665033616180cc842f0b0c10b401985860062261c2c3098503ee16180fa862b0b0c18a41c78586071a0d7c2c3035d072616181c88277415409d40c5818a04ea110c2210275017e02f813a80770b0c01d462385861c7230ec2c30c5d183e1618dbe8c130b0c38a460785861e022f9c2c30f451766161875c8ba70b0c85b45d185861ee22e7c2c317e517361618c6481470b0c05144c1858613022e4c2c31e9d089616182248b870b0c7ea40d38586034a2ddc2c30de9163e2c7813a8acb159409d43c9879204ea1dfc2c3077d14ae295813a81c7038c09d42af855e04ea065c0cb02750f0e1e1813a866b0b0c19a40a78586029a2d8c2c30e490c0e16183028b5b0b0c828412185860482185c2c3061516ae16189988b370b0c4704597858631e21f9c2c307e51646433813a8b1b0b0c37b409b8586026a136c2c304d915a616187768acf0b0c7f64555858619322a4c2c31f3115061618540870b0b0c1c245358586159a297c2c321ad14a6161902a8a430b0c76c451f858636e2285c2c3213902be16180ae89c70b0c79842a785860a9a268c2c3100112fe720813a897735bc09d44b98f8204ea259cf53027512be1618cb889230b0c690448b858632f2061c0c30275121e1618c0689030b0c63644798b5a04ea232c2c31d01116e1619092809f0b0c02744598586404222ac2c317c91136161908888730b0c597443785863e3221ac2c31e7910ce1618f38885b0b0c776442585863da2211c2c30d751086322813a85d70bac09d42e785ce04ea116c2c304590b7e16f813a85cb0b9409d42d985b204ea16ec2dd02750ace159813a855b0ab409d42278586089a114c2c304510d8e161836286cb0b0c1b242b985860ae21a9c35302750afe16182be857b0b0c15e41659f363c344528a5f03da059467c42ed8e260bb409d40c9819204ea1c8c391217a38aa066c7b9019a0e9405283ee883f0eec362441d87f625421fcc05f02762e3c1fc89fc88331f3c3c3440f9bee37d46c2802f1bf1102676b82d51c6908ee31e83448023004411d40f1802203c2062c011018903be00880ee810b004404243eb80221fb21bfc01106fd03d600880f48797004424041b58022) (ReplayFast.packedGroup 6 0x2ea43f886d9019600042bf857d07da0b8c69182d50721035603d8049006a080429b852d01aa05543458cb5014a086409181330cd211cc142848082ab00d429b852d0a7e11cc23681330345035603d85370a5a1bd406a828f018211ca06ac07b006a14dc29680d508e611b41b88133196a057206ac07b0dea00ac1d08035040215fc2be85370a7214ec29684871f2e0944142846f217a028400083f106760b1c68e8d3319b6422c62983e1063a2c5203dc02b0afe15f429b853b0a5a05542f683a300f60a542398561037e088c06a853f0b9a00041f88d1f1a3a187c49b83e112a1088e0df807b006a088c0658001217a34ba111c1bf02aa0a54296853708de11cc2f68035051e088c1b581411826083c65642238a5a14dc14a846f0afe00ac0df8155074600d42be80ab04460fb461b83fb11090ab61678c36844702ac0a08cac837f00ac50a805f02aa14ec14a856100f60e8c2bf857d037e0354664800107e2347c68e893707c2252a0dfc07b037e0b640318d2e837f15fc01581550a760a542b0807b074615f400083f1037e0b9c11141bf9a3e31dc68e8c21126e0f840df88fe852b01ec0158155074615fc2be82ad018231dc68e82e900c60bac00083f118420f840df829485d300ac0aa83a300f60ab40608d1d0bda00d4100857f0a6e14e429d85cf090e0a0c66d83c72116159c699860b04720d3c00080cb07c20c4450d833b16290ab603d81550bda0ab42aa8d2e855b01ec156800105b234ba156c02b02aa01ec50a83a304463324697429580be274a111c57f0afa0a7c1f8805f01fe35041f089d280f7055410085070682088c14a8001055a0ba4343807b005600041d1830307c23502181c02b00020d043438a1500be15f42bf83a307e22a241a588cc85d30b1c17542ad8afa15fc015815507460a541f880010446001c1a08035184a0bc406583e101562854544837502790a56111802b000e05542f680350a6e14e406a8c370472018c1cb85cf050609ee2b3860a844700ac00380350446035485e8c36844715f42bf802b02aa0e8c1f880010a761584003857b0ada0b1c50a8223184a309c607865107c209e40ca891c844700ac0aa857d0afe0e8c1f88001058e0bac50a82c700be11620aac22302aa03540008d37058e0bac6c0422382aa00d429b852d0a7e0b9423981310345086610085070a6e14b4237846d090e01ea06ac03501a907ee305864280f701ec06141558a5a14dc0fd84730bc600ac01a81551a6e30fc6c0820f86b60b9c167800083f700ac6c080c11a6e05560038c3e827b001c613827b04c230cc5538c1881ff0a5461b402b83f603fc0aa803f0056138c2578408825315fc2bd850700f604a405880248057055448185050a0214e4296802b03f60e7402f8155120600fc01a85010a7214b409e8ce7011a022c36281c5041e26fc5a783e30d72303a09ec1fb01fe0e7469b805f02aa00fc100850705e204f4046808900fe00941568343191a06fc61f413d81fe07ec1788d3700be14dc2968155120611b401f82010a0e14e4656813d0d7e08642238025055a22aa0aac22300be0552111c52d0a6e11cc2f180ff03f600d428285010ad2032c30f80010d4242f420441558a5a14dc23985e30ad60e740aa89bf041f32341cd8d5882ab36041ce853b0ac214b429b847300c600041078155050a187c4068ef91ab1055628285010a0e0e24111815512822d445a0815307c231ea0aac50107ea05544a583d118f903fe28085071f4614dc29680ff08e6178c297828f1d22017c28285010a7214b435186c30433193c6ac40ff8a6e14b401f890301821154146846d00be04fc07f8cd1195a15fc29d81d703d903fe01f828d018210ac0fd857f08aa0b6429b852d120611b4100857b0a0e01fc01280b101fe23a20fdcab9008a14dc29681fb08e6428c2f1861f0a0214143508d8083f72ae401a85370a5a240c2368133034607ec10c856b1b0107ee55c8d4f1b0100d601a81fb05d22ae41818d8085d307ec01a857b0a6e15b429684ad095e00fc239852f069107ee01a82e909da13bc2bd85370ada14b40fd830f095a0f1423980c106910f16100857d0a0214e429d848704a20d24147836b106a04bc36c8001059e19246078d2713fe1dac0a9896c8693032c018430f806a0ba4277849d061e12041478348861f0ba424e803509de14dc2968473061e0d263db868a861f34c46c041ff8eb62f4a0fdc03505d213b4277857f0afa140428385370a7214ec2968049074205b40ff83f1061e174424e868b0a7e11cc04685550b6a0f1412981fb0d4a35ca187c1ff00020e8401a84390af614dc2b6852d095a032c2f480c10a8211ca0ffc507009214040b6803505d213bc2bd85370ada14b43db84ad0dea08e4046861708e5069e29c853b078e309c6108c2518320ed41a488c881970b3c1638c2080af1b145d440358af615b418784ad0a02141401a8ff903fe32ca01ac1ff0af615b418784ad05ce080428283c900c6017c17484ed09de113c29b853b0a5a032c02b8ba90ec6184c01a847280af140428385390a7614b40b683a7034e015c0e9c1d317510e4e13d90dc83ff15ec2b6830f095a080428283c900be0ba427684ef0a6e14b40ff864d08e6184c5d441ff85d213bc02f84ed03e615ec2b6830f095a0b9c1008505079210842f4857d0a02)))) (q (q (ReplayFast.packedGroup 6 0x2dec280850703b605b203fc57f0a0e14ec1b380f305c501ee29b85390a7614b41678c2a809b15fc2bd804c80c70a0414782e70a6e14e411c845b0c15015e1738491074215fc2be883507e101360588668805700ac28089351b0100ae6a08d510a02001c3858d690af615b401584ad0a7214ec02680011e860f1c67983b500ae03fc4e589c880af010416c404d9a821404003870b1ad215ec2b684ad0afe15f414f82ad07c20fc402f824a806b0a3c3c1402b80560b9401a80418872360201ac035000214fc28080070e1601047488d691aa2321c6a08d73180a114c0ca83e1129901061728d31075a115201ac2e5008a08047a180a5048a0fcc2db85550cd100ae2bf857d07d9009622682e6800f00ac02685011a5614e42968025086a017c020849900ae119c0038b170d8a1404283816d0ada067c06a40078056015c23385011a56080401284350a0a01041e4804d05c2020c01a8f6500be17bc29c852d00f6181403180010afe15f41f8810d000e309c1c98c3280f700ac0128f65006a14040208083086a15fc02b82e10002017c2be85390a7601ec1f883c702ba04f486e407b8a7214040158d2b004a10d402b84671eca017c29680638746032a02bc0250056010417080010a0234ac10084350a0a0f2424c8083006a3d9402f85370a7614b423a82510bfe184c04e80570ac2268c33f83770d09015e29c853b07420f1c0884041804a00d4015843500be01342808d2b0afe15f42bd85070ada010424d80c900ae42fc031807b02da07dc6548c6f17ba326c64f8115032a09e4439407b8056140402b90bf004a10d402082df006a3d9402f857f0afa3a441d0860e80c700ac280866b1a55015e0158025086a01042808d2b0402141c06280c900be12c403f8cad0cd607da020c02b004a10d402f85011a5615ec29c856d0a5a24cc16484ab08c613b40208b1700ad0106012802b086a017c29d8561025100d6015843500be01342808d2b0bde08042bf857b0a0e14dc2b6852d0082058408482d912660b242318369006a0cac194864318be092201ac57f006a0cb462f8668806b14dc29c81fa804b00ac02685011a5617bc10085050a6e14e4296812302660094020828f051a018c258847509da01ec50a803480f7141429b853906ce0ab40008325064e19a430582b706890096091802b009a140469582010af6141c2b6813f02b601ec045829b08c6020425580a50049022e01581330a0234ac30f808a82b704fc01585010bde141450a86a31b0104fe01585011a5617bc1008505093204fc50a84210d460e6469b8d7b0cfa35c209fc02b106a01ea099c02b0a0234ac29c866b06260b6a091c501005634ac29b852d05020a1414184b108ea1264099812300bd04ce280802b1a5614dc2968285050611d4276804d0a7204cc7488171074e074a099c501005634ac29b852d050a0a0c23a84ed00c604a60fb8128806b1a8c01a41298a0200ac69585370a5a11d424c8cac821b347463b8c211a6618b40ad41098a0234ac2bd85370ada14b402082e5095503566bc8ba881971b14045c66b175101ee28080010d16020c06540638a6e14b42778d5280b707b408440359f6e2ea2015c02b00f60e841ba802b0116017c03d83a10afe15f402d800107e200d41758d511a820ecc6ae405b81aa00ac04582ff142a017c03d83a10092018c6978d511a82016c4148cf280b7141428385370a5a11e4611874708e500d606a802b0116285403d83a1074e012401a8201053e0f64099810d00b609441e9833d1845016e29b852d08e611b4094805b1822327a086c201006a00ac03d83a70742022c50a80d502660a7c1ec82ff0a6e14b409f810d08e63374547410d8afa15fc14f83f100be080428285ff07a62a9c1a2862b021a0f845448279181504365f78c5704f2043209fc02b00f60e9c06a8d368267017c29c852d02661b1409f81a7046e2a5209fc5390a5a1b142be857f053e0fc468f8d4d1a7633841f08265151904ce14f83d900be0944088846b1ab215f42bf829f07e2069c099813f1831069e2be857f053e0fc40aecd1d21160f843f789c6827f15f42bf829f07e204cc66f8ce919d60f842448b7e8267098486e4111822202766138d1f19c22fc46aa809d04c60ce2088c05f0266044461241338afa15fc14f83f107c22a245b1908b076a09e45f141119a3a2fbc66f8d4302220c1206ac02b01160bfc50a805f00f60e840248035040215fc2be85390a760b9416c82e700020fc406a8133078e35446a08c3719e60f841da8b6514fe0144133846b180904ce28085070a6e14b42ff864306560a1c1b48c2308de0504807816c81ab022c17381330a6e14b42368473027e00ac03d808b0afe0b641728a1500be0124100857b0a0e016c01280b106520da2045c02b00f60e841d385370a5a022c0aa8473018200ac03d83a70742022c0aa80d502660ab47a1800082ab178c2a04133805601ec6a883a11a8233cc1da85390a760f1c1d385370a5a11cc3628d73051a1a94542408b81aa01ec04586f5024704cc61b408b8a7214b4015807b074e048c362853708e603540658001074200d410e808b0506069c099827b047104ce16a8d2e824700ac06a80cb000201ec1d083a7009200d428285010a0e14e429d84870bc608ec1148fb71f2e05b455e812303d20b6a091c57d0a72) (q (ReplayFast.packedGroup 6 0xb41aa80950073037c2018994806b02ac02f85990616125c08280a31dea161c57580e6805b02ac2c580210b6e16d402f86df0cce139404d402180be00b401083150402081402f85d309fd00860e68853004100be3368004805b105436f805f005e1554016858b12e600d47ee8b6d001e1754365803908360e3c20b852903d6005c2d6803f0aa23e6c24d823c807f017c34d90ad0d22365420e8e37032a390a01cc00f005a19ac017805f006a1b7c241858b00663f745b685810b0a1b2c1b687930f1601d420d84172156180c30284f1010e1c2c2a4859f1e4202c40b48187006f00c41ef9094805f00cc02f8035005e13fa01ac3d50986384a017c02d0cd625cc02f85d50dbe105c15186cb06da04740f5860506ca00ec14c402d8066017c055802d09fe1aa420b402d806600bc01640339fba017c22d86de805f017c2e68361034500b601685511fba017c007802f0db232fc365869b01ce0064147828106fd00be007802d0ab202ac02f8fdd16da00cc475802f0b3e175415186cb071e005c46f86911bdd00ce02f81eb13dd00b60558fdd16da017c0078599005a07ac0d185d50dbe0a8c31184ff0ae215f42c085850d96039c1b6811d06ca42ac2aa85a1071e005c10d860509ee18ec0588445030e34ac019812d00620f7c4424033834613fc2a9838311d600c63488deb1bce0c346f4402d9fba017c2d285a90ae21b64016802f80be116c05589ee805b04e40d1402b8bda0a8a007c00f00f1009604a817902ee00940c98de0804b224400ec1b31b35003e2ad8201040a0074335824109fe0bbc00781352091007610282010ab6007404982ef049a090200ec01d16da194c1ed401d81221aac2ad802b107200b43de84e1001e2754012802f0ee6210a007c2050402003c00e8241017900be41c854b0f7a201c35588411fc61e242ab402d8ab602440158839040a080400785bd0d560d7c120843b164a20f427f884309b610a409c8ee4805702442e58205040200742e285bd0d56017c6eb80fb0a260fac27f83610b8500963de8841100e1f4c26c8838800f227c50480dd1531001643e87b1024a21e2000c501000a04bc01282e500020a34098836a800300941728001000e01047484007804a284429f8001000a1404003870b1ad235446b98c05190e114c0ca895c804b001401285010a7214b436381c4804b1404003870b000a0004296856d005615ec2568413004a00b427b81410b4900b62be802b0a02001c38580050002178c1478f770c4e3ffc180857b0ada12b42098025040215fc28385370a7613ac2668369064a03e407883ef048e00fc02482e31d2216fc5fa402b8a02001c3858005000215ec2b684ad082600942ba85370a7214ec29684fd09ea00cc26680350a7214b410a402580a230da000c56d0a5a00ac0128001011600c42d140018a7214ec17380250dea0a0424883a1078e012406082010afa15d429b852d00ae018c000804d006614d403d86d900fd009601582e70bd21404003870b0af615b401b802d005e309c012820f0f3e0daa017c0c117e21404003870b1a9200ac17385e9000a14fc0a88031040635346708d4b06ce1f0c17b84df005d00de0608e91000a1404168402d8056030417382010af6141c29b802d008a00c41018367006e00e407884c680730014280802b04061f0c00381e4806f320c0ca8476805b00ac17385e90a02001c385857b0ada00941b5802d0282129c2b38335041e30ec1808c330ce230c2016c5e90a5a29741078c12804b00940608e91005608042ba85370a7214ec2968281043600dc019802d009a297485e403785ce0d9c02d8281018208042be85070a7606d407680ee804b00ac17385e9040215fc2be853b004a08b410f83d7005a0d9c0089004805b15b4296803680572ea417380070a7214b4363861d060100160158083000a14fc018802d0a5a14e436380ab0a5a09341fc403185ce17a4003857b0a6e127409c80a10ace3972016c083000a00ac2f481510c820b9c2bf85390a7600c421683c7051600b401c81d106ae044c650402d805603040408e91005900c601580051572020c04085050a0e0eb41c58539005617a40a882a0800b020c01582e7066603242b6808300560b9c28080070e1615ec05584a7028200140f184e50196035404e803081ab030417385e90402141428085390a5a035414782810d8e1a8410d80ef80c6013206ac5e9000e141428085390a5a1a6c30e851281970b9c2f4810106aa3e1c1144005819215b428080070e1615ec01580810afe02ac25381410106030474882e70bd2080428285070a7214ec29681ef09f6075c07780f907e60d94000821b051e001404e40c9882e00ac041833305cd020e01582e70bd2141410080830c6218741a240838056020c022883500560b9c2f485010afe15f428285390a5a00041f8809d07461a8429786c6813b0b3c61f408380560b9c2f4857f0afa14dc29c8229051e0a04305823907dd020601580c10a02141c02480810106022e29c82e709220e8437a852d08720a3c36280490afe15f4508813503463c6c1f8833312e60fe2040c02b05ce0124060808b0c5e0202045c5010a0e020e155816c810314e401582e70dea0a0414785370a5a14ec2ba82010182012402b8063009a00cc000849107420f1c21c86c50afa1b6403d807f06aa) (ReplayFast.packedGroup 6 0x3bec5b886a7046901c606e83810a1e11fc21087890f1e12b46be8703016619dc08b4069806e2e9c520805b172e152c5d6855b00e201ac0398ba313aa01a45ce407389c2037408c86770cde0bf422e4071975a01040c08a4100b62e5c270855b006e2e9c02880eb10963d7c3b5817502fa36cc1c0868f00d22e744ea847f17460d1c50a83c9018a15941598c2880d302dc2fe405b80822eb4034861f011a1eaa020c107175a156c54b804100f201dc5208071172e19ac02d8b9d0ade123c5d18f0309ce110c80690831e22419a038c107008200dc5d38bad0ab6152c038867300e501e60838a97008200dc5d38bad0ab6053c0878a4100d22e5c2a5807100ae01ce5ce89d51746135478a845c80d300dc0288163029e2eb42ad866b173a134c5d185b309ce110c0cf8c2e80cb02dc26289a908521232031c0b70a9a062202bc0b706e50156068866f003d00de2c48bad0ab6015c28b8f9b1e1a00dc7d5835f028204dc7a882ec806f2eb42ad858900ae24c428b804b1f3600dc4ea8cf8806f3c345d68057006e29040ee895b11ba16242ad851712623e6c5d18055172e13dc037805d09322ca46f0840307fa2b4404a84b9170d01565d68f9b00ae118201bc5890ab6145c4988f9b1e1a14042ca81c303da059402a86930a3600dc0af819d0cd627543d6849909360684346881f0d820e1c1dd86251d2e0a3c0d782af05e20fa408089a70e720acc1718e4480b7316c3358ba3091e2e7202bcbad0d2e01462008b56809f3e740ab404d8a9e01bc17e811a809319ac7ab84e51f36400a020c34b11b900fe79986cf06f60a942cc805f096614ac25d82cd02760fbc1be857f1e02106c17f803f06a6038c25f8337018604dc11f8041001e1aac0f8856300c9010602f8fdd0a6616845d4403f9fba017c367852b03e607b478086cf0a56017c25d86590a8e003c3308655096600fc26788db13ca2e8451f8b6f152a3f940bd80dd0dfa406c3bf8708807f3ccc367822106f6285425c858f078602147778aea8073236446e800f11b500de5aa800f16ad00160cd800511ce01b44b040339b5a0b2c6dd400583361be4039800480631abc2fb402d8bc61e52015cec3059e389a014c029064608bc13b825f1b6d00a61658209052609dc6dd402384d209fc6d140218bea1844229879b0f3a1db43798a6f017200a200bcb6d00be003c01085330d621ad435b853d002e02ac1268f2d13aa12640118a131e02122c01582d70bca162c21284390b62268c82d402b802e008c02f80210a6602ac4ea86b514263c04245800f049a14f45b68291005617a407a402b85ae017a011c0210d6a005c00780ab0cd618842c589730a66093429e86b70d6214e402f8599082a0c541aa82a3012a17942f480390bb63c042ec86dc802f14f401086b716da003c01180170a461054015802d0d9e3ccc78083b9064e356c1f7906b006500b601180170056003c20a80210d6a0d540de853d00be00b427f83f7040a10cc19382a30dba17ac2b884ad0cde1b8a015c201005500b620a83550a7a008429986b70d6a14e45b6805f0b321d6c0d185d10146162c79689d504a6125487685870dae0cfa00bc0230a7a008429986b70d6a150c29c854716da017c0078599006e005c2e981a30ba2028c4b9858b0cd63cb412a803b1dfa12541a884150bda0a641b24017801e017c01086b1004600dc01f853d0a661adc35a8b6d05e213fc10085ed084a0db40168589038e0a0436e90ab071e005c0189097212a2c642058a30807f165c35d802c806f008c29e80210a862db402f800f0d9e3c0420b8415006e1d6c057851f009e2ff42ce812d098e012201bc4151e66148c78086cf004614f401085330d6e1ac45b6805f001e16646ad83ef20d601342c184ff007e034c34d40238a7a008435b86b10a72017c2cc8023006e01043678f010a46014427f906b0dce029c1d740518d9e147c323858917fa006c85683af070d010601b80230a7a008435b86b10a862db402f800f1a3209c40e58259008210cc285875b08b61334024c6910415010634e805e806f008c01086b70d62017c0078523082a0d5401b8d1904e2039c36e845b04fa197a01bc4150a460a4415180230a7a008435b86b116da003c3678f01064e0fbc83586e70067160c01f4023852214f401085330a8601244b9866b00460a8c20a85ef0bc60d5404a800f0081008e02f80490b1616640108539052201440568b6d0a7a14cc4ea81010cd61adc35a800f082a0d94140803300463ecc2c180a300ea12b485582970e1605a401b405180be1b3c28f804d882a3c04367853d00421adc35885430a8e14cc5b6805f0dce41ac2d0808706ca0a04146821b00d209ba024c05f0a7a068c0078048808311cc020404586ca017a019c0f50dba0874073402d999a1a6c15d85ed09fd008629e800f00be0084019802d0a4617545b684150dbe15c42c080e7007e17b42f7821d008a068c024c8eb1c690116335878b0076010620c8de0807f16dc2da805f09fe068c185866b0dd63bd41d78f270bd60a4c25284e50cce0d5419582f30c520c844538aa90a222a7201ac973034500b6016803380661052016c0210bca02ac218866b12e617742f485e700be003c016810b1d7a1744185849d053a0ac2016c0210bd217742f280ab086219ac2c589731fba2db402f800f006a))) (q (q (ReplayFast.packedGroup 6 0x134114800b05e2061415f404d851e1022011c0231b56013417a8da6809b09dc135404980c62ea2014c03713cd00962f2802c800f005c18b8007004a3fa4014805f034602ac0674029800e3c340144025804a0ffc02f401d8b16169a003c05f00e616ec0f481e3003a005c18b8f9b009e001c05585c9098600b433587530932034408581a50cde08340ac801f01fa13e419f801188061cba003c0730b12017c2dd804f1f3615440f484ff0092001c00680110b02124c219816b0a310046024800700be01cc2dd8589009e13fc0088501002e1654256851500ba18fc0a685868097006c05780ad084606dc2c3404980be01cc2dd8017062e16242a8804b003a013c15c84ff1f36004428081e90122165402483550ffe02bc056807706b20fdc2c3828907ca0f0420189c5079a242a024c05f09fe005c0f4831706ca0c9c19186e30cde0fdc01ec7db00630c1c2018996800f017c03985bb003a162402784ff002e0c5c2a8804b06823e6c267801103d2078c335848300e23e2c1068159007a12b407e8689015e082c3418f671de60d541918031060e1834003892907fe231c024804d14f101c602f80730b76162402784ff1f36004428080170b2a07d4249805d0c7e1ba479f405d80e6154407b858900be16ec02784830cd613fc00b83170096004428081e903c616540c688c7128a01746a387ff0d5a0d9404786c7064618341838aab140a135c53b405d80be005c18b80730b1215442dd804b03c6007403b83f7157618941e0835500e1013e03981e9002e0c5c02f830b009e068a025c1c920c61fe2008c01d00e6017c00b831703d241cc1858a5f028e05240ac88a5009615442c4906f0b76140404885950c12072427f805d0982052c15c851d09a206a400883ab1006207c13e407380e600a6014801d00be089c7fe869f0d02156c15384148053005c00e805f044e105417d802880f3054c05a8405081d01ce0f4812f03c6005c18b8079029601ca03cc1e902de04bc0f1801d002e0c5c803818d00e7060c46340718586040438b820b01b6019a024c89d016a260a016c63707a9007600b801d0053017c1ff8b60803b00b400e87eb003a1794055843112e605bc04f8025802e2d8200ec5b9002e0c5c02f80290bc2177c452812f082e078c0f4816f009202cc18581a30b1619ac7ab803b00e21d3430d8fc9070e133c1ca89c5128a054c463801d004a025c1a38aab079e2cf2038c12f002e0c5c52b896f11f21c6c50040498052177c2f088a5082e07a40f1812f002e0c5c0a5804914ae25bc4e1871b11f1012601485df082e07a43fc814b00be13fc00b83170c3618641b2809506460c1c53e40298b6e005c02f831700f6068c2da80790092198c03981e90cd600ec1858f9d0bd600a4149824f0ea20d5419180711b5643140c68a7c8053017c33d866f10a21b847738e631d42377c3a8845300520e7c1aa8a7680f716d403d40798b6a017c2f88079002e0c5c02f80470346072478d849b0e1a19e414940738b6a005c18b805f00e617c403d81a3093e126c2d3407b80f2017a039c5b500be01cc03cc3f700ef13fc3fc801700be1b9403ac66f0d9901ce7868017062e017c0d18fe90d3d01c6812807300e207a42dc8017062e017c2c485511aea07f410681590b86304438a8ab280e301c4039c55b028901c602f841703d21a7c0a58403138501ae2dc85c10c4901a623f807480c72eac03186530081018e00786530c89017621985208083017c20183fb0081015e20883e71f4101462c285790afe15cc1f285aa8043175c01040239b5609d4011404193b6276400789dc8043114c010403797562eb42ad8037174e010446e835f173a014428484f3214e256c5208593035605dc02b805d01b20664387819700d601dc05980bb06a6050a02ec037008223745d6855b06be01448538a410356164c5d3850912b601745ce4057806e010446e8bad0ab60d7c02880570a12256c8538a4102ee2e9c0a98fab0ada13cc5ce859507d2269c031807300d601dc05980bb02860d7403484271a56143422f878902063f1c03886c914da09cc72a40718ab613cc03b80b30176050c1ae835f0d821d3430c8c2300e101a617c854500d101de0d590370e321c1c412407382ee054c7d3407182ee054c0a1836300d2109c695846908be38e472a88091b3901a60bb806914da01cc038845f1d6a099c6e94073812e38441338d8c80e312247748eb71bb20b9c12e8e9c80d3392472384891be5018e0d5859301b201767e3805b83321c7a02bcfab0ade41248068f0709d2047c0958173065e1c9c1784051975a156c02088dd06be2e7401b8ba7172e152c2148051125a13ac60a895b0b4229040a9850d0ade06ac0bb87890f221e9408186ed016602ec7e3819701b201ac2638143099211247ad835306021642028c037174e2eb42ad804111ba0d7c5ce842909b6152c5d184b508f6110422b4041806e2e9c020895b00a21c6c5204051806e2e9c020895b02a62eb42ad8051173a19ac4ea8b97174601bc02e8b29104a3e9c3c781790ef22dc41ee836f152d014601b8ba70082256c0a984df00c501065d6855b00a2212c020805703ba2b5c479858b00f9015e5d6855b006e2e9c028804101d61a544258a410356016c5cb84e10a9601a40a7816300ae10f45ce858b13aa2e8c20180710e9a) (ReplayFast.packedGroup 6 0x15645939083039e30c47148e231eda0d9c35b8b6f080e2e1456182dd1c5d005e26f84e1001600563358008802700040838007164e27947868ba50026004411885b30016002426e8065029e054c5d68959000a15742d78a3f0a062dba009c001020e001c59380130016162c7b588ab17f6002432b865d12b1004e00089e5000e077c5934007800227940038826802300045d0400d80022ea2003c001175a001c201800c800f1b3c16683ef036e41ac09d8fdd000614cc0038c16801b00044f240058002000c00789e507fa0012005c00117350016000800d0022000c7ee800f1586001400089e5164e100c16640058002151c5618fd10152036435b85390a6600e421f800f1e6618e42cc800905ee01844f2895916de100c2a7806f02f20acc00285250e02296c3888fcd032e053c5aa800b0389001600080050cfe02547b840118022000436d81d904222b0c1db80e9096d0046000800d9706003c5c2400b8aa205a42c48a5f05a6081c01a83790bf2016414c40098002000c014800f172900160018001000a2a5a003c03f0b4900160078a9480070124000c0630a7a018c00b80030002017c00384ff05de00240f481e30346174434e866b007600cc00283551a2a3114005812707d243cc18f86e08017005c01040098006000437d80078002017c00481a30006001c0f481f8800f0004001805f0012068c0fc80030012000402f81a30ff2078c0058017000e165435e800d042e0cc4372845b0c0e180c300801300363e4c2cf8308801b000402f81a30ff20d9403a83f705121c5c00b86cd08061b544de831b1c1d002e000805f03461fe400b832306aa0c9c20b86e300ea19d41fb803d018d002600380170b2a000c000805f12e6162c3358009014a002c2328597015e108c3a9841703c6170c1368157075204bc1f2858718ce00bc643400b882a0294003838d0006000402f845106460d541928005012a014c01380471b5a096c6e88db71bbe084c6c94009802e19ac4b980030002017c3fc800906460d5404a80308013120c000801700be0fa403a83f700121ff47f481e302021c5c10590f3063e1b32004c58b00be02bc2568001002e120c1f4807507ee17843fc83650b2a0aec21b82bd03aa082c1e586150d21000e000805f0156000c031800712e600240058637004a00b415e83af086242b2005c0ab00be005c000800b0c621d4c00880d0801718742cd866500a90026000800300c602ac20a805f0c3a005c335897306aa2264004801f00aa19e4318866309ca18ca004c66b0c3a226404a8637064600240118ab28007000c00680508007105c00680410002000c02e80ab0942128c02f800b075e2bac2f2850102ce41c41df400b801a002c02e805f0ba61744021804d008100360558001093a128c02f800712e63f247cd8aeb06163bd2005c0ab0002017c05285c300161654003824d075214b4027400b80ba07fc20a40098fd60f52000c05f00ce0004020865300ad000602080670ab6105c0f181e9001610547a180150096035c000820100be3e4c00682b50032178c1d882290bf600243f440198d821b1c3568380801b005402284148017019c02e801900ce005402f85e904520034005861d0c9202ac20b859503c6156c2c5866b1132144c36085390c6a2c740dd401980ce017400a8019163a010200cc05f002a019c2ad841703d20894178804b0be600ac10086c10d8600642f18155077641ac11483a100d2378403581951cc901ae4388e3480cf105c031805f002a10d42d8812f03c607a400b88f91402295c4b780b50356054c0bb81c10e32296c0cb806d156501361378bd28097001c028402191f22eec037896e802b409403180410402017c2ca8007002e087410d8243082e10540f18001051e00542c687b70b5a068c06681b120d606e433586d30da20e8421283bf017e055c04c83e900d500560038415051a0a3c20b81e30436017c02581010e7e01cc055801500f602a432d4015800e105c0f481e30096005410d805f043a040420a828f051a1cfc039843b0b6205b4055828104ae2fe40108ddd1c623b7c43a8e60804319bc6ef8ee71c66008475d404b800e1054140828d051e105c0f181e90082090c00b805f009602ac242858b0cd618bc3a9804d03620e8421282fb14be04bc38584a900e2133c0338a0114ae01e44b7404b800e1054140828d051e000420b81e303d20104121821b043a005c2ca820100be01dc267859f0b3a012c0d890ab084a019c17d8a0114ae25bc05a84051671012e02f80af009601f425e83bd0c8e18f430080130242063c2bb407d80fa1334224844b06b20e9203ec07d0cde38cc7268ee30e26377a03ece4b1d723b8418c90f280ef005c02f807b0c0e02bc265819100ed01ee38286790de101de7cd8d2b08e2005c02f88df1c5e100c36a40738b162754272847d0aa2381a017c02f02a6062c446407180e21a446f640718e3a0b3c70b8a0080d71a44725866f1c99018e02e805f080627f202ec0410ca6017c02bc40313fd014602f83ff0806270200cc2fb0d8205541158018809f014402b404d8bd200b201ac64b0581001602f81a3006a005c3358004806b00d402f4019809e01342b483ad0bc6006455d806b069a0e1200cc04d0ad2178c2af872901ca0062027c04d0ad2178c114800b05e2171c35782c50bc6)) (q (ReplayFast.packedGroup 4 0x28fc5d484f3000a2eb2003c001002e00440038b270cae000400b8011000e2c9c4f281ab0016133c00988db001a13cc00485272072007a005c00100162eb400089e50552209a005c0010026236c00d800d002a28fc0f0842f174a0074005801900360004006801311b600548538a3e802b00044ac80170022001c59389e5002a06b400540158002001c59389e512b2005c00887cb0e461e14070800d0d32005200dc0010026236c00d81e70005006e001800116de004c46d842f21922e9400580190112006c3f88a3e8037000400b8011000e2c9c4f281ab02f610346ab40198002005c0088007164e1fcc00440178002004c46d800d09d600644f28017147e06ac2c9823312b2006c005805b000227940038b271f7e326400f401b89d6162c23e82311e5a14c426380d9023e3f1c25386ff0e3d00660008ba5001a000400988db09d63e6a00bc0010026236c60a8ba88027000c00089e5006e00044f28007164e004c00881df0016005c51f866b0009005e00089e5000e2c9c009801103be002c32b8017035619ac00490390a4e006a009c001000e2c9c4f28019147e004c005817f0a06007e5d6801b970a0aa45b740138002041c0098731003300044f280370002005c083801313ca0014335800b016e3c1c000800711560014335844309ce) (ReplayFast.packedGroup 0 0x28003001e000401440058002004c46d800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25420 : (runProg 6 (evenMask 217) (s25420,get4 s25420 0) p25420).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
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
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u64 (R u62 (R u30 Z3162 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s25420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4194,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5191 u60 60) u63 63) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z6010,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u113 Z2612 113),Z6934,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z177,(R Z4753 u78 78),Z177,Z177⟩,⟨Z1016,(R Z5353 u32 32),Z1016,Z1016⟩,⟨(R u109 Z1925 109),(R Z6204 u95 95),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2921 113),Z7417,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z350,(R (R Z4911 u32 32) u78 78),Z350,Z350⟩,⟨Z1153,(R Z5493 u63 63),Z1153,Z1153⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3394⟩,⟨⟨(R u107 Z547 107),(R Z5074 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1293,(R Z5711 u32 32),Z1293,Z1293⟩,⟨(R u109 Z2325 109),(R (R Z6694 u54 54) u58 58),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4430 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z5225 u32 32),Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6054,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2675 u120 120),(R Z6974 u95 95),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4792,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z5391,Z1063,Z1063⟩,⟨Z1988,(R (R Z6262 u16 16) u95 95),Z1988,Z1988⟩,⟨Z2996,(R Z7483 u54 54),Z2996,Z2996⟩⟩,⟨⟨Z382,Z4944,Z382,Z382⟩,⟨Z1173,(R Z5539 u60 60),Z1173,Z1173⟩,⟨(R u43 Z2213 43),(R Z6456 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3463⟩,⟨⟨(R Z612 u92 92),(R (R Z5092 u32 32) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1341,(R (R Z5771 u32 32) u60 60),Z1341,Z1341⟩,⟨(R Z2482 u128 128),(R (R Z6775 u16 16) u54 54),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4562 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R (R Z5276 u32 32) u63 63),Z969,Z969⟩,⟨(R u43 Z1789 43),(R Z6096 u58 58),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2726 113),(R Z7103 u54 54),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z272,Z4826,Z272,Z272⟩,⟨Z1094,Z5424,Z1094,Z1094⟩,⟨Z2038,(R Z6310 u92 92),Z2038,Z2038⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7584 u54 54),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z399,(R Z4981 u32 32),Z399,Z399⟩,⟨Z1201,(R Z5598 u32 32),Z1201,Z1201⟩,⟨(R u107 Z2237 107),(R Z6518 u54 54),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3540⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5122 u48 48) u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5825 u60 60),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u113 Z2512 113),(R (R Z6840 u92 92) u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4672 u63 63),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,(R Z5317 u32 32),Z994,Z994⟩,⟨Z1875,Z6148,Z1875,Z1875⟩,⟨Z2833,(R Z7283 u54 54),Z2833,Z2833⟩⟩,⟨⟨Z320,Z4869,Z320,Z320⟩,⟨Z1128,Z5455,Z1128,Z1128⟩,⟨(R u56 Z2068 56),(R Z6362 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3263 u95 95),(R (R Z7808 u54 54) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z495,(R Z5028 u63 63),Z495,Z495⟩,⟨Z1244,(R (R Z5651 u60 60) u63 63),Z1244,Z1244⟩,⟨(R u107 Z2277 107),(R Z6618 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3606⟩,⟨⟨Z812,(R (R Z5151 u32 32) u78 78),Z812,Z812⟩,⟨(R u30 Z1471 30),Z5972,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2551 113),(R (R Z6879 u54 54) u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4230,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z5199,Z883,Z883⟩,⟨Z1584,Z6020,Z1584,Z1584⟩,⟨(R u113 Z2617 113),Z6941,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,(R Z4761 u78 78),Z185,Z185⟩,⟨Z1022,(R Z5363 u32 32),Z1022,Z1022⟩,⟨Z1956,(R Z6220 u54 54),Z1956,Z1956⟩,⟨(R u113 Z2937 113),(R Z7424 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z354,(R (R Z4918 u60 60) u78 78),Z354,Z354⟩,⟨Z1157,(R (R Z5502 u48 48) u63 63),Z1157,Z1157⟩,⟨Z2155,Z6422,Z2155,Z2155⟩,Z3413⟩,⟨⟨(R u107 Z556 107),(R (R Z5078 u32 32) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1305,(R Z5738 u48 48),Z1305,Z1305⟩,⟨(R u109 Z2356 109),Z6725,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4516 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z5236,Z932,Z932⟩,⟨Z1742,(R Z6064 u92 92),Z1742,Z1742⟩,⟨(R Z2680 u120 120),(R Z7010 u95 95),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4798 u63 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1068,(R Z5400 u60 60),Z1068,Z1068⟩,⟨Z1992,(R Z6272 u16 16),Z1992,Z1992⟩,⟨(R u107 Z3028 107),(R (R Z7523 u92 92) u95 95),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z386,(R Z4951 u63 63),Z386,Z386⟩,⟨Z1180,(R (R Z5550 u32 32) u63 63),Z1180,Z1180⟩,⟨(R u43 Z2223 43),Z6468,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3489⟩,⟨⟨(R Z617 u92 92),(R Z5096 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5780 u32 32) u48 48) u60 60),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2486 u128 128),Z6787,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4580 u32 32) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z981,(R Z5291 u63 63),Z981,Z981⟩,⟨(R u107 Z1827 107),Z6112,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7160,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z289,(R Z4846 u60 60),Z289,Z289⟩,⟨Z1098,Z5431,Z1098,Z1098⟩,⟨Z2046,Z6328,Z2046,Z2046⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7623 u54 54),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5001 u63 63),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1217 56),Z5602,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2241 107),(R Z6542 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3553⟩,⟨⟨(R Z748 u16 16),(R Z5129 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5842 u63 63),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u113 Z2516 113),(R Z6845 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4048 u63 63)⟩⟩,⟨⟨⟨Z139,(R Z4692 u63 63),Z139,Z139⟩,⟨Z998,Z5328,Z998,Z998⟩,⟨Z1880,(R Z6156 u54 54),Z1880,Z1880⟩,⟨(R Z2837 u120 120),(R (R Z7328 u16 16) u54 54),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z335,Z4876,Z335,Z335⟩,⟨Z1137,(R Z5461 u60 60),Z1137,Z1137⟩,⟨Z2082,Z6374,Z2082,Z2082⟩,⟨Z3322,(R Z7837 u54 54),Z3322,Z3322⟩⟩,⟨⟨Z505,(R Z5044 u60 60),Z505,Z505⟩,⟨(R Z1252 u120 120),(R Z5658 u48 48),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u45 Z2310 45),(R Z6638 u54 54),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3620⟩,⟨⟨Z822,(R Z5159 u78 78),Z822,Z822⟩,⟨(R (R Z1513 u94 94) u95 95),Z5980,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u113 Z2555 113),Z6888,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4332 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z5208,Z906,Z906⟩,⟨(R Z1598 u63 63),Z6036,(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R Z2652 u60 60),Z6956,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z189,Z4772,Z189,Z189⟩,⟨Z1031,(R Z5375 u32 32),Z1031,Z1031⟩,⟨(R (R Z1969 u46 46) u54 54),(R Z6236 u16 16),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,⟨Z2982,(R Z7442 u58 58),Z2982,Z2982⟩⟩,⟨⟨Z365,Z4928,Z365,Z365⟩,⟨Z1161,(R Z5511 u32 32),Z1161,Z1161⟩,⟨Z2197,Z6432,Z2197,Z2197⟩,Z3434⟩,⟨⟨Z565,(R Z5082 u78 78),Z565,Z565⟩,⟨Z1309,(R (R Z5746 u48 48) u63 63),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6742,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4534 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R Z5255 u60 60),Z941,Z941⟩,⟨Z1774,Z6078,Z1774,Z1774⟩,⟨(R u113 Z2708 113),(R Z7027 u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z4808 u48 48),Z244,Z244⟩,⟨Z1076,(R (R Z5411 u48 48) u63 63),Z1076,Z1076⟩,⟨Z2006,(R Z6284 u16 16),Z2006,Z2006⟩,⟨(R u107 Z3037 107),(R (R Z7542 u54 54) u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z391,(R Z4956 u32 32),Z391,Z391⟩,⟨Z1187,(R Z5574 u60 60),Z1187,Z1187⟩,⟨(R u107 Z2228 107),(R Z6480 u54 54),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3498⟩,⟨⟨(R u109 Z657 109),(R Z5102 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1360,Z5790,Z1360,Z1360⟩,⟨(R u49 Z2495 49),(R Z6798 u95 95),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4612 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R Z5302 u63 63),Z985,Z985⟩,⟨Z1850,Z6120,Z1850,Z1850⟩,⟨(R Z2785 u126 126),Z7191,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z296,(R Z4856 u60 60),Z296,Z296⟩,⟨(R u30 Z1106 30),(R Z5438 u48 48),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u56 Z2052 56),(R Z6336 u54 54),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3150 109),(R Z7669 u54 54),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z471,(R Z5009 u60 60),Z471,Z471⟩,⟨Z1229,(R Z5611 u32 32),Z1229,Z1229⟩,⟨(R u107 Z2269 107),(R (R Z6554 u54 54) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3581⟩,⟨⟨Z772,(R (R Z5137 u63 63) u78 78),Z772,Z772⟩,⟨Z1427,(R (R Z5861 u60 60) u63 63),Z1427,Z1427⟩,⟨(R u113 Z2520 113),(R Z6865 u54 54),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z4080⟩⟩,⟨⟨⟨Z160,(R Z4733 u78 78),Z160,Z160⟩,⟨Z1002,(R Z5337 u60 60),Z1002,Z1002⟩,⟨Z1886,Z6174,Z1886,Z1886⟩,⟨(R u56 Z2846 56),(R (R Z7388 u16 16) u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z342,(R Z4891 u60 60),Z342,Z342⟩,⟨(R Z1145 u94 94),(R Z5476 u48 48),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2090,Z6384,Z2090,Z2090⟩,Z3352⟩,⟨⟨(R Z510 u78 78),(R Z5057 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1275,(R (R Z5671 u32 32) u63 63),Z1275,Z1275⟩,⟨(R u109 Z2316 109),(R Z6666 u58 58),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639⟩,⟨⟨(R Z826 u78 78),(R (R Z5171 u63 63) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5990 u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2574,(R Z6897 u54 54),Z2574,Z2574⟩,(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4352 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5217 u48 48),Z922,Z922⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),Z6046,(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨Z2668,Z6965,Z2668,Z2668⟩⟩,⟨⟨Z194,Z4784,Z194,Z194⟩,⟨(R Z1039 u92 92),Z5383,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1981,(R Z6244 u16 16),Z1981,Z1981⟩,⟨Z2992,(R (R Z7464 u54 54) u95 95),Z2992,Z2992⟩⟩,⟨⟨(R Z378 u16 16),Z4938,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1165,(R Z5529 u60 60),Z1165,Z1165⟩,⟨Z2203,Z6440,Z2203,Z2203⟩,Z3454⟩,⟨⟨(R Z588 u16 16),(R Z5088 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1318 30),(R Z5762 u32 32),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6758,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4554 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R Z5265 u60 60),Z960,Z960⟩,⟨Z1779,(R Z6088 u54 54),Z1779,Z1779⟩,⟨(R u113 Z2718 113),Z7050,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z263,(R Z4816 u32 32),Z263,Z263⟩,⟨Z1089,Z5420,Z1089,Z1089⟩,⟨Z2020,Z6296,Z2020,Z2020⟩,⟨(R u107 Z3045 107),(R Z7557 u54 54),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z395,Z4972,Z395,Z395⟩,⟨(R Z1196 u95 95),(R (R Z5585 u60 60) u63 63),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u107 Z2233 107),(R Z6488 u58 58),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3517⟩,⟨⟨(R u109 Z664 109),(R (R Z5110 u48 48) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1371,(R (R Z5810 u48 48) u63 63),Z1371,Z1371⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4640 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z5313,Z990,Z990⟩,⟨Z1862,(R Z6130 u92 92),Z1862,Z1862⟩,⟨Z2827,(R Z7219 u95 95),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (R Z4863 u32 32) u48 48),Z300,Z300⟩,⟨Z1122,(R Z5449 u48 48),Z1122,Z1122⟩,⟨(R u56 Z2059 56),Z6352,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3258 u128 128),(R (R Z7695 u58 58) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z480,(R (R Z5018 u32 32) u60 60),Z480,Z480⟩,⟨Z1235,(R Z5622 u60 60),Z1235,Z1235⟩,⟨(R u107 Z2273 107),(R (R Z6562 u58 58) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3598⟩,⟨⟨Z808,(R (R Z5143 u48 48) u78 78),Z808,Z808⟩,⟨(R (R Z1439 u32 32) u60 60),Z5960,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4092⟩⟩,⟨⟨⟨Z173,(R Z4746 u48 48),Z173,Z173⟩,⟨Z1006,Z5345,Z1006,Z1006⟩,⟨Z1890,Z6188,Z1890,Z1890⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7406,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z346,(R (R Z4902 u60 60) u63 63),Z346,Z346⟩,⟨Z1149,(R Z5485 u60 60),Z1149,Z1149⟩,⟨(R Z2099 u120 120),Z6392,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3375⟩,⟨⟨(R u43 Z522 43),(R Z5067 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1284,(R (R Z5701 u48 48) u63 63),Z1284,Z1284⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5180 u60 60) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1527 30),Z6005,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u113 Z2602 113),Z6912,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4196,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5194,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z6012,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u113 Z2613 113),(R Z6936 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z179,(R Z4754 u78 78),Z179,Z179⟩,⟨Z1018,Z5357,Z1018,Z1018⟩,⟨Z1939,Z6210,Z1939,Z1939⟩,⟨(R u113 Z2928 113),Z7418,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z351,(R Z4913 u78 78),Z351,Z351⟩,⟨Z1154,(R Z5496 u60 60),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3395⟩,⟨⟨(R u107 Z548 107),(R Z5075 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1301,(R (R Z5712 u32 32) u48 48),Z1301,Z1301⟩,⟨(R u109 Z2326 109),(R (R Z6696 u54 54) u58 58),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4432 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R Z5232 u60 60),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6056,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2676 u120 120),Z6976,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4793,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R Z5394 u60 60),Z1064,Z1064⟩,⟨Z1989,(R (R Z6264 u16 16) u95 95),Z1989,Z1989⟩,⟨(R Z2997 u126 126),(R Z7502 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z383,Z4945,Z383,Z383⟩,⟨Z1175,(R Z5541 u63 63),Z1175,Z1175⟩,⟨(R u43 Z2214 43),(R Z6462 u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3464⟩,⟨⟨(R Z614 u92 92),(R Z5093 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1342,(R (R Z5773 u32 32) u63 63),Z1342,Z1342⟩,⟨Z2483,Z6779,Z2483,Z2483⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4566 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,Z5279,Z970,Z970⟩,⟨(R u107 Z1815 107),(R Z6106 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2731,(R (R Z7133 u54 54) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z276,Z4827,Z276,Z276⟩,⟨Z1095,(R Z5426 u48 48),Z1095,Z1095⟩,⟨Z2041,(R Z6312 u92 92),Z2041,Z2041⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7593 u54 54) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z402,(R Z4988 u60 60),Z402,Z402⟩,⟨Z1207,Z5599,Z1207,Z1207⟩,⟨(R u107 Z2238 107),Z6522,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3545⟩,⟨⟨Z724,(R (R Z5124 u60 60) u78 78),Z724,Z724⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5827 u63 63),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u113 Z2513 113),(R Z6842 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4674 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R Z5324 u60 60),Z995,Z995⟩,⟨Z1876,Z6150,Z1876,Z1876⟩,⟨(R Z2834 u120 120),(R Z7287 u54 54),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z329,Z4870,Z329,Z329⟩,⟨Z1131,Z5457,Z1131,Z1131⟩,⟨Z2076,(R Z6364 u92 92),Z2076,Z2076⟩,⟨Z3318,(R (R Z7812 u54 54) u95 95),Z3318,Z3318⟩⟩,⟨⟨Z499,Z5030,Z499,Z499⟩,⟨(R Z1249 u120 120),(R Z5653 u32 32),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u107 Z2278 107),(R Z6620 u95 95),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3608⟩,⟨⟨Z813,(R (R (R Z5152 u32 32) u48 48) u78 78),Z813,Z813⟩,⟨Z1477,Z5974,Z1477,Z1477⟩,⟨(R u113 Z2552 113),(R Z6885 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4244 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z898,(R Z5203 u48 48),Z898,Z898⟩,⟨Z1586,(R Z6022 u58 58),Z1586,Z1586⟩,⟨Z2626,(R Z6942 u54 54),Z2626,Z2626⟩⟩,⟨⟨Z186,(R (R Z4765 u60 60) u78 78),Z186,Z186⟩,⟨Z1025,(R Z5368 u48 48),Z1025,Z1025⟩,⟨(R (R Z1964 u46 46) u54 54),Z6222,(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,⟨Z2942,Z7429,Z2942,Z2942⟩⟩,⟨⟨Z356,(R (R Z4920 u63 63) u78 78),Z356,Z356⟩,⟨Z1158,(R (R Z5507 u60 60) u63 63),Z1158,Z1158⟩,⟨(R (R Z2176 u46 46) u58 58),Z6426,(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,Z3418⟩,⟨⟨(R u107 Z557 107),(R Z5079 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1306,(R Z5740 u60 60),Z1306,Z1306⟩,⟨(R u109 Z2357 109),(R Z6727 u54 54),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,Z5240,Z933,Z933⟩,⟨Z1754,(R Z6070 u95 95),Z1754,Z1754⟩,⟨Z2681,(R (R Z7012 u54 54) u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z4799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1070,(R Z5402 u63 63),Z1070,Z1070⟩,⟨Z1993,(R Z6274 u16 16),Z1993,Z1993⟩,⟨(R u107 Z3031 107),(R Z7526 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z387,Z4952,Z387,Z387⟩,⟨Z1181,Z5560,Z1181,Z1181⟩,⟨(R u43 Z2225 43),Z6472,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3491⟩,⟨⟨(R u45 Z622 45),(R (R Z5097 u48 48) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z5782 u32 32) u48 48) u63 63),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u49 Z2490 49),Z6788,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4586 u32 32) u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z5295 u60 60),Z982,Z982⟩,⟨(R u107 Z1828 107),Z6114,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7163 u54 54),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z292,(R Z4848 u63 63),Z292,Z292⟩,⟨(R u30 Z1100 30),(R Z5433 u32 32),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2047,Z6330,Z2047,Z2047⟩,⟨(R u109 Z3143 109),(R Z7627 u54 54),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5002 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1220 56),(R Z5603 u48 48),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2244 43),(R Z6546 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3555⟩,⟨⟨(R Z749 u16 16),(R Z5130 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1415,(R (R Z5846 u48 48) u63 63),Z1415,Z1415⟩,⟨(R u113 Z2517 113),(R (R Z6846 u58 58) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4700 u48 48) u60 60),Z141,Z141⟩,⟨Z999,Z5329,Z999,Z999⟩,⟨Z1882,Z6158,Z1882,Z1882⟩,⟨(R Z2838 u120 120),(R (R Z7339 u16 16) u54 54),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z336,(R Z4880 u60 60),Z336,Z336⟩,⟨Z1140,(R Z5463 u63 63),Z1140,Z1140⟩,⟨Z2084,Z6378,Z2084,Z2084⟩,⟨Z3326,(R (R Z7844 u54 54) u58 58),Z3326,Z3326⟩⟩,⟨⟨(R Z506 u78 78),(R Z5046 u63 63),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1253 u120 120),(R Z5660 u60 60),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6640 u54 54),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3632⟩,⟨⟨Z823,(R (R Z5164 u63 63) u78 78),Z823,Z823⟩,⟨(R (R Z1514 u94 94) u95 95),Z5982,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u113 Z2556 113),Z6890,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4342,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,Z5209,Z907,Z907⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),(R Z6038 u16 16),(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨Z2662,Z6959,Z2662,Z2662⟩⟩,⟨⟨Z190,(R Z4774 u32 32),Z190,Z190⟩,⟨(R Z1036 u92 92),(R (R Z5377 u32 32) u48 48),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1970,(R Z6238 u16 16),Z1970,Z1970⟩,⟨Z2986,(R Z7448 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z366,Z4930,Z366,Z366⟩,⟨Z1162,(R Z5520 u63 63),Z1162,Z1162⟩,⟨Z2200,(R Z6434 u54 54),Z2200,Z2200⟩,Z3439⟩,⟨⟨Z567,(R (R Z5083 u48 48) u78 78),Z567,Z567⟩,⟨Z1310,(R Z5755 u32 32),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6744 u54 54),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4536 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z957,(R Z5257 u63 63),Z957,Z957⟩,⟨Z1775,Z6082,Z1775,Z1775⟩,⟨(R u113 Z2712 113),(R Z7031 u54 54),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,(R Z4810 u60 60),Z247,Z247⟩,⟨Z1077,(R (R Z5416 u60 60) u63 63),Z1077,Z1077⟩,⟨Z2008,(R (R Z6286 u16 16) u58 58),Z2008,Z2008⟩,⟨(R u107 Z3041 107),(R (R Z7544 u58 58) u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z392,(R Z4961 u48 48),Z392,Z392⟩,⟨Z1190,(R Z5576 u63 63),Z1190,Z1190⟩,⟨(R u107 Z2229 107),Z6482,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3500⟩,⟨⟨(R u109 Z659 109),(R (R Z5105 u32 32) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1361,(R Z5791 u48 48),Z1361,Z1361⟩,⟨(R u49 Z2496 49),Z6800,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4620 u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R (R Z5304 u48 48) u60 60),Z986,Z986⟩,⟨Z1853,Z6122,Z1853,Z1853⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7192 u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4858 u63 63),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1107,(R Z5442 u63 63),Z1107,Z1107⟩,⟨Z2053,Z6338,Z2053,Z2053⟩,⟨(R u109 Z3151 109),(R Z7678 u54 54),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z472,(R Z5011 u63 63),Z472,Z472⟩,⟨Z1230,(R (R Z5612 u32 32) u48 48),Z1230,Z1230⟩,⟨(R u107 Z2270 107),(R (R Z6556 u54 54) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3582⟩,⟨⟨(R Z773 u95 95),(R (R Z5138 u32 32) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1434 u32 32),(R (R (R Z5867 u48 48) u60 60) u63 63),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2521 113),Z6866,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4082 u32 32)⟩⟩,⟨⟨⟨Z161,Z4735,Z161,Z161⟩,⟨Z1003,(R Z5339 u63 63),Z1003,Z1003⟩,⟨Z1887,Z6178,Z1887,Z1887⟩,⟨(R u56 Z2847 56),Z7399,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z343,(R Z4893 u63 63),Z343,Z343⟩,⟨(R Z1146 u94 94),(R Z5478 u60 60),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2093,(R Z6386 u54 54),Z2093,Z2093⟩,Z3357⟩,⟨⟨(R Z511 u78 78),(R Z5058 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1276,(R Z5692 u63 63),Z1276,Z1276⟩,⟨(R u109 Z2317 109),(R Z6674 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3652⟩,⟨⟨(R Z827 u78 78),(R Z5172 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1518 u95 95),(R Z5992 u92 92),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2575,Z6898,Z2575,Z2575⟩,(R (R Z4150 u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4420 u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R Z5219 u60 60),Z923,Z923⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),Z6048,(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨Z2669,Z6966,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z4785,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u92 92),Z5384,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1982,(R Z6246 u16 16),Z1982,Z1982⟩,⟨(R Z2993 u126 126),(R Z7475 u54 54),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4940,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1166,(R Z5531 u63 63),Z1166,Z1166⟩,⟨Z2204,(R Z6442 u58 58),Z2204,Z2204⟩,Z3458⟩,⟨⟨(R Z590 u16 16),(R Z5089 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1319 30),(R (R Z5765 u32 32) u60 60),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6760 u54 54),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,(R Z5267 u63 63),Z962,Z962⟩,⟨Z1780,Z6090,Z1780,Z1780⟩,⟨(R u113 Z2719 113),Z7069,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,(R Z4821 u48 48),Z267,Z267⟩,⟨Z1090,(R Z5421 u32 32),Z1090,Z1090⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨Z3047,(R Z7561 u54 54),Z3047,Z3047⟩⟩,⟨⟨Z396,(R Z4976 u60 60),Z396,Z396⟩,⟨Z1197,Z5587,Z1197,Z1197⟩,⟨(R u107 Z2234 107),(R Z6494 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3519⟩,⟨⟨(R Z665 u78 78),(R (R Z5112 u60 60) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1385,(R (R Z5815 u60 60) u63 63),Z1385,Z1385⟩,⟨(R u113 Z2509 113),(R Z6814 u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4648 u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z5314,Z991,Z991⟩,⟨Z1863,(R Z6132 u92 92),Z1863,Z1863⟩,⟨Z2828,(R Z7238 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z308,(R (R Z4865 u32 32) u60 60),Z308,Z308⟩,⟨Z1124,(R Z5451 u60 60),Z1124,Z1124⟩,⟨(R u56 Z2061 56),Z6354,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7708 u54 54) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z484,(R (R Z5020 u32 32) u63 63),Z484,Z484⟩,⟨Z1238,Z5626,Z1238,Z1238⟩,⟨(R u107 Z2274 107),(R Z6612 u95 95),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3601⟩,⟨⟨Z809,(R (R Z5145 u60 60) u78 78),Z809,Z809⟩,⟨Z1466,Z5962,Z1466,Z1466⟩,⟨(R u49 Z2532 49),(R Z6872 u58 58),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4098⟩⟩,⟨⟨⟨Z174,(R Z4748 u60 60),Z174,Z174⟩,⟨Z1007,(R Z5349 u60 60),Z1007,Z1007⟩,⟨(R u45 Z1892 45),Z6190,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7407 u54 54),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z347,(R Z4905 u78 78),Z347,Z347⟩,⟨Z1150,(R Z5487 u63 63),Z1150,Z1150⟩,⟨(R Z2100 u120 120),Z6402,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3378⟩,⟨⟨(R u43 Z531 43),(R (R Z5070 u60 60) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1286,(R (R Z5706 u60 60) u63 63),Z1286,Z1286⟩,⟨(R u109 Z2322 109),(R Z6682 u58 58),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3671⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5182 u63 63) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z6006,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u113 Z2603 113),(R Z6926 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4172 u48 48) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4212,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5195,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u30 Z1540 30) u32 32),(R Z6014 u54 54),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨(R u113 Z2614 113),(R Z6938 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,(R Z4757 u78 78),Z181,Z181⟩,⟨Z1019,(R Z5360 u60 60),Z1019,Z1019⟩,⟨Z1943,Z6214,Z1943,Z1943⟩,⟨(R u113 Z2930 113),(R Z7419 u54 54),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z352,(R Z4915 u78 78),Z352,Z352⟩,⟨Z1155,(R Z5498 u63 63),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6418 u95 95),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3399⟩,⟨⟨(R u107 Z551 107),(R Z5076 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1302,(R (R Z5714 u32 32) u60 60),Z1302,Z1302⟩,⟨(R u109 Z2327 109),Z6714,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4512 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R Z5234 u63 63),Z930,Z930⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6058,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2677 u120 120),(R Z6978 u54 54),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4794 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,(R Z5396 u63 63),Z1065,Z1065⟩,⟨Z1990,(R Z6266 u16 16),Z1990,Z1990⟩,⟨(R Z2998 u126 126),Z7507,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z384,Z4946,Z384,Z384⟩,⟨Z1177,(R Z5544 u32 32),Z1177,Z1177⟩,⟨(R u43 Z2216 43),(R Z6464 u95 95),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3467⟩,⟨⟨(R Z615 u92 92),(R Z5094 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1343,(R (R Z5776 u32 32) u60 60),Z1343,Z1343⟩,⟨(R Z2484 u128 128),Z6780,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4568 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5282 u60 60),Z971,Z971⟩,⟨(R u107 Z1818 107),(R Z6108 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2770,(R Z7149 u95 95),Z2770,Z2770⟩⟩,⟨⟨Z283,(R Z4828 u32 32),Z283,Z283⟩,⟨Z1096,(R Z5428 u60 60),Z1096,Z1096⟩,⟨Z2043,(R Z6318 u95 95),Z2043,Z2043⟩,⟨(R Z3102 u92 92),(R (R Z7608 u54 54) u95 95),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4990 u63 63),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1208 56),Z5600,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u107 Z2239 107),(R (R Z6538 u92 92) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3546⟩,⟨⟨(R Z746 u16 16),(R (R Z5126 u63 63) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z5831 u48 48) u63 63),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u113 Z2514 113),(R Z6843 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4676 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,(R Z5326 u63 63),Z996,Z996⟩,⟨Z1877,Z6152,Z1877,Z1877⟩,⟨(R Z2835 u120 120),(R (R Z7288 u54 54) u58 58),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z332,(R Z4873 u60 60),Z332,Z332⟩,⟨Z1133,Z5458,Z1133,Z1133⟩,⟨Z2077,(R Z6370 u95 95),Z2077,Z2077⟩,⟨Z3320,(R Z7819 u54 54),Z3320,Z3320⟩⟩,⟨⟨Z500,(R Z5033 u60 60),Z500,Z500⟩,⟨(R Z1250 u120 120),Z5655,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 Z2306 45),(R (R Z6622 u58 58) u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3609⟩,⟨⟨Z820,(R (R (R Z5154 u32 32) u60 60) u78 78),Z820,Z820⟩,⟨Z1509,Z5976,Z1509,Z1509⟩,⟨(R u113 Z2553 113),Z6886,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4128 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4252 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R Z5205 u60 60),Z904,Z904⟩,⟨Z1589,Z6032,Z1589,Z1589⟩,⟨Z2628,Z6943,Z2628,Z2628⟩⟩,⟨⟨Z187,(R (R Z4767 u63 63) u78 78),Z187,Z187⟩,⟨Z1027,(R Z5370 u60 60),Z1027,Z1027⟩,⟨(R Z1965 u46 46),(R Z6226 u58 58),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2975,(R Z7430 u54 54),Z2975,Z2975⟩⟩,⟨⟨Z359,Z4921,Z359,Z359⟩,⟨Z1159,Z5509,Z1159,Z1159⟩,⟨(R Z2177 u46 46),Z6428,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3432⟩,⟨⟨(R u107 Z558 107),(R Z5080 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1307,(R Z5742 u63 63),Z1307,Z1307⟩,⟨(R u109 Z2360 109),Z6728,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R Z5246 u63 63),Z934,Z934⟩,⟨Z1755,(R Z6072 u95 95),Z1755,Z1755⟩,⟨(R u49 Z2694 49),(R Z7018 u54 54),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1071,(R Z5405 u60 60),Z1071,Z1071⟩,⟨Z1994,(R (R Z6278 u16 16) u54 54),Z1994,Z1994⟩,⟨(R u107 Z3033 107),(R (R Z7527 u54 54) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z389,Z4953,Z389,Z389⟩,⟨Z1184,(R Z5569 u60 60),Z1184,Z1184⟩,⟨(R u107 Z2226 107),Z6476,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3493⟩,⟨⟨(R u45 Z628 45),(R (R Z5099 u60 60) u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5787 u32 32) u60 60) u63 63),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u49 Z2491 49),(R Z6789 u54 54),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4588 u32 32) u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R Z5297 u63 63),Z983,Z983⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨(R Z2783 u120 120),(R Z7167 u54 54),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4849 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1101,Z5434,Z1101,Z1101⟩,⟨Z2048,Z6332,Z2048,Z2048⟩,⟨(R u109 Z3145 109),(R (R Z7628 u54 54) u58 58),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z449 65),Z5003,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1222 u32 32),(R Z5605 u60 60),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2246 43),(R Z6550 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3557⟩,⟨⟨Z750,(R (R Z5133 u48 48) u78 78),Z750,Z750⟩,⟨Z1416,(R (R Z5854 u48 48) u60 60),Z1416,Z1416⟩,⟨(R u113 Z2518 113),(R Z6857 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4062⟩⟩,⟨⟨⟨Z158,(R (R Z4708 u48 48) u63 63),Z158,Z158⟩,⟨Z1000,(R Z5330 u32 32),Z1000,Z1000⟩,⟨Z1884,Z6160,Z1884,Z1884⟩,⟨Z2839,(R (R (R Z7358 u16 16) u54 54) u92 92),Z2839,Z2839⟩⟩,⟨⟨Z340,(R Z4886 u60 60),Z340,Z340⟩,⟨(R Z1142 u94 94),(R (R Z5470 u32 32) u60 60),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2086,Z6380,Z2086,Z2086⟩,⟨Z3339,(R (R Z7849 u54 54) u58 58),Z3339,Z3339⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z5050 u48 48) u63 63),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,(R Z5662 u63 63),Z1254,Z1254⟩,⟨(R u109 Z2314 109),(R Z6658 u54 54),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633⟩,⟨⟨(R Z824 u78 78),(R Z5166 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5984,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u113 Z2557 113),(R Z6893 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5211,Z908,Z908⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R Z6040 u16 16),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2663,(R Z6961 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z192,(R Z4781 u60 60),Z192,Z192⟩,⟨(R Z1037 u92 92),(R (R Z5379 u32 32) u60 60),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1973,(R Z6240 u16 16),Z1973,Z1973⟩,⟨Z2987,(R (R Z7449 u54 54) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z372,(R Z4934 u60 60),Z372,Z372⟩,⟨Z1163,Z5521,Z1163,Z1163⟩,⟨Z2201,(R Z6436 u54 54),Z2201,Z2201⟩,Z3451⟩,⟨⟨Z579,(R (R Z5085 u60 60) u78 78),Z579,Z579⟩,⟨(R u30 Z1312 30),(R (R Z5758 u32 32) u60 60),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6746 u58 58),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4544 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5258 u32 32),Z958,Z958⟩,⟨Z1776,Z6084,Z1776,Z1776⟩,⟨(R u113 Z2713 113),(R (R Z7032 u54 54) u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,(R Z4812 u63 63),Z261,Z261⟩,⟨Z1083,Z5418,Z1083,Z1083⟩,⟨Z2017,(R (R Z6288 u16 16) u58 58),Z2017,Z2017⟩,⟨(R u107 Z3042 107),Z7549,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z393,(R Z4963 u60 60),Z393,Z393⟩,⟨Z1193,(R (R Z5578 u48 48) u60 60),Z1193,Z1193⟩,⟨(R u107 Z2230 107),Z6484,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3501⟩,⟨⟨(R u109 Z660 109),(R Z5108 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1362,(R Z5804 u60 60),Z1362,Z1362⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4626,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R (R Z5306 u48 48) u63 63),Z988,Z988⟩,⟨Z1856,Z6124,Z1856,Z1856⟩,⟨Z2787,Z7199,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),(R Z4859 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1109 30),Z5443,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u56 Z2055 56),Z6340,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3153 u126 126),(R Z7682 u54 54),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z475,(R Z5012 u32 32),Z475,Z475⟩,⟨Z1232,(R (R Z5614 u32 32) u60 60),Z1232,Z1232⟩,⟨(R u107 Z2271 107),(R Z6558 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3585⟩,⟨⟨(R Z774 u95 95),(R Z5140 u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R (R Z1435 u32 32) u60 60),Z5954,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2522,Z6869,Z2522,Z2522⟩,(R Z4084 u32 32)⟩⟩,⟨⟨⟨Z164,Z4743,Z164,Z164⟩,⟨Z1004,(R Z5342 u32 32),Z1004,Z1004⟩,⟨Z1888,Z6182,Z1888,Z1888⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7401 u92 92),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z344,(R (R Z4895 u48 48) u60 60),Z344,Z344⟩,⟨(R Z1147 u94 94),(R Z5480 u63 63),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2096 u120 120),(R Z6388 u54 54),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3372⟩,⟨⟨Z512,(R Z5059 u78 78),Z512,Z512⟩,⟨Z1278,(R Z5695 u60 60),Z1278,Z1278⟩,⟨(R u109 Z2318 109),(R Z6676 u54 54),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3653⟩,⟨⟨Z828,(R (R Z5177 u63 63) u78 78),Z828,Z828⟩,⟨(R u30 Z1525 30),(R Z5998 u95 95),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2579 49),Z6903,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4152 u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4426,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5221 u63 63),Z924,Z924⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z6050,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2670,(R Z6967 u54 54),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),Z4786,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1041 u92 92),(R Z5387 u60 60),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1985,(R Z6248 u16 16),Z1985,Z1985⟩,⟨(R Z2994 u126 126),Z7476,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z380,Z4941,Z380,Z380⟩,⟨Z1167,(R Z5532 u32 32),Z1167,Z1167⟩,⟨Z2205,Z6450,Z2205,Z2205⟩,Z3460⟩,⟨⟨Z592,(R Z5090 u78 78),Z592,Z592⟩,⟨Z1321,(R (R Z5767 u32 32) u63 63),Z1321,Z1321⟩,⟨Z2476,Z6761,Z2476,Z2476⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4558 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,(R Z5270 u32 32),Z967,Z967⟩,⟨Z1781,Z6092,Z1781,Z1781⟩,⟨(R u113 Z2720 113),(R Z7078 u54 54),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z268,(R Z4823 u60 60),Z268,Z268⟩,⟨Z1091,Z5422,Z1091,Z1091⟩,⟨Z2028,Z6300,Z2028,Z2028⟩,⟨Z3080,Z7573,Z3080,Z3080⟩⟩,⟨⟨Z397,(R Z4978 u63 63),Z397,Z397⟩,⟨(R Z1198 u95 95),Z5591,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u107 Z2235 107),(R Z6502 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3521⟩,⟨⟨(R u30 Z677 30),(R (R Z5114 u63 63) u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1400,Z5817,Z1400,Z1400⟩,⟨(R u113 Z2510 113),Z6823,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4010 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4650,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5315,Z992,Z992⟩,⟨Z1866,(R Z6138 u95 95),Z1866,Z1866⟩,⟨Z2830,(R Z7246 u58 58),Z2830,Z2830⟩⟩,⟨⟨Z309,(R (R Z4867 u32 32) u63 63),Z309,Z309⟩,⟨Z1125,(R Z5453 u63 63),Z1125,Z1125⟩,⟨Z2062,Z6356,Z2062,Z2062⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z7744 u54 54) u92 92) u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z488,Z5023,Z488,Z488⟩,⟨Z1239,(R (R Z5644 u48 48) u60 60),Z1239,Z1239⟩,⟨(R u107 Z2275 107),(R (R Z6614 u54 54) u95 95),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3602⟩,⟨⟨Z810,(R (R Z5147 u63 63) u78 78),Z810,Z810⟩,⟨(R u30 Z1467 30),(R Z5966 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u113 Z2549 113),(R Z6874 u54 54),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z4112 u60 60)⟩⟩,⟨⟨⟨Z175,(R Z4750 u63 63),Z175,Z175⟩,⟨Z1008,(R Z5351 u63 63),Z1008,Z1008⟩,⟨(R u109 Z1918 109),(R Z6194 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2859 56),Z7411,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z348,(R Z4906 u78 78),Z348,Z348⟩,⟨Z1151,(R Z5489 u48 48),Z1151,Z1151⟩,⟨(R Z2101 u120 120),Z6404,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3392⟩,⟨⟨(R u107 Z542 107),(R (R Z5072 u63 63) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1287,(R Z5708 u32 32),Z1287,Z1287⟩,⟨(R u109 Z2323 109),(R Z6690 u54 54),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5184 u48 48) u60 60) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z6007,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u113 Z2604 113),(R (R Z6928 u16 16) u54 54),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4180 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4214 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5196,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R Z6016 u54 54),Z1583,Z1583⟩,⟨(R u113 Z2616 113),Z6940,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z184,(R (R Z4758 u32 32) u78 78),Z184,Z184⟩,⟨Z1021,(R Z5362 u63 63),Z1021,Z1021⟩,⟨Z1950,(R Z6218 u54 54),Z1950,Z1950⟩,⟨(R u113 Z2934 113),Z7420,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,(R (R Z4916 u48 48) u78 78),Z353,Z353⟩,⟨Z1156,(R (R Z5500 u48 48) u60 60),Z1156,Z1156⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6420 u95 95),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3412⟩,⟨⟨(R u107 Z554 107),(R Z5077 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1304,(R (R Z5716 u32 32) u63 63),Z1304,Z1304⟩,⟨(R u109 Z2328 109),Z6716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3688⟩⟩,⟨⟨⟨Z35,(R Z4514 u32 32),Z35,Z35⟩,⟨Z931,Z5235,Z931,Z931⟩,⟨Z1731,(R Z6062 u92 92),Z1731,Z1731⟩,⟨(R Z2679 u120 120),(R (R Z6997 u54 54) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4796 u60 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1067,(R Z5398 u48 48),Z1067,Z1067⟩,⟨Z1991,(R Z6270 u16 16),Z1991,Z1991⟩,⟨Z2999,(R Z7512 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z385,(R Z4949 u60 60),Z385,Z385⟩,⟨Z1178,(R (R Z5548 u32 32) u60 60),Z1178,Z1178⟩,⟨(R u43 Z2219 43),Z6466,(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3488⟩,⟨⟨(R Z616 u92 92),(R Z5095 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1353,(R (R Z5778 u32 32) u63 63),Z1353,Z1353⟩,⟨(R Z2485 u128 128),(R Z6783 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4572 u32 32) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5286,Z980,Z980⟩,⟨(R u107 Z1819 107),Z6110,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2779,Z7155,Z2779,Z2779⟩⟩,⟨⟨Z285,(R Z4837 u63 63),Z285,Z285⟩,⟨(R u30 Z1097 30),(R Z5430 u63 63),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2044,(R Z6320 u95 95),Z2044,Z2044⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7619 u54 54),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4999 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1211 56),Z5601,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u107 Z2240 107),(R (R Z6540 u92 92) u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3547⟩,⟨⟨(R Z747 u16 16),(R Z5127 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1410 u92 92),(R Z5840 u60 60),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z6844 u54 54) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4040 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4684 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z5327,Z997,Z997⟩,⟨Z1879,(R Z6154 u54 54),Z1879,Z1879⟩,⟨(R Z2836 u120 120),(R (R Z7303 u16 16) u54 54),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z334,(R Z4875 u63 63),Z334,Z334⟩,⟨Z1134,(R Z5459 u48 48),Z1134,Z1134⟩,⟨Z2080,(R Z6372 u95 95),Z2080,Z2080⟩,⟨Z3321,(R Z7827 u54 54),Z3321,Z3321⟩⟩,⟨⟨Z501,(R Z5039 u60 60),Z501,Z501⟩,⟨(R Z1251 u120 120),Z5657,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2308 45),(R (R Z6624 u58 58) u95 95),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3610⟩,⟨⟨Z821,(R (R (R Z5156 u32 32) u63 63) u78 78),Z821,Z821⟩,⟨Z1510,Z5978,Z1510,Z1510⟩,⟨(R u113 Z2554 113),Z6887,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R Z5207 u63 63),Z905,Z905⟩,⟨(R (R Z1594 u32 32) u63 63),Z6034,(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u56 Z2647 56),(R Z6955 u54 54),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z188,Z4771,Z188,Z188⟩,⟨Z1028,(R Z5372 u63 63),Z1028,Z1028⟩,⟨(R (R Z1967 u46 46) u54 54),(R Z6234 u16 16),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,⟨Z2976,(R Z7434 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z363,Z4923,Z363,Z363⟩,⟨Z1160,Z5510,Z1160,Z1160⟩,⟨(R (R Z2178 u46 46) u58 58),Z6430,(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,Z3433⟩,⟨⟨Z559,(R Z5081 u78 78),Z559,Z559⟩,⟨(R u30 Z1308 30),(R (R Z5744 u48 48) u60 60),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6738 u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4532,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R Z5248 u32 32),Z936,Z936⟩,⟨Z1756,Z6076,Z1756,Z1756⟩,⟨(R u49 Z2700 49),(R Z7023 u54 54),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4802,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1072,(R (R Z5409 u48 48) u60 60),Z1072,Z1072⟩,⟨Z1995,(R Z6282 u16 16),Z1995,Z1995⟩,⟨(R u107 Z3035 107),(R (R Z7529 u58 58) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z390,Z4955,Z390,Z390⟩,⟨Z1186,(R Z5571 u63 63),Z1186,Z1186⟩,⟨(R u107 Z2227 107),(R Z6478 u54 54),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3495⟩,⟨⟨(R u45 Z634 45),(R (R Z5101 u63 63) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5789,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u49 Z2492 49),(R Z6796 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4598,Z88,Z88⟩,⟨Z984,(R Z5300 u60 60),Z984,Z984⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7184 u16 16) u54 54),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4851,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1103 30),Z5435,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2049,(R Z6334 u54 54),Z2049,Z2049⟩,⟨(R u109 Z3147 109),(R Z7647 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z459,(R Z5007 u48 48),Z459,Z459⟩,⟨Z1228,(R Z5609 u32 32),Z1228,Z1228⟩,⟨(R u43 Z2251 43),(R Z6552 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3575⟩,⟨⟨Z755,(R (R Z5135 u60 60) u78 78),Z755,Z755⟩,⟨Z1421,(R (R Z5856 u48 48) u63 63),Z1421,Z1421⟩,⟨(R u113 Z2519 113),Z6863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4064⟩⟩,⟨⟨⟨Z159,(R (R Z4728 u60 60) u63 63),Z159,Z159⟩,⟨Z1001,Z5333,Z1001,Z1001⟩,⟨Z1885,(R Z6170 u16 16),Z1885,Z1885⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z7379 u16 16) u54 54),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z341,(R Z4889 u48 48),Z341,Z341⟩,⟨(R Z1143 u94 94),(R (R Z5472 u32 32) u63 63),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2088,Z6382,Z2088,Z2088⟩,Z3351⟩,⟨⟨(R Z508 u78 78),(R (R Z5055 u60 60) u63 63),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1255,(R (R Z5669 u32 32) u60 60),Z1255,Z1255⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3635⟩,⟨⟨(R Z825 u78 78),(R (R Z5169 u60 60) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5986,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u113 Z2558 113),Z6895,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4350 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,(R Z5212 u32 32),Z920,Z920⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),Z6044,(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2664,(R Z6963 u95 95),Z2664,Z2664⟩⟩,⟨⟨Z193,(R Z4783 u63 63),Z193,Z193⟩,⟨Z1038,(R (R Z5381 u32 32) u63 63),Z1038,Z1038⟩,⟨Z1979,(R Z6242 u16 16),Z1979,Z1979⟩,⟨Z2988,(R (R Z7451 u58 58) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z377 u16 16),(R Z4936 u63 63),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1164,(R Z5522 u32 32),Z1164,Z1164⟩,⟨Z2202,Z6438,Z2202,Z2202⟩,Z3452⟩,⟨⟨(R Z587 u16 16),(R (R Z5087 u63 63) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1313 30),(R (R Z5760 u32 32) u63 63),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6757,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4552 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,Z5262,Z959,Z959⟩,⟨Z1778,(R Z6086 u54 54),Z1778,Z1778⟩,⟨(R u113 Z2714 113),(R Z7049 u54 54),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z262,Z4813,Z262,Z262⟩,⟨Z1084,Z5419,Z1084,Z1084⟩,⟨Z2018,Z6294,Z2018,Z2018⟩,⟨(R u107 Z3044 107),Z7554,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z394,(R Z4965 u63 63),Z394,Z394⟩,⟨(R Z1195 u95 95),(R (R Z5580 u48 48) u63 63),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u107 Z2232 107),(R Z6486 u58 58),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3503⟩,⟨⟨(R u109 Z663 109),(R Z5109 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1365,(R Z5806 u63 63),Z1365,Z1365⟩,⟨(R u113 Z2507 113),(R Z6802 u54 54),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R (R Z5311 u60 60) u63 63),Z989,Z989⟩,⟨Z1858,Z6126,Z1858,Z1858⟩,⟨(R u56 Z2797 56),(R Z7200 u58 58),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4861 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1112 30),(R Z5444 u32 32),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2056,Z6350,Z2056,Z2056⟩,⟨Z3248,(R (R Z7683 u54 54) u58 58),Z3248,Z3248⟩⟩,⟨⟨Z478,(R Z5015 u32 32),Z478,Z478⟩,⟨Z1233,(R (R Z5616 u32 32) u63 63),Z1233,Z1233⟩,⟨(R u107 Z2272 107),(R Z6560 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3586⟩,⟨⟨(R Z776 u95 95),(R Z5142 u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1438 u32 32) u60 60),Z5956,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u49 Z2525 49),(R Z6870 u54 54),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4088⟩⟩,⟨⟨⟨Z165,Z4745,Z165,Z165⟩,⟨Z1005,Z5343,Z1005,Z1005⟩,⟨Z1889,Z6186,Z1889,Z1889⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7403 u95 95),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z345,(R (R Z4897 u48 48) u63 63),Z345,Z345⟩,⟨Z1148,Z5482,Z1148,Z1148⟩,⟨(R Z2098 u120 120),Z6390,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3373⟩,⟨⟨(R u43 Z519 43),(R Z5066 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1281,(R (R Z5699 u48 48) u60 60),Z1281,Z1281⟩,⟨(R u109 Z2320 109),Z6678,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3654⟩,⟨⟨(R Z829 u78 78),(R (R Z5178 u48 48) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z6000 u95 95),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u49 Z2588 49),Z6910,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z925,Z5222,Z925,Z925⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6052,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2674,Z6968,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z206 1),Z4790,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,(R Z5389 u63 63),Z1042,Z1042⟩,⟨Z1987,(R (R Z6254 u16 16) u92 92),Z1987,Z1987⟩,⟨(R Z2995 u126 126),(R Z7479 u54 54),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z381,Z4943,Z381,Z381⟩,⟨Z1168,Z5536,Z1168,Z1168⟩,⟨Z2206,(R Z6454 u92 92),Z2206,Z2206⟩,Z3462⟩,⟨⟨Z602,(R Z5091 u78 78),Z602,Z602⟩,⟨(R u30 Z1324 30),(R Z5768 u32 32),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2479,(R Z6773 u16 16),Z2479,Z2479⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4560 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z968,(R (R Z5274 u32 32) u60 60),Z968,Z968⟩,⟨Z1782,(R Z6094 u58 58),Z1782,Z1782⟩,⟨(R u113 Z2725 113),(R Z7087 u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z270,(R Z4825 u63 63),Z270,Z270⟩,⟨Z1093,Z5423,Z1093,Z1093⟩,⟨Z2032,Z6304,Z2032,Z2032⟩,⟨(R Z3099 u128 128),(R Z7574 u54 54),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z398,Z4980,Z398,Z398⟩,⟨(R Z1200 u95 95),(R Z5595 u60 60),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u107 Z2236 107),(R Z6504 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3522⟩,⟨⟨(R u30 Z688 30),(R (R Z5117 u32 32) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1401,(R Z5823 u48 48),Z1401,Z1401⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z4012 u32 32)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4664 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5316,Z993,Z993⟩,⟨Z1869,(R Z6140 u95 95),Z1869,Z1869⟩,⟨Z2831,(R (R Z7255 u58 58) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z310,Z4868,Z310,Z310⟩,⟨Z1127,(R Z5454 u32 32),Z1127,Z1127⟩,⟨(R u56 Z2065 56),Z6358,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z3262 u95 95) u128 128),(R (R Z7759 u54 54) u92 92),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨Z489,(R Z5026 u60 60),Z489,Z489⟩,⟨Z1241,(R (R Z5646 u48 48) u63 63),Z1241,Z1241⟩,⟨(R u107 Z2276 107),(R (R Z6616 u54 54) u95 95),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3603⟩,⟨⟨Z811,(R (R Z5148 u32 32) u78 78),Z811,Z811⟩,⟨(R u30 Z1468 30),Z5970,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u113 Z2550 113),(R Z6878 u54 54),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4120 u63 63)⟩⟩,⟨⟨⟨Z176,(R Z4752 u78 78),Z176,Z176⟩,⟨Z1009,Z5352,Z1009,Z1009⟩,⟨(R u109 Z1924 109),(R Z6202 u95 95),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 (R Z2863 u54 54) 56),(R Z7413 u92 92),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z349,(R Z4910 u78 78),Z349,Z349⟩,⟨Z1152,(R Z5491 u60 60),Z1152,Z1152⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3393⟩,⟨⟨(R u107 Z545 107),(R Z5073 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1292,(R Z5709 u32 32),Z1292,Z1292⟩,⟨(R u109 Z2324 109),(R Z6692 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5186 u48 48) u63 63) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z6008,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4188 u63 63) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25420 ok25420)
