import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 16375513100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639725)) (node (node (lf 10268844169) (lf 10200834072) (lf 10268844169) (lf 10268844169)) (node (lf 64325524299797) (lf 138552693194836) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178546321) (lf 127554355527716) (lf 132505178546321) (lf 132505178546321)) (lf 141303419347177)) (node (node (lf 13959831688) (lf 1144024269602144328) (lf 13959831688) (lf 13959831688)) (node (lf 1548349) (lf 8855337980866691924032) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 17181409340) (lf 1007709) (lf 1007709)) (lf 17114833147)) (node (node (lf 999886538786652302) (lf 9371873810140984098832) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 2097375) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1153055660595642472) (lf 6778560549) (lf 6778560549)) (lf 1157564759124345024))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 116560312827956) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 114358739402766) (lf 44535523106831) (lf 44535523106831)) (lf 9298226494919463764140)) (node (node (lf 42334217707533) (lf 13087719478) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 7527082316872943042590) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 1153025969217847332) (lf 134704738771141) (lf 134704738771141)) (lf 16846315699)) (node (node (lf 117110136283283) (lf 5829855753602429288464) (lf 117110136283283) (lf 117110136283283)) (node (lf 1135012671898681516) (lf 8855365009061525962828) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1728667) (lf 130855843250256) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 846751500762972168) (lf 5302198343) (lf 5302198343)) (lf 16577798375) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 109964048269376) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297806) (lf 104463537258516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 1335392) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953510069) (lf 9298113863140357341214) (lf 12953510069) (lf 12953510069)) (node (lf 1777875) (lf 8560136018197622521894) (lf 1777875) (lf 1777875)) (lf 139104664576181)) (node (node (lf 10268893319) (lf 138548129792016) (lf 10268893319) (lf 10268893319)) (node (lf 106115691372703) (lf 1826828) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 9002947954557074407474) (lf 794719) (lf 794719)) (lf 139104664395965)) (node (node (lf 99517413499013) (lf 8855355973274968883224) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 17180983304) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282405043) (lf 139651399532616) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1153029266679037972) (lf 62128917192781) (lf 62128917192781)) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 12685041819) (lf 7600977391653600460852) (lf 12685041819) (lf 12685041819)) (node (lf 6510288981) (lf 103366038880306) (lf 6510288981) (lf 6510288981)) (lf 17114783987)) (node (node (lf 14563877013) (lf 7379562399781945344016) (lf 14563877013) (lf 14563877013)) (node (lf 1581121) (lf 1062972118612672548) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 8781695117560772362300) (lf 1892547) (lf 1892547)) (lf 141304358953151)) (node (node (lf 1908903) (lf 138549069316126) (lf 1908903) (lf 1908903)) (node (lf 8560262142083443753096) (lf 846766893925957644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15772246187) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 113261375242286) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1044938474622779404) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917)) (node (node (lf 1006739467) (lf 1135014318682636312) (lf 1006739467) (lf 1006739467)) (node (lf 12148170901) (lf 16912449632) (lf 12148170901) (lf 12148170901)) (node (lf 1080978823360086160) (lf 17181212708) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1153054011731837160)) (node (node (lf 12013707411) (lf 1135019269370642508) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810925) (lf 927847082797678656) (lf 68723570810925) (lf 68723570810925)) (node (lf 1007691) (lf 129755123646526) (lf 1007691) (lf 1007691)) (lf 17114816755)) (node (node (lf 8191210140077751713934) (lf 95667712540696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1004410481660166204) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3260675))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 129754989961386) (lf 138550545711156) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644900102929465358) (lf 17181032462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856929839)) (node (node (lf 9887797121270128132100) (lf 13087801408) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638307680295) (lf 7600923336363444011038) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 8707908128071660404772) (lf 134705007206549) (lf 134705007206549)) (lf 66528306159701)) (node (node (lf 810731505810817156) (lf 94567664025616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956087) (lf 116556286394452) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956932425629850) (lf 130857453863016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224768189)) (node (node (lf 1368227) (lf 711652310450946072) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 8707601867903835865096) (lf 13893181639) (lf 13893181639)) (lf 16040911015) (lf 3178789))) (node (node (node (lf 882795696851320965) (lf 3375481) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 131404458746023) (lf 12885688384) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523156041) (lf 130851816718356) (lf 44535523156041) (lf 44535523156041)) (lf 132507191861423)) (node (node (lf 113811198713999) (lf 16107724912) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953510041) (lf 810742498980167724) (lf 12953510041) (lf 12953510041)) (node (lf 1777815) (lf 103365502009386) (lf 1777815) (lf 1777815)) (lf 1135041812513980628)) (node (node (lf 10671546503) (lf 7379409277394614468624) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 116011630624780) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 1153052358436831282) (lf 1827023) (lf 1827023)) (lf 9445872513900345000124)) (node (node (lf 56628540203047) (lf 94568603549726) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 7674692286165279014920) (lf 128107132035271) (lf 128107132035271)) (lf 1080992019110461640) (lf 3506487))) (node (node (node (lf 9740205143287027277830) (lf 3408255) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308953267) (lf 13691191372) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 9003074038853966594068) (lf 53331750363153) (lf 53331750363153)) (lf 62129856913489)) (node (node (lf 1140973577) (lf 819754092724666420) (lf 1140973577) (lf 1140973577)) (node (lf 12819259563) (lf 7379562420672666271798) (lf 12819259563) (lf 12819259563)) (node (lf 6510288969) (lf 127555295051826) (lf 6510288969) (lf 6510288969)) (lf 16577781943)) (node (node (lf 2080595979) (lf 8855301925681393827856) (lf 2080595979) (lf 2080595979)) (node (lf 17248559295) (lf 14966669354) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 1153029269497610302) (lf 1990851) (lf 1990851)) (lf 9445881521099734106334)) (node (node (lf 1908873) (lf 100067101294636) (lf 1908873) (lf 1908873)) (node (lf 15772262603) (lf 11408850956) (lf 15772262603) (lf 15772262603)) (lf 68726792478797) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 11677925422) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 140753058463756) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605)) (node (node (lf 10403045515) (lf 13087522846) (lf 10403045515) (lf 10403045515)) (node (lf 134702322573461) (lf 139654083887216) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707)) (lf 1153054011597586640)) (node (node (lf 1220629) (lf 1144030864524427348) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 9372026958916594040896) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 114362363281476) (lf 1810635) (lf 1810635)) (lf 2056427)) (node (node (lf 4362330129) (lf 109961363914776) (lf 4362330129) (lf 4362330129)) (node (lf 117111747289221) (lf 140752455188542) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 34637770743847) (lf 112162400469046) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 7674584206371291693076) (lf 114912858300559) (lf 114912858300559)) (lf 62129856700463)) (node (node (lf 43432789811215) (lf 13691805772) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292339) (lf 900806793335734302) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406036) (lf 93469628776486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306045013)) (node (node (lf 954862087250813060) (lf 105562780467216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307647519) (lf 116007603634184) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389402717) (lf 134156257230956) (lf 8389402717) (lf 8389402717)) (lf 141304224719085)) (node (node (lf 10773348927599370608674) (lf 7527091320773662916632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13893165191) (lf 103363220307976) (lf 13893165191) (lf 13893165191)) (lf 1908841) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3473785) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 139650862661696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 7674647256766074994708) (lf 53331750412361) (lf 53331750412361)) (lf 140203773452463)) (node (node (lf 113810124955783) (lf 16913031292) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482905) (lf 864786794020339758) (lf 1482905) (lf 1482905)) (node (lf 1827015) (lf 127554758180906) (lf 1827015) (lf 1827015)) (lf 9298262528114529304756)) (node (node (lf 1253401) (lf 8855148803294062952464) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 17181696012) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 7674728343549600366652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087)) (node (node (lf 11745419399) (lf 105563719991326) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 1153024867827154952) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235) (lf 3375425))) (node (node (node (lf 10268778631) (lf 10939924496) (lf 10268778631) (lf 10268778631)) (node (lf 33538661834789) (lf 13825212494) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178595533) (lf 93469494558756) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662138960)) (node (node (lf 5435957261) (lf 1135007172595253302) (lf 5435957261) (lf 5435957261)) (node (lf 12013887643) (lf 7527172402059630149686) (lf 12013887643) (lf 12013887643)) (node (lf 5973286937) (lf 17181327410) (lf 5973286937) (lf 5973286937)) (lf 1693419988264583256)) (node (node (lf 1269907) (lf 8855337954478412857360) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 13154017348) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1153049061109858372) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054)) (node (node (lf 10994466657705893576714) (lf 113261241024556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 11945787404) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 105565196386356) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298815690) (lf 97866064740366) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9298240007368016167116)) (node (node (lf 13624500363) (lf 13087653934) (lf 13624500363) (lf 13624500363)) (node (lf 12148056213) (lf 6715398556030482104350) (lf 12148056213) (lf 12148056213)) (node (lf 64327135043605) (lf 8707709969688055742500) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 83418980840614172431630340) (lf 138551552344184) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980091053) (lf 927851480844189768) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 134153572876356) (lf 2056415) (lf 2056415)) (lf 68727329235005)) (node (node (lf 6509764625) (lf 10201333784) (lf 6509764625) (lf 6509764625)) (node (lf 8412634141899923931268) (lf 140753462091886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274535) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 131953610063926) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 93468420816916) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735787)) (node (node (lf 87420906365067) (lf 13826023502) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819292327) (lf 927828391100006430) (lf 12819292327) (lf 12819292327)) (node (lf 974937) (lf 134151559610406) (lf 974937) (lf 974937)) (lf 112434528969722038816768052)) (node (node (lf 3691241495) (lf 116557896908816) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 140751649439752) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 17181868148) (lf 14832804045) (lf 14832804045)) (lf 141304224653501)) (node (node (lf 12148121765) (lf 7600923333064909127704) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 127552476479496) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960349040712) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 13422559304) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 9002857866071852417044) (lf 62127843434513) (lf 62127843434513)) (lf 9372026984762366017710)) (node (node (lf 7600842263877932630150) (lf 918841536971112478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819341483) (lf 8855256909476329340980) (lf 12819341483) (lf 12819341483)) (node (lf 1630359) (lf 17181261866) (lf 1630359) (lf 1630359)) (lf 8523817079)) (node (node (lf 10330573011789929414664) (lf 9371729694952907980816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833775) (lf 140752454844436) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876163) (lf 1153029269363392572) (lf 1876163) (lf 1876163)) (lf 14093884494345342271550)) (node (node (lf 8486322024707295297670) (lf 116558836432926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 9932275724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846282987) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 918841536031588368) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987412517) (lf 139651802185806) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595473) (lf 103365099356196) (lf 132505178595473) (lf 132505178595473)) (lf 132507192107217)) (node (node (lf 114358941237384) (lf 918844288233209928) (lf 114358941237384) (lf 114358941237384)) (node (lf 1126004373065187482) (lf 7527172407557188288576) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 14564270233) (lf 127555966140476) (lf 14564270233) (lf 14564270233)) (lf 8523849851)) (node (node (lf 86441664369572064459407374) (lf 927820694518611984) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 15839518828) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1153051260938453072) (lf 7047258149) (lf 7047258149)) (lf 141304224686273)) (node (node (lf 129204361732267) (lf 11543707692) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551661581) (lf 13959299084) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091627) (lf 3457359))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 105564793733166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 2097164) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307900154029)) (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823360118984) (lf 129753378816036) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507057856721)) (node (node (lf 3422724115) (lf 927853686511222860) (lf 3422724115) (lf 3422724115)) (node (lf 35738221977645) (lf 7600977398250670227520) (lf 35738221977645) (lf 35738221977645)) (node (lf 680011) (lf 107764890763326) (lf 680011) (lf 680011)) (lf 16980599027)) (node (node (lf 999903581552459926) (lf 1080943082923098128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 140751649783858) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1153055660864077932) (lf 15906709733) (lf 15906709733)) (lf 141304291786944))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 103365704237220) (lf 12080382004) (lf 103365704237220) (lf 103365704237220)) (node (lf 61028197523471) (lf 127552879132686) (lf 61028197523471) (lf 61028197523471)) (lf 9298240007367613317292)) (node (node (lf 9887652990688889487364) (lf 12885426211) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702322458773) (lf 7084369466302363254814) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 8560172045895129923620) (lf 119311307415701) (lf 119311307415701)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 7084234350616960499728) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 1080976068271931468) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 134154378182736) (lf 2056395) (lf 2056395)) (lf 14020088509751603462204)) (node (node (lf 352291) (lf 7084261376612771282968) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 140746615259144) (lf 6912860231) (lf 6912860231)) (lf 15638257863) (lf 3293461))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 105015105904783) (lf 112163071557696) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 107762072190996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058031)) (node (node (lf 113809185431687) (lf 786499) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499317) (lf 1080950779504492574) (lf 1499317) (lf 1499317)) (node (lf 1827033) (lf 8707709970787567370278) (lf 1827033) (lf 1827033)) (lf 139104664461525)) (node (node (lf 12282175639) (lf 139647641436176) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117047) (lf 116010422517772) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 1153035865762168882) (lf 778319) (lf 778319)) (lf 139104127525053)) (node (node (lf 8412526040113556504708) (lf 9298077831044803428376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1153019370268934152) (lf 57729796874249) (lf 57729796874249)) (lf 16175145189) (lf 3309875))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 113263388508236) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 9002947938064399990804) (lf 53331750395921) (lf 53331750395921)) (lf 1974385)) (node (node (lf 9346855575561) (lf 1135014319085289502) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845873331) (lf 954862083492184116) (lf 16845873331) (lf 16845873331)) (node (lf 5973385289) (lf 104465550524466) (lf 5973385289) (lf 5973385289)) (lf 16577880247)) (node (node (lf 14563877001) (lf 7527136352371890192400) (lf 14563877001) (lf 14563877001)) (node (lf 4362592317) (lf 140751649669156) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 1153049060572987452) (lf 1990891) (lf 1990891)) (lf 141304358887615)) (node (node (lf 1351817) (lf 139648580960286) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1062939679260966924) (lf 1663051) (lf 1663051)) (lf 9224444023324234301610) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 116559910174766) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 1062952873400696844) (lf 121510062301381) (lf 121510062301381)) (lf 139104396091597)) (node (node (lf 1812045835) (lf 10603487262) (lf 1812045835) (lf 1812045835)) (node (lf 16443154611) (lf 17046683744) (lf 16443154611) (lf 16443154611)) (node (lf 1080978823225868432) (lf 6936777502612443775012) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1085498367919587536)) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 12013723795) (lf 12013723795)) (node (lf 1423172670715232300) (lf 8855365002464456196160) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1007643) (lf 130854635290686) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 2080579601) (lf 98966247473176) (lf 2080579601) (lf 2080579601)) (node (lf 125908377215173) (lf 1044951124644003900) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3293443))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 90169885884436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856897071)) (node (node (lf 9887797121270329483268) (lf 13423108168) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437512784544503578646) (lf 864777996316704798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 1153049058962374692) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159669)) (node (node (lf 954846693886673028) (lf 95667175669776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356146207) (lf 1135023662652194900) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810525) (lf 134155988795496) (lf 1810525) (lf 1810525)) (lf 139105067245805)) (node (node (lf 1400995) (lf 8855148807692109463576) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 6936723444023752441864) (lf 15503794375) (lf 15503794375)) (lf 16577781927) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 131954281152576) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 134150351650836) (lf 53331750412365) (lf 53331750412365)) (lf 140203773485263)) (node (node (lf 96217938911371) (lf 1335416) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499289) (lf 918828888426643500) (lf 1499289) (lf 1499289)) (node (lf 1728711) (lf 104465013653546) (lf 1728711) (lf 1728711)) (lf 1135041812513980596)) (node (node (lf 12282224791) (lf 7526983229984559317008) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 127557509644300) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1153055656971763762) (lf 2089183) (lf 2089183)) (lf 9445872513899808129212)) (node (node (lf 10847144907794593103878) (lf 95668115193886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013061) (lf 8560136001704948105224) (lf 119311039013061) (lf 119311039013061)) (lf 7449976939) (lf 3277117))) (node (node (node (lf 9740205143287027277828) (lf 3441023) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16308920467) (lf 138552156323916) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 1153055654958497812) (lf 62127843385361) (lf 62127843385361)) (lf 62129722695761)) (node (node (lf 44531361898505) (lf 900827140072210486) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819259547) (lf 7822284278442500816950) (lf 12819259547) (lf 12819259547)) (node (lf 8120967257) (lf 129754318340146) (lf 8120967257) (lf 8120967257)) (lf 1144050111280365750)) (node (node (lf 10671579283) (lf 9371810759746200797200) (lf 10671579283) (lf 10671579283)) (node (lf 17248559293) (lf 14966734898) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 1153035866567475262) (lf 1990819) (lf 1990819)) (lf 9445881521099733975230)) (node (node (lf 127554490237064) (lf 105564659515436) (lf 127554490237064) (lf 127554490237064)) (node (lf 13758980235) (lf 846770192460890124) (lf 13758980235) (lf 13758980235)) (lf 62129722662989) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 138550143057966) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 140753863868428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590573)) (node (node (lf 11476787339) (lf 11544059948) (lf 11476787339) (lf 11476787339)) (node (lf 12685058213) (lf 16912449656) (lf 12685058213) (lf 12685058213)) (node (lf 1990867) (lf 1153019372147982372) (lf 1990867) (lf 1990867)) (lf 1990771)) (node (node (lf 46730922074117) (lf 1144030866671910996) (lf 46730922074117) (lf 46730922074117)) (node (lf 16980123837) (lf 7600977402648716738632) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 127556503011396) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 6509813777) (lf 112160387203096) (lf 6509813777) (lf 6509813777)) (node (lf 125907840311429) (lf 140752455237700) (lf 125907840311429) (lf 125907840311429)) (lf 15369543845) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 113261912113206) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 8707601874500905631764) (lf 131405666967751) (lf 131405666967751)) (lf 69826438291503)) (node (node (lf 43433863553039) (lf 13825064995) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282388647) (lf 8855337962174994251806) (lf 12282388647) (lf 12282388647)) (node (lf 9002984002601856041108) (lf 97867675353126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306044981)) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 69823216672815) (lf 122604673400840) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 17181802604) (lf 6241820749) (lf 6241820749)) (lf 141304224719069)) (node (node (lf 10773348923200854310916) (lf 9371765728147973521432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777927) (lf 104462731952136) (lf 15503777927) (lf 15503777927)) (lf 66528037642343) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 112163608428616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434569) (lf 8707664924895688933396) (lf 62127843434569) (lf 62127843434569)) (lf 131407143362735)) (node (node (lf 113811198828687) (lf 17046986878) (lf 113811198828687) (lf 113811198828687)) (node (lf 1581209) (lf 1144009971320225838) (lf 1581209) (lf 1581209)) (node (lf 2023647) (lf 129753781469226) (lf 2023647) (lf 2023647)) (lf 1135041811574325428)) (node (node (lf 1677910037) (lf 9371657637358869921808) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 1004407180038225934) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 8560172059089269456956) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118)) (node (node (lf 15503581351) (lf 109961766567966) (lf 15503581351) (lf 15503581351)) (node (lf 128107668971721) (lf 1153025967338799112) (lf 128107668971721) (lf 128107668971721)) (lf 16846266603) (lf 3408193))) (node (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538661834773) (lf 131955220676686) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858316945) (lf 6936741473815424745508) (lf 114912858316945) (lf 114912858316945)) (lf 1657386792527921232)) (node (node (lf 5435957257) (lf 107215269396544) (lf 5435957257) (lf 5435957257)) (node (lf 16845791403) (lf 7600977392753112088630) (lf 16845791403) (lf 16845791403)) (node (lf 8120901657) (lf 104466221613116) (lf 8120901657) (lf 8120901657)) (lf 1693419988264484952)) (node (node (lf 1269899) (lf 7600977371862391160848) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 14161576004) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9003074065242245660740) (lf 7315726437) (lf 7315726437)) (lf 141304359002353)) (node (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 12616957964) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 109963242962996) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 103363622961166) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9298240007368016167084)) (node (node (lf 909820593553129611) (lf 12080930868) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16443154597) (lf 7084333437505344225310) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632900) (lf 8781496945983028166692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332147)) (node (node (lf 10182981059645083369476) (lf 139651063988344) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139101174472885) (lf 8855365006862502707272) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826971) (lf 17181474884) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548)) (node (node (lf 6510092313) (lf 131951596797976) (lf 6510092313) (lf 6510092313)) (node (lf 8412670170696942895236) (lf 140753864646772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927719) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 12214796342) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 8707628896098669903892) (lf 131405532684431) (lf 131405532684431)) (lf 132507192090831)) (node (node (lf 96216999387275) (lf 14228414548) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577454263) (lf 8855364983772758523934) (lf 16577454263) (lf 16577454263)) (node (lf 974919) (lf 17181229094) (lf 974919) (lf 974919)) (lf 112434676543674628493180980)) (node (node (lf 3691175943) (lf 9664462864) (lf 3691175943) (lf 3691175943)) (node (lf 12953575599) (lf 116008409006092) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 9002857882564526833714) (lf 16980353237) (lf 16980353237)) (lf 141304224522429)) (node (node (lf 11611185285) (lf 864774697781821464) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 129751499767816) (lf 57729259986953) (lf 57729259986953)) (lf 13282196222757368004680) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 30240126951443) (lf 131954818023496) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750395977) (lf 1153024868632461332) (lf 53331750395977) (lf 53331750395977)) (lf 8855513644349823500462)) (node (node (lf 7600842271574581174410) (lf 954870333990141982) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819341467) (lf 9371765743541136310324) (lf 12819341467) (lf 12819341467)) (node (lf 2023575) (lf 1153019372550635562) (lf 2023575) (lf 2023575)) (lf 8121147495)) (node (node (lf 10268893333) (lf 6715425569931664982032) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833759) (lf 14161313828) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 8560226102284798001212) (lf 1876131) (lf 1876131)) (lf 115457101795695841518534718)) (node (node (lf 1368229) (lf 10603986974) (lf 1368229) (lf 1368229)) (node (lf 8560226109437932765320) (lf 140747420631052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943819) (lf 3547567))) (node (node (node (lf 10268778629) (lf 1080971122617221136) (lf 10268778629) (lf 10268778629)) (node (lf 64324987412501) (lf 14227865684) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579145) (lf 104464611000356) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363561)) (node (node (lf 114358941237384) (lf 927851487487967304) (lf 114358941237384) (lf 114358941237384)) (node (lf 1126004373065121946) (lf 7600959383852160712768) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 119311240331416) (lf 129754989428796) (lf 119311240331416) (lf 119311240331416)) (lf 8389615723)) (node (node (lf 87421577519247) (lf 8855364976076177129488) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 16376291444) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1153052360450097232) (lf 7315693637) (lf 7315693637)) (lf 141304291885296)) (node (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 15570108428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873101) (lf 3490127))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 109962840309806) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 140749434142732) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091621)) (node (node (lf 13490069641) (lf 10201096216) (lf 13490069641) (lf 13490069641)) (node (lf 12685058227) (lf 16107044960) (lf 12685058227) (lf 12685058227)) (node (lf 941365585509941392) (lf 130852890460196) (lf 941365585509941392) (lf 941365585509941392)) (lf 141303419347153)) (node (node (lf 10134659219) (lf 1080976073842098252) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311925) (lf 918839883542921280) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007699) (lf 114361960628286) (lf 1007699) (lf 1007699)) (lf 16980599019)) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 140752455090226) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1153055660998295662) (lf 16443580645) (lf 16443580645)) (lf 141304157569216))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 131953475846196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 129751902421006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999)) (node (node (lf 9887797105876965343236) (lf 12886237248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857884217955877012) (lf 9371765731446508404766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 9002947946860493013028) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 117110136316053) (lf 684626314640162832) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356211759) (lf 1135019264605683788) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 17181573200) (lf 1663131) (lf 1663131)) (lf 141304224768245)) (node (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 78074452492296) (lf 5302181895) (lf 5302181895)) (lf 16577847527) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 113262583201856) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 114359142055956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735759)) (node (node (lf 96217938927759) (lf 1597536) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405017) (lf 1144001175227203614) (lf 12282405017) (lf 12282405017)) (node (lf 1777863) (lf 1153055656166457382) (lf 1777863) (lf 1777863)) (lf 139104664461493)) (node (node (lf 10671546515) (lf 6420178585559972954128) (lf 10671546515) (lf 10671546515)) (node (lf 106115691307167) (lf 116011227922444) (lf 106115691307167) (lf 106115691307167)) (node (lf 1040479) (lf 1153049059901898802) (lf 1040479) (lf 1040479)) (lf 9445872513900345131228)) (node (node (lf 1368103) (lf 954846690329395224) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 7010609499510527197192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638241481) (lf 3359031))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16308936883) (lf 116561923440716) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 1153035863748902932) (lf 62127843418129) (lf 62127843418129)) (lf 62129856946281)) (node (node (lf 1140973581) (lf 810742501865848876) (lf 1140973581) (lf 1140973581)) (node (lf 12684976283) (lf 98964100350004) (lf 12684976283) (lf 12684976283)) (node (lf 8120901717) (lf 107764085456946) (lf 8120901717) (lf 8120901717)) (lf 17114783975)) (node (node (lf 972861642219094152) (lf 7600923328666862616592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028284) (lf 140752454975524) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 9003074060844199149628) (lf 1925315) (lf 1925315)) (lf 140204578824383)) (node (node (lf 1908901) (lf 95669054717996) (lf 1908901) (lf 1908901)) (node (lf 5302231115) (lf 11140382732) (lf 5302231115) (lf 5302231115)) (lf 1941613) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 11677728814) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 140750642249740) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091565)) (node (node (lf 2885787659) (lf 10940039198) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 16107110512) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 7674647265562168016932) (lf 696403) (lf 696403)) (lf 1153054011731837136)) (node (node (lf 12013756563) (lf 116561319755860) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656064065580) (lf 927847084408291392) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 104576584825608356753915930) (lf 134153170223166) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089211)) (node (node (lf 4362330137) (lf 100065759117336) (lf 4362330137) (lf 4362330137)) (node (lf 117111478853765) (lf 1044957721713770556) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 129754989961380) (lf 105565330604086) (lf 129754989961380) (lf 129754989961380)) (node (lf 100949364644899552838074382) (lf 6567779561946705330196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574799)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 11437512780695877238806) (lf 8855301933377975222302) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 9003074047650059616292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 954862087250813074) (lf 98965710602256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823350956079) (lf 1135039055815114848) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321749) (lf 17181769832) (lf 6510321749) (lf 6510321749)) (lf 139105067245757)) (node (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 93467615510536) (lf 13490512007) (lf 13490512007)) (lf 15503777959) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 12885884992) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 17181081620) (lf 62127843434573) (lf 62127843434573)) (lf 140203773485231)) (node (node (lf 113810124955787) (lf 1597560) (lf 113810124955787) (lf 113810124955787)) (node (lf 1581237) (lf 1080958476085887020) (lf 1581237) (lf 1581237)) (node (lf 2023635) (lf 107763548586026) (lf 2023635) (lf 2023635)) (lf 1135041812513849524)) (node (node (lf 12282159239) (lf 7600770206279531741200) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 134154579509260) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 7231979464182001549372) (lf 1826975) (lf 1826975)) (lf 9335178535360133824700)) (node (node (lf 10847144912192639614982) (lf 98966650126366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035269) (lf 8707709954294892953608) (lf 128107132035269) (lf 128107132035269)) (lf 7315742763) (lf 3326269))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (node (lf 8929043885775664726162) (lf 139651667968076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 91270471270436) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488510992464)) (node (node (lf 1140957193) (lf 954870335600754742) (lf 1140957193) (lf 1140957193)) (node (lf 12819194011) (lf 864791192066850870) (lf 12819194011) (lf 12819194011)) (node (lf 6510288921) (lf 130853829984306) (lf 6510288921) (lf 6510288921)) (lf 13872496543863466164312)) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 140750441922748) (lf 14161510460) (lf 140750441922748) (lf 140750441922748)) (node (lf 1597603) (lf 1153055657777070142) (lf 1597603) (lf 1597603)) (lf 9445881521099197104318)) (node (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 882798990016725004) (lf 13893197963) (lf 13893197963)) (lf 68727060930637) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 139649654702126) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280989769924) (lf 81373390077966) (lf 990906280989769924) (lf 990906280989769924)) (lf 130307497500845)) (node (node (lf 13624270987) (lf 13087637548) (lf 13624270987) (lf 13624270987)) (node (lf 12685058197) (lf 17046683768) (lf 12685058197) (lf 12685058197)) (node (lf 1728659) (lf 7231970443788607258660) (lf 1728659) (lf 1728659)) (lf 7986913395)) (node (node (lf 46732801155093) (lf 131954482544752) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 918844281589432392) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 129755526299716) (lf 1810587) (lf 1810587)) (lf 68727732084797)) (node (node (lf 6510092319) (lf 113259898847256) (lf 6510092319) (lf 6510092319)) (node (lf 125908377182341) (lf 140753327874156) (lf 125908377182341) (lf 125908377182341)) (lf 7449944167) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 116560447045686) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 9002749779680795328532) (lf 131405666967695) (lf 131405666967695)) (lf 69826438094895)) (node (node (lf 43433863667727) (lf 13825761358) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388631) (lf 918821191845249054) (lf 12282388631) (lf 12282388631)) (node (lf 9003002017000365523092) (lf 103365233573926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528305913909)) (node (node (lf 2080579607) (lf 112159850332176) (lf 2080579607) (lf 2080579607)) (node (lf 69823216672799) (lf 950362884595482632) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 134156391448686) (lf 8389369941) (lf 8389369941)) (lf 141304224719037)) (node (node (lf 10773348927598900822020) (lf 7379562404179991855128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 107761266884616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642313) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 113263120072776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 9002812830075578630164) (lf 62128917192783) (lf 62128917192783)) (lf 140203773255855)) (node (node (lf 6420178585566483398790) (lf 17047249022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105565331554456) (lf 7084369478396991160372) (lf 105565331554456) (lf 105565331554456)) (node (lf 1826967) (lf 130853293113386) (lf 1826967) (lf 1826967)) (lf 2023543)) (node (node (lf 1677910025) (lf 6715398548333900709904) (lf 1677910025) (lf 1677910025)) (node (lf 17114325151) (lf 14161182740) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 8707746011679214305340) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014)) (node (node (lf 15503646887) (lf 112160789856286) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013001) (lf 1153055654153191432) (lf 119311039013001) (lf 119311039013001)) (lf 15906726091) (lf 3440961))) (node (node (node (lf 84122371432581) (lf 878288798419763216) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325524299827) (lf 13825409102) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595529) (lf 8707628904894762926116) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107241)) (node (node (lf 114908697059465) (lf 1080969474624847936) (lf 114908697059465) (lf 114908697059465)) (node (lf 855787295240175770) (lf 9371900852629469298742) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14564368585) (lf 107764756545596) (lf 14564368585) (lf 14564368585)) (lf 1693419988130267224)) (node (node (lf 1302559) (lf 918813495263854608) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 13154115652) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1153051260133146692) (lf 7852597349) (lf 7852597349)) (lf 141304359002305)) (node (node (lf 11745468587) (lf 11543511084) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 12751192076) (lf 44535388872717) (lf 44535388872717)) (lf 110016824881924623630630956) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815684) (lf 104463134605326) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 8855504637150434525356)) (node (node (lf 42332338626571) (lf 13087703092) (lf 42332338626571) (lf 42332338626571)) (node (lf 16443154581) (lf 783713203023888414) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 9002857874867945439268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 99516071190675) (lf 1144052856904466556) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472877) (lf 1080973869248675912) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728715) (lf 127557308317776) (lf 1728715) (lf 1728715)) (lf 14020088513050675347516)) (node (node (lf 6510092305) (lf 10201530392) (lf 6510092305) (lf 6510092305)) (node (lf 8412670172895966150788) (lf 140753864745076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6912794663) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 138550679928886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125297862) (lf 97866467393556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090799)) (node (node (lf 113809185431691) (lf 14228676692) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577388711) (lf 927828392710619166) (lf 16577388711) (lf 16577388711)) (node (lf 974871) (lf 1153019372282200102) (lf 974871) (lf 974871)) (lf 112434676557187076642734132)) (node (node (lf 10268893331) (lf 131951059927056) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 116009617113100) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 1153024870645727282) (lf 16980353229) (lf 16980353229)) (lf 139104664527069)) (node (node (lf 15369347237) (lf 8855301930079440338968) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 130851011411976) (lf 57729796874309) (lf 57729796874309)) (lf 132506789404873) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 63225610018867) (lf 13422755912) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843418185) (lf 8781505944386189901844) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762365821102)) (node (node (lf 7600842271574581174406) (lf 1080971123556745246) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16845889725) (lf 7379562419573154644020) (lf 16845889725) (lf 16845889725)) (node (lf 9076798002143725928598) (lf 8707709972986590625834) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8121147447)) (node (node (lf 10268893321) (lf 7527082309176361648144) (lf 10268893321) (lf 10268893321)) (node (lf 140200551768223) (lf 14966620196) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925351) (lf 1153035866433257532) (lf 1925351) (lf 1925351)) (lf 141304358985975)) (node (node (lf 11208532105) (lf 131951999451166) (lf 11208532105) (lf 11208532105)) (node (lf 8560262138234951729288) (lf 765702099425329164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943787) (lf 3195205))) (node (node (node (lf 110511187370117) (lf 107212048367632) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538661720085) (lf 131955623329876) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912724066449) (lf 107763145932836) (lf 114912724066449) (lf 114912724066449)) (lf 132507192074449)) (node (node (lf 13959831694) (lf 109964249989192) (lf 13959831694) (lf 13959831694)) (node (lf 1126003272882405530) (lf 7822320312737077985344) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 761939) (lf 130854501072956) (lf 761939) (lf 761939)) (lf 8523833459)) (node (node (lf 105014032031895) (lf 927820696129224720) (lf 105014032031895) (lf 105014032031895)) (node (lf 55530505183301) (lf 16376389748) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 1153055658985029712) (lf 7852564549) (lf 7852564549)) (lf 1157564759124345024)) (node (node (lf 15772000427) (lf 139649520484396) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 15838576652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057873069) (lf 3375445))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 112161863598126) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323595) (lf 882808885621522444) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823949)) (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (node (lf 12148170917) (lf 983136) (lf 12148170917) (lf 12148170917)) (node (lf 1080978823360118928) (lf 134151425392676) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 141303419314385)) (node (node (lf 10403094675) (lf 112163273244748) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311917) (lf 8855355995265201438784) (lf 68723839311917) (lf 68723839311917)) (node (lf 679963) (lf 127556100358206) (lf 679963) (lf 679963)) (lf 2072827)) (node (node (lf 999903581552427150) (lf 94568200896536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125907840344261) (lf 950367286131720252) (lf 125907840344261) (lf 125907840344261)) (lf 15638241477) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753983303844) (lf 12080578612) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 134149948997646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574827)) (node (node (lf 9887797121270329483274) (lf 12885450816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1153035864822644772) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123)) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356211743) (lf 1080977167783559246) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 129757942218856) (lf 2056347) (lf 2056347)) (lf 141304224768237)) (node (node (lf 1351843) (lf 7600770210677578252312) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 90169080578056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911047) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 116561118134336) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 129752305074196) (lf 1712209) (lf 1712209)) (lf 140203907735727)) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (node (lf 1581239) (lf 1134993975838441502) (lf 1581239) (lf 1581239)) (node (lf 2023641) (lf 97867943788586) (lf 2023641) (lf 2023641)) (lf 139104664330421)) (node (node (lf 12282159251) (lf 6715326490739862650896) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117039) (lf 122608297689100) (lf 140200686117039) (lf 140200686117039)) (node (lf 778271) (lf 9003074055346641010738) (lf 778271) (lf 778271)) (lf 9445872513900345131196)) (node (node (lf 30239724199943) (lf 9298239960631389061144) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614661) (lf 7231970428395444469768) (lf 114912455614661) (lf 114912455614661)) (lf 16175145161) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 13690994764) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1153049057888632852) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 44531361898509) (lf 819754091852234787) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845873323) (lf 1135006070466150452) (lf 16845873323) (lf 16845873323)) (node (lf 5973385241) (lf 114361155321906) (lf 5973385241) (lf 5973385241)) (lf 17114783927)) (node (node (lf 1269787) (lf 864770299735310352) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 14161362986) (lf 12953575613) (lf 12953575613)) (node (lf 1925283) (lf 1153055657642852412) (lf 1925283) (lf 1925283)) (lf 140204310388927)) (node (node (lf 15637717129) (lf 98967589650476) (lf 15637717129) (lf 15637717129)) (node (lf 13893214411) (lf 846767993437601804) (lf 13893214411) (lf 13893214411)) (lf 62129722712141) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 131953073193006) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960662733) (lf 140751447654412) (lf 130306960662733) (lf 130306960662733)) (lf 132507057627309)) (node (node (lf 5033271307) (lf 10603749406) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573477) (lf 138554572243056) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 8707664933691781955620) (lf 1745107) (lf 1745107)) (lf 1153054011731804368)) (node (node (lf 7748434236364146507923) (lf 1135023667417153620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 1080969471202164800) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 17181425726) (lf 1810643) (lf 1810643)) (lf 2056435)) (node (node (lf 6509813785) (lf 105563317338136) (lf 6509813785) (lf 6509813785)) (node (lf 125908377247941) (lf 140752455172156) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 6936714443421567451156) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574767)) (node (node (lf 25840603766799) (lf 13691543628) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544503480342) (lf 7600959365160463040542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8117540287063797563540) (lf 1153055656032239652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867061)) (node (node (lf 954862087049461892) (lf 100065222246416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956063) (lf 138546787582048) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 130857722298476) (lf 6510321741) (lf 6510321741)) (lf 139105067180221)) (node (node (lf 1351717) (lf 6715398552731947221016) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 97865662087176) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266164902) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 138551351017536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523155985) (lf 6936777493816350752788) (lf 44535523155985) (lf 44535523155985)) (lf 140203773452495)) (node (node (lf 96217938911367) (lf 16912769148) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953493657) (lf 7084369475098456277038) (lf 12953493657) (lf 12953493657)) (node (lf 1728663) (lf 114360618450986) (lf 1728663) (lf 1728663)) (lf 1103514964915290292)) (node (node (lf 6715326495144419672198) (lf 711647912404434960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325175) (lf 17181597708) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 8560145037491505184828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445872510601273245884)) (node (node (lf 12282355879) (lf 100066161770526) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 8781496930589865377800) (lf 114912455598217) (lf 114912455598217)) (lf 7449960491) (lf 3350935))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (node (lf 1482805) (lf 116562057658446) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 8707610890496253411364) (lf 114912858317001) (lf 114912858317001)) (lf 1657386792662171728)) (node (node (lf 44531361882121) (lf 100066497855542) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845889707) (lf 9371810780636921724982) (lf 16845889707) (lf 16845889707)) (node (lf 8120901705) (lf 134152364916786) (lf 8120901705) (lf 8120901705)) (lf 1693419988264583272)) (node (node (lf 1302683) (lf 900799096754339856) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 14966816828) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9003056050843736145988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445881518900173848766)) (node (node (lf 25841543503883) (lf 112161729380396) (lf 25841543503883) (lf 25841543503883)) (node (lf 8634004080183119200394) (lf 1062942977795899404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930605) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 100067638165556) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 90169483231246) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139104127393965)) (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (node (lf 16443220149) (lf 139654889193596) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 7674692301558441803812) (lf 1744981) (lf 1744981)) (lf 7852679219)) (node (node (lf 10182836929063844724740) (lf 1135039060579942512) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980091061) (lf 8855355999663247949896) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 130855037943876) (lf 1827019) (lf 1827019)) (lf 68727329366077)) (node (node (lf 4362280977) (lf 116558433779736) (lf 4362280977) (lf 4362280977)) (node (lf 8412670172896167502018) (lf 140753461993582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274567) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810447) (lf 12214599734) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 1153011674492731412) (lf 113813078204559) (lf 113813078204559)) (lf 110620845065368920025317422)) (node (node (lf 81604190059559036492267526) (lf 13825065027) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16577388723) (lf 8855355976573503766558) (lf 16577388723) (lf 16577388723)) (node (lf 729159) (lf 129753513033766) (lf 729159) (lf 729159)) (lf 68727329169461)) (node (node (lf 3691192343) (lf 113259361976336) (lf 3691192343) (lf 3691192343)) (node (lf 69823216607263) (lf 1004406080123928584) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 17181818990) (lf 8389369933) (lf 8389369933)) (lf 141304224653533)) (node (node (lf 88255274414894044026257412) (lf 7527136356769936703512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (lf 108807751488355205487820872) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 116561655005256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 1153019371074240532) (lf 53331750412305) (lf 53331750412305)) (lf 9372026984762366017742)) (node (node (lf 7600770206283894702214) (lf 878307491057238046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819341491) (lf 7527091336166825705524) (lf 12819341491) (lf 12819341491)) (node (lf 2023623) (lf 134151828045866) (lf 2023623) (lf 2023623)) (lf 8121147507)) (node (node (lf 1677893641) (lf 9297942718657935556624) (lf 1677893641) (lf 1677893641)) (node (lf 105015642808479) (lf 14966489108) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990885) (lf 8781532987974186729532) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102)) (node (node (lf 15503515783) (lf 113260301500446) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 9529573388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726059) (lf 3506497))) (node (node (node (lf 9731907717) (lf 878307490117713936) (lf 9731907717) (lf 9731907717)) (node (lf 29140480991253) (lf 138552290541646) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858284177) (lf 97867541135396) (lf 114912858284177) (lf 114912858284177)) (lf 141303419363565)) (node (node (lf 9731948680) (lf 1135014321366990912) (lf 9731948680) (lf 9731948680)) (node (lf 1126004373065187498) (lf 1144014369366736950) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14564368537) (lf 114361826410556) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 2080563215) (lf 8855355968876922372112) (lf 2080563215) (lf 2080563215)) (node (lf 1663171) (lf 15839420524) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1153055658179723332) (lf 7047258181) (lf 7047258181)) (lf 141304358904001)) (node (node (lf 96218878664843) (lf 131952938975276) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162573) (lf 13153894412) (lf 59928820162573) (lf 59928820162573)) (lf 110016382146554406048989228) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 130304812884139) (lf 113261777895476) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 107761669537806) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476)) (node (node (lf 42334217674763) (lf 12215148598) (lf 42334217674763) (lf 42334217674763)) (node (lf 103915996881045) (lf 9371729702649489375262) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 1153024869706203172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 117108257235091) (lf 83572547584016) (lf 117108257235091) (lf 117108257235091)) (node (lf 139100905971885) (lf 927853679867445324) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056403) (lf 129756331606096) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 303139) (lf 138548666662936) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9126903816) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 139650191573046) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 103364025614356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735783)) (node (node (lf 87420906365063) (lf 786467) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653868811560468630) (lf 954849990474891294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 7231970444888118886438) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664576213)) (node (node (lf 10671562903) (lf 9664659472) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 1728524) (lf 17114341567) (lf 17114341567)) (node (lf 138553297895628) (lf 1153025970157371442) (lf 138553297895628) (lf 138553297895628)) (lf 139104664527037)) (node (node (lf 12148056197) (lf 864774699392434200) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 134149546344456) (lf 44535120437257) (lf 44535120437257)) (lf 16175145191) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 11289920812058490978322) (lf 138551887888456) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535388905489) (lf 1153025968144105492) (lf 44535388905489) (lf 44535388905489)) (lf 9372026984762097385646)) (node (node (lf 7600842271574514024582) (lf 107212987891742) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685041835) (lf 7527172400960118521908) (lf 12685041835) (lf 12685041835)) (node (lf 1777753) (lf 1153055656434892842) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 10268876937) (lf 9371765723749927010320) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588483047582) (lf 1062965521542905892) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 8707908141265799938108) (lf 1990887) (lf 1990887)) (lf 141304358953199)) (node (node (lf 1368201) (lf 10604183582) (lf 1368201) (lf 1368201)) (node (lf 8560262142083443769480) (lf 11006148620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846250155) (lf 3227973))) (node (node (node (lf 13490004101) (lf 1135014318145765392) (lf 13490004101) (lf 13490004101)) (node (lf 64325524299813) (lf 14228062292) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178579089) (lf 114360215797796) (lf 132505178579089) (lf 132505178579089)) (lf 141303419363537)) (node (node (lf 114358941237384) (lf 1135017070347386952) (lf 114358941237384) (lf 114358941237384)) (node (lf 1126004372394033306) (lf 900825485033406528) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761931) (lf 134153036005436) (lf 761931) (lf 761931)) (lf 8523833451)) (node (node (lf 105014032031887) (lf 9298086833846011674640) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 2097363) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1153051262549065832) (lf 7852564517) (lf 7852564517)) (lf 141304291885248)) (node (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 15972810764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127639757) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p28429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c35f8e409dd317e43ed4e298a9a38a25bdc49916f53b9e1bc85e5082d1fb63f683c49dcb02e405f802690bb13ac42e4ee38dba1bc242ec85d0e3d371e6e383649dc3119c3384edf8fb20d9276ece2506c93b6e38287030add3b6628a85270e991fbe42787ee9daf18142fc856e9dab12047624ed3827e020c0b24ed18c92368a433c6f310922196433854510ca1d52767c13f0a9a031407f818100da01d40b58db89cab15341d484771ca93b3636e86f28ff713dc3fd4da38a9a368a765c3e70831368e0698da2893b123424e4ec987ca1002763c673109a213c41d478b8012203c3c54ebb8e0e3aea3fdc6c70ff512c6247853b09613aee1a98eba9c3b152c70e4ec581060402761c3d91d8313640b247f790ce1fda75fc5450db23afa71fc1ab1c7d3afe31786710eb238ec41b4ebb8a963aea75ec47b082d393e2478e4e8f67123c3d94ebb8ee6191c3b6483d907e20f275cc53d0c161d12256c53d0e890e2e1c584ac8c471b9c3118e569c430d542a58e209cfb15347104d918a9a36423fdc48f0a7639f23e3c53d0e951d6e2a287c90f8e206c42787fb10d610a4284875a8f7f20fc3df4eb78c1614f43a64ea7891e39f242ec6f10fa73a9c42e465f9c5e1f4a311c70d069e05bc75982fb0cbe188a75ace9f0de13ace2a6814b02de0622758c53b0e993abe1f385289d5b149420d4eab823e009a754c6470f093a9e42f884a9d1b152c3ba8e8c9d4b144c28a82f89d471234356849e9c5b15347164e1d869e3872750c4f71ca53a7e6d7884a9d3b01d403680269d371ad43784e99891a0dec24d4e978df238ca3e2c8670f893a5632687da9d2738ec4244e918742200e4338803097d1f6e37086e50add12c627b84b08fb31f6c3ec4e8f90da1fe641f87f89d1b1c043b54e8b8d8e14ec3a44e8984b204dc1554e878d5e1bc2742c33f1d070c4c1b64e81827e39b273fc54d06aa364273ec125096139ee2778e798b6a1bca73bc4e908ce153a73ac0c71b5139ce24985289ce311e42214e5f8626397a736c54d1cd939be26984db1cdb0cf46c84e6b8a4e1d22734c27f1925399e1558e65909e1f1a731c8150f4b213c3d24e6190be21743904e5f8e0e1d22712ce2510c939762a583490ed6149c0c14e5b8e161c242b74e5989261c243514e578a961c341aa87709cab031c21f4e53891e14e42584e51891e12c2727c3850959393623983e70829392e2c1861a9c93123c256481990362062723c6250ce1391632686510add390e13082f49c8318e431f856e868315341a0814b030538a60b680b903011ffe71487fe9c7f175c1014e3d902238ee43388649c7314f4305874a9c6f151436f83290ea938d60b7854d1b220be40a2814b04d938ce2a286df066a1d52718c6df065238aa717c85f10b91fb63ff885f0fd938b61a6814b1b2138ae2a286f91c461d5442e8e2990be21a2713c8191036214a712c8670fa1388e37c871e9c4304fc6c847b38a720e14257479380ce1ecc42b87928b5b16b42d584dc9c3f177432c4e1d8e1a1b9c3b54e1b8f821ea20d9c581007606ca70cc58f09561b4a70bc73f0b12188270ac5a90cb1384e2e8822a9c230354707c05709b91f2e41a87ca9c1b167c32c4e0b883a1ea2704c1ad05161a7413647e3901e1f8a703c3ab07bd381639f83209c0727344c5818f144538062d0856e8beb19942fa4dff875a009a054c08d015137f617085289bf7198c30c4df989ea13726fbc045095604ba6dbc0451b6d37d62e8861a9be705cc0b880268f3321643cc4df18ac619626f7c17105f11e1e3c380089bdb163430d4de9834e37a26f5c1a700860a7c0e14de98526070a6f3c411081214a23e0c8570f8121162918418905f1aec08d874f8f1a21122fac5cb0b2a17d42a8882f10ae207a3a3c7470a261d3a1cec3730739017e02f84dc908720d44214de58aa21ed442c8820904b215c3d9478f8aa21e3c4124de38ba617542944de18ba219626efc2cb025137760d385910d3a070c007826c9bb71a743654dd98e6a1b2a3dec7b510b21ef26ebc373008e164c1cc47bb8ec61e0a3d1c373008e164c1cd478d8f1a1e8a20ec8570f75105e20e8511082d37561f58418906320c43cec80f0f39211e3cd87df908e1f7a3d5c8470f55188e04985dd0405187e30f85550c4508ce0d1804f0466072a3d3c8670f4d374e2c385c881bb162c3a240db81b6005406e4dd18d3a0a3c3674dcd9b9a36026e7c04d0b32072a6e6cd830cca36126e5c0990a5137262b786410c39371e426884f0fa9371642887f1907e1fc26e1c5491b4509061208b478bba196a5a2cb45168e13726e0c7670cb9177e2ef82029b7f0bf46dec7110e1e15ba6ddcd9b031236e60b6802687c30eac1d681d887b70f8426283da9b6f0dcc255858f073936d63b087829b67176c2ec85289b63204c6d7c85f0ffd36b60b6809a9b570f941fe475d8a9613743ae85288f231e443fd4da98a920ea41f3846f087d369e0fa82549b4b1c1c0fa831905f5368e1d484429b431c343b64d9f8e0e1d326cec3e70825197e2a586e70e1a1dc412282fa8cbb197c2ae865c85ef178429442f585ee149c17a4d9b828a05ac0c44d99849607626cbc5850b9136562ff86110add364e30086130add36460b781829b1f13cc3784d8d810205926c5c5670aaa010c0e14d89821209b26c3c19f0365) (q (ReplayFast.packedGroup 6 0xe7280ac0c901fd404e3ac8e930de5404636f900f8eb2271671e854e87a7139427989c487930f4c1e484dc8b47168c2d084dca01b14b424f500b8de23c0c27289c49fe3081c66c4e699fe2402c7348d3ca01709d413c8c9e9fe332bc7f88d669f9f3f3c0ac50098dbe2196432854ea00f14b47b6500589ca1ad42998f6ca0070dec24e50018d5e3ffe37c8ef30ea92bd636c86dd15e93ff63788ffb9c4e153a4d9c6d90dba26ca7fcc6d90dba2bda7fbc2f90bbe0bd27fac2d3059a04b27f9c3090be635925c7cb65171e09c45c24ff184e2352a7f7c33b1fdb07d417d41fd83fa15ba7f5c4e50d5a14d47b64fe98f1e1ec27f3c4c90305399e36f8e6710d53f961d4847507bd3f8e323876e9fc3191c3b6486590ca2042098c53d0c16104a096c131001e04b27efcf7d08553cbe2718f2e9fbb18bc3ac4fdb8126009a7ecc0d308893f5e04985de9fab16542a84ded8bae37b27e9c69d0d9d3f461bb85289f9f018c1ed4fcd8c8a10f27e5ce5b0ed13f2636c86f09f8f17042e2856e9f8b17442b74fc38e1a0be27e0c24b0cb53efe37c86d90e361bb433287529f7b211c1bf4fbb84020bea156c259038a0ab23f2c7e50f613ee6327864b0add3ede7288e490e8a048c7dac58b07313ece0b680cd03013ec61da84dc9f5f1fac4294fad8b0a365c7d5c55f0d953ea61f5841a9f4f02fc07b4fa58d361b2a7d1c60b0c0a0e627d0c4711d953e7e38687709f3b135c1ef4f9b875210f27ccc071028205927cbc50908013e563f987ef1b753e4e1228b469dd318147744f91898e136c0b24f8f8c1611fc3484f8d8a4a10627c5c3a110ad3cb629684e108b60dec7964f898186009a067c1890197032c067802684bf016412f4f87818e03fa7c2cf690e9936762388d9c9f0709a43514f238dbe3c8a7c0c48102993dfe2c9839c9efb1fe440b4f7b8896215a7bcc3a9090d3dde2e8861c9eeb0de43528e489ee70d6c0c14f718c1611ec20985230e993dbe3fc886d0eb13db675a849e9ed7136c0c14f698a46106a7b3c1d50dd216ba7b2c6e706b61dc27acc6f90db23d627b1c3551ebd3d8600b81289ebf1c343b54f5d9db614a27adc62f0ead3d6631687529eaf010420b4f5587120f627a9cd951ea30fa42094f4f8a121d4a7a6c1ff05f53d2e03f838d07b13cd636c86f9100a1fac435886110a63cd27a4c6f91e8f1b643a94f4585e614a27a1ce331d263c0a3f4c48d07be0f6c1cf83790fd236bc24d4f41803a04a279fc6d90ea93cf66d9843907dd3cee1f584149e730e842134f378b12186a0a6c0850201051e0a681469e6b1d4c376871b0c4a16c42f2868a9b6336c424d4f338e5e14a2798c7f30de53cbe1bd849d07f61fd44004f118a5a1ad47884f2d893a36bc795c8130a9d1fb6299837b0fda1272794c4250cda1e463c888409e4f05140134f258db23c8e37c87549e4305bc0c04f1f8bda19ba78ec58f07313a7e74f849a9e370f9c21e4f19874210aa369c63108551b3636985570d993c5e1d083e5084d3c562bc8d869e2714b43568f118a9e36c424f4f0f828a043a786c5a903b1202605684268f171e2c4044f0b8dce1daa784c4f51ca136ee6dd86ec9d0b1ab47814e71808e164c0e14dc98e021daa6ddc4bb078936662da86f490bf12ec379485d8e021da242cceeb0ed1215e1f28424909f1424390484d808a0e6241fc3e7087d20d631783330eb120b62038528904320843474823807a01042574147828e009a410c5d11b91207e298885c903715346dd480f8a9239c2406c7751d09097e0d48d9883e7069412f41cb8342072a0d1c1a303e507c60d181f086ff0dbc1bf438186de0e021c1c36f070506c60cf81b0836f067c0db44278a86109a24fc48d093d126e246849a8a9f15042a747558a8a1d520bcc54702f11d5e2a287568ea715143a9442d8a8610b2215c543085510962a184248853150c21441b5833e06d23f5c81b0fd5201e42c88068f0f21643c347dd90b21f723fac83f0fe9201642788048fe7213c42647cf90be1fca3c4c7cf0f11202e3e7882c8fcb1f3c3f243a7901e0e9a3cbc80f0f2d1e8641a87a08aa3215c40f85509013208c2a8480790421542286c80d0a1912fe40484be900b201c25f47eb901612fa3f4c805097d0e9e3f483a68fcf1f9c1d347898fd60e9a004c789001107362cc81a1039939de2a08e769bb316146ec4f0785161a7408582b504d9393e27a85391c9d3c1609f81828eb315143ac4f038dba363a1c5c53b07153b4e27c8ed29da311d47684dd18b2237426eec28f1bb90f860d483e0848316a412045df8356177a6d0c54b1b41070e0d381c2872f0dcc1cb439b86e60e6a351c4930d45043e24a810e83b306a40ec44b5891e12d2257c48f095d12ce24784b287df0ddc1f7439986e60e6221fc549087d0ed61ba83b4840706ac10144418a92110221ec5490879110e2a48442888b152422247718a961dc23b4c54b0ed11db62a5876c84db06b41364d89835a36220c3c54d030d06062a68180830715340c1476b8a961daa3b7c54b0edd3ace1a68eb29cb31b8472c4d9b8a9a366a780c13d02c906262a681889dff0eac26e4efd88c217b46bc4efb875211dc1ef4ef987ca0fea77bc0c51deb05bc1a881858a9a0612779ce930de13bc623e83d89ddf14c437c86d910b93bb609b82ae8717123c361838a9dd7) (ReplayFast.packedGroup 6 0x3a560e985ae9d2712046eb4e858df236e63788e930ea52b8676d8fa495bf16b40ec4adb89121ecc2434ad98886110426c852503111ece27a87b295af17541f74aa18aba172237dc3450df526ce1668a2291d341d4474495d975a055c61c48598e023ba442c495b8b0607aa474cee50f61239e81c90371d1a12bc7288709072a1b2a413c0f700ee1ec683a8187030a05246dc46fba0ea40f40628149030a03dc0b68077004d1b6e3ed876e8daf02ec060802687a701dc037802682270f4c1668a23059a0f4c0898a268bd319141f3868f087a16fc2e184d71f95154672d85418ed63a543b6411393660f4c1668113145112f673881ea82a71c6c0508f968227054c296811320f60f4c16682c7097a20543f98e85142d12f683d8199031e13b41e982cd0a9e39dc223846108aa12f450f8a1b1b522734063892c897b2a844ae8ae1097a2b7a0a9c3d3059a2882089c3d3059a288483d84ed059a26cc36683d3058e14b40a98813102a36bc71787f30a821ab474286f10936127c37a88e711d22b6436b86db0db2044c56d87770aa20dec1de8ad71afa11fc0cc895a8aa315dc2dc8827105215443ee86fb06fe17a438d454193660f4c1668a2882a726cc1e982cd14520f4c1668153144912f60428f8682a71ab483d84ed0a5a0b341e982c702a6126c6d7884b1e06285a0a9c6ad059a26cc3668ff502a63fac63584bd0a81054e356907b09da14b42a782cd13661b341e9811302a6055c2a0904117aa15dc1de81df03c633146578599036a16e440587b08a831ab483d819909da14b42a7848d0a820f4c166877706f2111c515892d20563cd41dc8a1aa0f70b341e9907aa0fb0b3483dc2d3131526ce1e982d3059a26cc4c5504583b207aa795c313208936ae1bd852d1b561f3c79549b387a60b344d98a22a0f30cf40b782f8a0bf05bc0c25043899213641ee4c5d88fa0f6a4d9c2cd07a6289c1e982cd058e285c09b83d3059a26cc515818f033231727a1c3b1018610fa62ec6dd07a60b344e6892d0eb71c1c189816f067a061417c836d015a031406382590ef227fc50f875b144926ce4d98af58eea3a0a4d9c349031e27321e9c2d3058e3d0c62e83d315ea26cc821907905a631741e98af51e86410c4d986b5022a06640c78f55058e41ec51e89cf147e24bc789816f030a417c3bb80c714721154519507b8a5a127c6d7884b1e0541e635a852d022a127c6d7884b1eaa3c0c80386d51d1a28fa821caf518ba1ad416690430d9a34e416690430d9a3d0c57a852d18ba1ad424682d307a60b1c4c686dd0de2212442588531c7636bc40c849b0a9e41e448f80f1180141e61bc82d3133e0b1c4c6854120f2266c3bb902b1342264474b83b9130a1fac0998e6ca0f3111c233814d1321410e4d98f4315ea14b462e86b505a60f4c1638313131a1b74378884910a61e9c3e28e3b1032153c40689a106da1de44cd846108aa11b42338993132a247c4c883e71caa261409c9042a0ef064c48f49b39e862bd462e86b505a60f4c19e833f136604540c78f5513c526ce19f8c5d15ea1ad416983d3058e26cc4c6833f13421bc44248e3b0f8a1e9c19d833d06461d643aa850b130a262409c817904720aba837c5630d9d40ae042902a9eab1b648034af585a63d0c57a8997031e0cf44ec4af5858e31747aa8af51e860b4c51a8997031e066409b89d9127241bc4068a82a0df1c1c189816f06da0be40c2877904b202b406280c714fa282c537875b8c5e0ccc22a875b055541363bc8e3895eb1b547468af49eab3d0c5408c5d05a60f4c16385310d5e28d445e88bb132e063c0cc8f0313b224e4429816f20ea060c0c280c70172206426484d9029229bc013854f08a201dc223844b14ae3d545324c5d94fe3d0c7fa82d3209a41bc62e8a92a0eb05ac0a2818298bb0c4c38382d3133a0b1c51d88cb059a066449f880d031e277c0b7833d1c6a06142af8563152a03140638a1114ea1984199863518b941be169904d1fea0b3438986b70d9a312a836c6df0555402e13a82aa9e872a1c53d82d307a60b1c35a906b022a41bc8368a3713b61b744068a8b1e8636bc425900a9e87127c2808f42a0e71f941bf506d858e41b451b507189020402837c2c7146e41ac08a86b51fea0b3483688c102de0cf438383131c6a0be434e8c4aa0db1b7483581151fd62a22787c16b1e1d41ae1698998a0d3051473650678de21f4c391506583ea08a2831c53d0c2e1d2a830c5b900ce1e5c415505f8e1a39bc3b5505d82d614a282dc435090d4166225905787ca10a282ac60d0e95414e0fa82f4a0a31c1c17c504f82e209b2826ca7f022a2672825c6a104d93c9e0a48f26a0930cf4188836ca08f03140c25045867a0db2821c2c705a6263419a8e33055e1d6428581c50c4a18bc0bc8989015a0cec12b50419b02055c0f48bd4a07f1b7436c8a3ea07b0d140628186a077131c2648e5c9f5f3ebc37950398a2a144c1a48f6b206f0d243b54e918a863a4281ac60d0e8d40ce0698184a063158c30e502f87de14a23d5c7ab0f3540b62f98720a057171c24083da95c71abc3568ae2a04f18341165025a04a409c664821317d140a638186cea04f081c1048bf2a04b31e45ef820d18e1408e2af86cea04333fc600820d19ad407e021901d8b22070a80dc5b51d7d0f4e27583d2a03302b40bc5017808a))) (q (q (ReplayFast.packedGroup 6 0x11c409848fb9206112c22d88fa9207240c22888f882630dcc1bb8130a1fb1fd440b50fb86e60dd404184f907b143ce23c837706ea3f32872c33b06d90fb605e83ed087d433e85186190ba61da2856c4e10a9d3c7e2328f1ea0ef18942d886889e2712ac1cd472386a63d7a2ecc59f0bb215ba38ec71d0a021c8a71ec4eb1e25373e04985dd21592e462a78e3d0ead2df622f8afe8c87064c491463d8c8618f42b74b79881a375a5b5c18f13712d5e005800d01bd1f0e0c7907680630b4401890ce8f1b06b40d582fc834306846e741d183a2018208bc4d509860592018cb9104de15345bc8b4121e60a1c14c829b16ae2dac5be803102061a5c0f987c30f1a439408b4b91972215344e490f9832a27d25bcc3610a960a4c5a08b5d042e2de45c087390efd43de34b81f2a1eb2d04879cb5d04262dba870c03321c136ae2778daaa1e31e5c03250ef8f2e1eba876c18d139143ae14d8748a1d3064c52450e7849e16a432b50e5833606344ed50e380660224870d0cb036d433e86790df949243760c7898ea1b7063c4cd50d9933e27840c78a88959f0cbc19a8acea1af26240c789ca97230b345c850d3876e120a863c1f504452e4686383150372088c17490d317220d8c5b750d5848207aa869d0cf1492063c868c2d1131d433e2a689d0a19b276c0ce8926a19306440ca893aa18f0c5486382c32191431e28d851905f12e460dc8315218e2e42865c7ab0145432628d85190a9615341af81f505f9431e2a5877f204e1e0a85bc23f216d431602690bca187152c3c150c180aa037a85fc3610f05013e0278239217b166c0e550bb8c0615ba85cc5b910161ee285bc5490a9a024c85ac05901bd42ce4e490b1930e063c4fa4847812608fc10140a5806a0dfc42380a49f8317442d48679086a3f02857c0331b0d42b61228202a08f0d1482350ab8c6a1d5a854c3a108a2109a853c69d04d9365e2af8d9696372c6c58b845116412c4e2308b12a14b11342298b14962711542338b129637112c22d8b1aa147174430c46418c820ebc21e438f8a720f9c2388607071e104a7aec53d1eb942860198f14a13f13a4228854ea13b041c0488026a13713a484cc5310a9d17d62b985f4a12f01648434f9589de16d47ca509590da21bc3fc8819084a12dc2a7407589ee01d40918164a12713a42338864a1232fcc63c821719f5423e2eb858d043a1872456c8c90b6a22b2846ca871fca277a6dcc6d91b71422641e8816a10b14ec29e839ca1030edc2e44dab88b636aa66ecc890426300a64ccc870426300263ac59105361b3a639ccf917f6084c6404beb98ea31cc5f5820b17c131ce1088c7298eb302c64c820919b92fbe5f7820d042631d25f7cbef040e2f8a83ec00d003a04aa81ec00b002e04aa7fdc4eb08c23ff200cc01900361f6a639c21718e5037629d86c301ba3922635c27918d53f9e7fd86f29fcb063c4ce4f4b803a04ba79acbf1041231da12fc5a904bd3cc61eb81e907b105260a4907c9d1b14ec30286c30e8926ce2e38fe4829326cc0cc8148959314bc2a748278a5e11842a745978a5e116c2a740cd81a203340134149859a052449643a786e2165c1d3882b0b711d6e0d481a703d51d5602184b482930b345138149058e0b3436e8a168df714547f384b2879316c48214149a1020b344e6875502260b4c16682c7069241d41e484c909b2136c0a48e8d104e1d6c72e9089002601dc37d88e703d6076484385531f4a39440228e4891cf010c02384ae8eb7132426c84db104e05243aa834902260b3428985150a7240e43b881850eee0314063875b11ce226c47448e78ac2159432d475b80ee42143ad90430905209e3aa8349136613b408982cd0b62079441385130a2a14ac81c8771030a0dac3bb859f018a031c5a3865b0aaa159c2b285d10b9223a41128f4b088e153c81288151e622b22413c75506923a3483a811305a60b3472e9089104e16141ca8e48904f044c00986fb06923a3416688e7008a392441386cb1f4a031c2af8563206e1dc43bb865a91cf0d247468e51095e239c365838d0eee157c2e44e5d8ab600442b581290d9639421e4c7550692044c1668f3503d20f2444d908887930d240c380c70306149c1e48391071a040424187770cfa1db21e4c349030e031c0c18515207a123c08083c9098e1b84724858515ea1b2a1e4c3490306149c2a58e5d0ee20f243bb859f0b92422e2aa865a9e6b0b1c3aa8349207a060c2938187017e421c06385250a2a044c166889b211201dc842875b03d6010c0dd84af098e13d472e8e8d0eee120c79a841aa1132274474508783b21b942d48770a10b044c1638077008e0e441c681eb02020764241863f0eee1db23aac2cd058e285c1668a27026e26cc27682cd0dba1d54515475b80ee04023aac75510de2064166889d113642044e689b302260cf4736816f0eb623a426484d9030a28a40638531143e153c22384511e96286a3aac2cd113a226c84089cd13661d6c37d8a2913fe1be419987549dd70e1481545e988e217a242cceeb10b21a32841c74b10b21d22840c9b305a60b340c7898a8a07140c212507f830e149426c84449faf3f5c17c507b8d3a41062c486ca9f9739247e58e509feb394472481091f9701140944f878a26145417d4f358b1a186c30f85631b1614e420686cb09693b9624085c707bd) (ReplayFast.packedGroup 6 0x11fc8f586af146e26641938dc71dc61bbc27791f89b8f0c146e345058a0a1abc1b087850d9a34e2282d0c90cbe065453391eb23ee13dc18286af032a151c51b8a850dba0c9c09c85051b8e1bbc73d91f98b6247e2282c539088e11cc23e8a7114b213bc2da83a123ca3ebc430850509fa1c7a8fcca59070a020c1ed51eb832a47aa8fbc18d032a26628fac1e9020147ce19583648bc70fa410085e2a3df14c48f3c4eb1ff91e4633887910855197e32f8f97832a288a650c5f301423e5c650465f832a479c0ba818d219a26648f58a37064e197c54291ef1daa29628f8c4810c8a370c1d480bd01860f641c68026a3df0c9c18286af09de47b66e38ee28cbf0c1435785ed0cbd47ae0c682cb133147a60fa8226a3cf065454451e58b6a13bc3f986f5097639ea8f1c37907b5478608482fea3bf19dc7cf51dda37a47628edc37b23b31394299849aa05b05048d14b2ba3aa14a2573cc031782038c61449b3810e26ca571cb2b15c62b9a77fc6e91dfd36ee373834f1f3d34fe2778dba994314dc183902c98bf34fc62f827719412cae1378ae30d6a2caa362c6c50d8215ba3fac7f507f5475e0e781ea9b77126c4008daf0fe2212c6dd51d58e1a456c8e0c2fb200717841f747898b6a1e226ffc3751bfd0dc61b887b89eeb14cc2da90030fda36bc25d884b1cf51fbe76d91c08deb1fcc3f786f51eea0f128e9c6e706b21dc28e8c5c70d15473e2c185c895ef0cbc1938af68f2706840268792a2cb1c043b99165226d3aa63b58ea90ee1473636186130e99472e3b98e1ca3931b0c302874ca38f16d422e8670a38b1c043b99054a387113405a9152a3831d2c3a486bf1b2546fe04283dea37b1fe440051778c8a45da8ddc56b0d9546e6080843501ed46de3048591044d3eae2a98faaa36b089c3428100a32715642b486caa2a3154c8c9510b8ac215a437591508b47168c2e447e78ac20dd42b283772215014602887e6a367040407b91b18192120a8d7c4e51ed92b4e57b833115a52d665b28b5904ee2e127bfc0471efd46b633c87688a1b2014286501588ee40528d5c04322fd46a622e8ec6a34f1a6436585530dd546962f880a117f9468e1d68df8a063155c8184403834e06ac11143ff87fe13fc20151a19c763cfa8cfc1b9045946762c98deaa3370424144826ca333042417c5197886214a23f1c03b0b020e043f187af03660c240da51958bae18628c9c55d0c3146462aa85630d95463e8c19040a2231be4888434386863c2a8c6c6e70edd44468888f24a317130c2945189839e093a8c3c69d22bd46162c4858b0969460e2ab85630c3142561f2844b0c6a42543ac518188962b228bfc58d038545f622381009f1302f47c4517b819203f28bcc1fb05f5400636c9000a2ef11e422051758c92032422051738eee0db28b8c1f504a145be19f8da09f9f0de424c8fcea2db13ac29786b51b613bce3528ef290670de48154637906618da8b5c1c1045945a62fe856ea2cf1ab46d851659dd21d2a7bcc3dd1ef20f6a8b1c6f910c945862c590169b63116c1bd8db10a9d457e2c886caa2bb0bd41598250a2b7152c3868dcb05f5054e71787cf0a6e17cc0a9506f8aaa41ba4b8c45b12e1456635a849ea2af208c0b2471f860a1abc38f465f86ca197c38e51558c62454c3c8866ea2a718c482b4ec79d8e1bca7cbc5011f2d179e2f585e7100d396e2df85c31cb52bbe36e86d915dd45461ba849109b9453e2f8866ea29b22448a5c19511893c0627b811f1e014526224845b14e1451e460819511193a7e2728e9ea19b43248665145a28a34b43418d32a28b1a1c3428d26a287304c13c8c04a283098c087513f8982133c0b2513d980212645ec513b9a2a0844666410f827a043a0e8c0c1075a074261fccf519fe126461f4ec1898a3b0289cc3530e463aa47cf51378e02191c3b987689d3713e4043816492f3139474d417788ca1184226897880d722ec45e802680d31b643fb8177224d0006034800100d51bbe37784b90de938ae36c85370d5e0c1471551358c5a44ce3ac8e8f20ad3a7e74f86f491c71394356849b0dea0f261bc83c891c323844718026a263050403981649d6b13bc299837b0d6a3ad2897c3511b2144b6380835d0ed505de0bb8426a2571b9c370826ca253032432a8442a24f151471d8803224b141479f49a98a66400a492c197033624ea490c921032206544924921935206744904e858db23a127aac4eb1ea939e62748e789ee314f47b84f1189d63c423f6c4e30fd936662748d98959f0cdc5674b1b96262c6a852c455214920d636f8834a24705140c04fef86223fba3c4c4f31d990dc61b887888fcf0dc43f350ad8a5a42b2789c58f1e253dce0a58f728367067c0d951218d3e158c2af865b0d421dc280fc2a3203d0e2e27a838aa23f1c1c745c3171d1544761328e58a23739dc2338817107a19ca88cc6e50dc2396c720876c9bf3123c6fc51178d5a3ad675a849aa22b11441d084249e7b14a404a8f3ca22705bc2a687070a7a14a2887c37306ea13d4887511190d238bc38d510f810a0f6287dc47d21f544361b985690ab213dc2578e49024a1b2a883c087220d442e32c8444a213149c3a5510585a644127fdc52f1ff5441e1b9837509f20f72882c8c5031e221a881c1af17d608545f7510185da14a287fc6eb09b9240e383874a8263)) (q (ReplayFast.packedGroup 6 0x71409c82ae839347dc0ca82d1144505a604084ef150a231446088c3117e16d41688a23059628dc09c86dd064e39ec42488550f8a1f6415782ab04b2097412d88590632219c50691f3038e0724139850714ce3dd40b48a7a8a0f040422384730f2229c20b4cf0109ee14ec2478e7b10a220f442487a70b6a1c042a584ef0a8e46a48e385e50b9617ac11c874b02f2059c283816905f23ebc3c58761073e00a46e084dc90cf0d4c40148599dce0d92401c31920a51fae04091b28f93011478945e9869e013c2a391f7010206542f48a8b0db20cbc40182cb144628dc09c87c914f625e475a884914ce1e9c71d847f1e7e03fc28590188f93020427783b709ee1f241d08a7108f2483a3e4c53b0db21c1c89388490de61bc42d886a51c9239440228fa30e9a0c643e482af038a46740f547c98db21f2473287eb10d64492401c2d123ed17a63838195010213bc2a381750ee6472c75d82d1229a451c5118a37141a04e436e91ff10b229ec24689791d6a212453388030bd2219a42cc77315ee11fc42c8eb895ef13dc29d877309de0edc5338fb70d4a2164771844708f2212453887f71e2d219e1d08a708b3b16d47704423895e3c7472843a38696369a034c4ef074201a21b8c6d910cd02ee29e861723f9013e8fb8f55032a0e8c16882cb1ff22bdc1a7854702ea2a2c5118a37027202ec53d848d09ca25e442487a70f8a38ec40182af1e7e1d64029859d0a1605e42118371009d02ee16580830a763c047f580bb06be3b543c18d0e81772304462808303a202ea802c8490a0246823afc11d22810e8e0ca91f71eaa020c1a78547059628dc09c86dd064e0b4451183a3141a1d7c53d8979109221543e287d9055647cc1398e9f200a299a3afc8c1118a020c29d8f011fd61d7c6e0c14120291d7e76a853b1fd6020c780838b118223142a5901523461b843af847701863ee46e1475f950a283453886310ebe36d46e08d368ebf343c3af8d0aa02b14ec247854b0e0e37cc0138529012a03da1d1c6dd11822314041815101c208bc1a9901514e207448688a7b091a13944bc88490f8a200c15783a3074a072c3db879700022eca868c0830a763c047f580bb8176009a0e8c08303a13fae27c812323a507460a081d09eab065452c4f098d7e3e0a773ca23060627d2761c3a922513ac60d681ab05e93a8e35f8ee69d3f11f40804dc58a763c226ccc6c71d61238e75c82971c711b563b987011d710ee60648649101d0e1e1e28dc51cf50d3e2828a4f21ba238c35685350a0a485c1a78a4b070e290473b88150fe636621c3c6ad01060b2c7f58a2c869f437490b88e30a0a0d3c52082d114320ee41658a2c869f0d3c23f90dd242e141445488a511c613943568535092e020c27c8e9f145a050c16281650d9a04447618ea31eaa1b546d78a5110961bbc2d883db0e1a3e0c1c392129d3f1ab47f548e38a0a4374523834f1d3e238c2829217149613ac29890d1102a1fcc1658a2d0dba39e45204e9f88fa3a7a868c54f1cee111c74f8a4091c70d3c23f8e9f059614e4886848f0a0a485c4528a2d09d614c436e8a4105a228643578ee323ce21242288e3b148a238c2a483e70c8a1c3429491771e3605cc0b8805b09b201d40134e9f8f66048c0928e9e9f7f183c1164e9f9c9e317474f858523750e3e2a483e7071e19046de85291e8637ca74fc4f70a721ecc1c28083023e0f646ff83eb241138f67608e9f07b1238e5168e9714a10d3e90b85051486486c7df834f21a2141429884eb148e459c525808309f211842a78e3d102620540888daf0fe6238c0b2434f9f7e141486e834f1486291c8b38a2d0d5a020c7f5c6dd1d850d3e86e8fbf0a0a290c28281430a6213ac5239167010613e40b281111fd63a8c8de834ea2cf14c42758a4722ce290286ed21b21a314144c74fbfa42e434428284eb0a6243745218a190d5e48843c28a4b08c2153c4088813102a38ec71787f31f7e3b8c5288e1d1459488635784f71152229429884eb059628b436e8ee323ce212422d844b1c7629045228e970106488452852239e02009a868d21b0a0a4342910cf0123e1487e2c585891c9148563578ee2869f485425d86d5069e3e7c31286451ef6291290ec4530f230e8405a86310f21486e0c79216a43313cc36e8faea42f1414524483f88e620fa90ac6d914a1484e373834f2425437628290dca42739047cf5211831e26da88bc55d0c353b0e27c853109d63fac88b91e702220de42238ec287731234357853109d6151c1dc520f810204021dcc6dd02723b8c8f3911710920ee4401520d8dba479a6b2c3090bde3592369c3a10da5482e1c88414a3f30c248fc520988fa0e1420a4e0f80b6383a8f1d1e309393dd622e8f74a40f0b444cc51a989de46a2282d1f705a21412902c47f020145060b89140817702ec07b520388e60fb2900c47f082d3aa637383591d5147fe05680b501fe11e453851fd87ce11cc20c4e9f86f23a7a8fdc581036d47e62f7871ca3d7295c2248a6e94030cac1938a00a3bb0dec8ee8f96a3a70e3441188e700913e5e2248f8a9dcf39148e94c5d870a020c62e45059f2e06542828a889b8f114c33845058a0a432232fc4cb0a511416282865f08fe371c8f583050d5e065453d8a3709ca14d436e91171dce419a32fc1950cbe299a6e3d0c90cbe06540c68a670a0a) (ReplayFast.packedGroup 6 0x5ae0b58180993f050405f81809377020c27c8539070a1ecc23e8feb07b2047c79d8dfe8e9f113489a46bb86ce0b5208cc10309321a5c08c874f0d75268e08c87e18fc20e0a490cf790915190e49089a30c8626ea62dcc5b193e30dc1398c92993f09f41388c5698b7327c62d82771a7946a65e883c11ab10a461488d88a34316143654017802e007406c41d1889a07428cec62d20e145de296852f14c943be87781b2a2cf16c437951598b623f9e2758fe6a2af1abc36e91eea2a71abc8f7514d86aa05bc7af8da109b6373c0c44e2789d616d473b8e270dd9450624a848f025d3cce3a18f32a26334b43348d24a25313dc0919156a24b04fc714818101fe05ac74e51198aee06841bf87dd0f694246848911896570d540b7870d0a962caa789c16f0e1a395c6e782fa9d4f13dc7534b839e262e0a891c0c51d6541c63fb8e3b20e142468918bfd04264242891c215042e2fca88ccc8317be086484850fb86760d2c16a50658632419286ec10702511b4624784930da143461968fdca17b0d84027509582920b52838c42b085212ec7a7505384ce0acc01381bb03d5413626c8180a033192457e442d8eb23a3c21647878e1a1da204ec36f0f6a1edc3ee87870f2e0dfc04e8066a02b0f041bf500d843a45fa803c05700b613740b082d49ffb038471e8aff08d62c3a2f0c5e104053fe60ca89ea9fd3044c16a4fe1889a454a78bc3131e2d3c461a38f109fa313848064d9d82e2367224dc4e109353e0e3718f829353138c4d44e5d89f244c271ac16b2245008e0118e5c8f1b139480346419d6238d231dc68f081a1a221a7c3e70e0e1e3430584710c7619043a6858f069d3f363438681082d3ede307847b08313ebe1d583d69f470d4c7cf4f758b221b427b7c04303853db680f91ab0e993d562c486d09ea70ddc1b9841a9e9b1be43904f178e0e4132789c495092609b2580c65515f91fa61d7843e873b1fa41ce8b008fd3119c3f44f118eee3f8231dc7110c76197e2a483e708e2197c78d4add89d62b72761c4771d85026e1f5809a9dc312447e84ebd841a336275dc3b309b938f671e896108da2c02757c41b082e0f9c2444e738d0a46b271ec46908ce25a271cc5311c4537963058ebc9b4f182c23d84129b3b099c0874d798c8a1e1257ec0c908e62bee1f3844095df185c3a64aeb8d6a3b8a56ec52d22b11f863d087e0893714b424d48f58a923aba453c391095d19062a483e708e219046ce86070bf6096a451cd5d0e2e35e237ac7dd105118de32a854787ce11bc7cd43ed86a615021e4c6b523b50d3e2a4864104b715bc6de8e7281f30f9c2388fcc80a711e47e6404f84ba02040278a4900a62b7431b8da70792013c5258467148e28b450c852d0d6a4832029cadd0c6e0f241a780530a7a0974027854709ee3c0412d812307da22a445286f508e60f9c7a180f9004d1bd62778547145a292c52281390dba16d41d086f51f5e205427e8e7687db119c52540f9817a03e212dcf0109ee14f47608d8d1ca612bc09986a506e60fb445288a32406096a451c4ef145a292c52286dd0b6a0e847fe84fd1f5d0fb627b84af06e6111c233839d11ea0fb412d439d88ce0e7231bd20500a517ae2da911a87932b746d38053079211f412e80830bd6013c31b47e988aa2bea31bc4f90a8e28645168a4714921ad409c86dd09ca14b47b687e9022216c471e45eb84ba014c027834f079243ec45285ea80d30ebc26e4053809e29240278a4315d601a4029804f22da291a034c04f14862b7412e84f7069e14ec029804f08b614bc5758afd15de13ac2a788150fe6204471d87c50f4e294451688a711460cd471981391dc61d64157850b0a121bfc37e91e50d66166c0bc8069100e08e431b4afd89d614bc029845b0a9e0974027834f15ba205438087f309ee14ec1db84eb145a1b747718e790d4a292c3b98fb695d7013c6d38a1880a7013c0298a4883a318b47b7885680a707441e4804f1486013c56e8da71c7214bc57784eb149611842a78811102a1f1471d87f314a228b450c88a7114604e419a88351c663b8c89382af0eb21bfc37e86b300a642f42cd8de495d31a947714add8596097256ac52f21290f260278a4083a3013c524804f04ba07440418a4083a307440278a4283a3369c12e804f1d760b2c0e88add1b4e013c5258461079204447708a46879313ac29784610a9e20543f9825d009e3a6c1e486dd143225e452343c9902a1fcc4098daf15aa2bac35a91d907921bba56ecadd15d22c0457e86dd0d6a3fea0e8c04f04ba3aec1658a4104ba3c041a7853b1fd613dc29784eb009e292c4548a2d114a118436e854f102220543fb87f30de616c477d8a452386280c0e890149dc33c4450c4ebb809e41c45204e9f9efa153a746cdf31e9a009a71cced504b937063168a449b4f0b4412e4af78e021dcc71c431f8c2e0c7c8cf48598022008c09447918e021dcc74683a28ec31a947e446a9810a3a7a2f5c53d08fa021472783850d7e0f6c2e08f531f8d17a672884b509ea375a283c3791df10e8e88c876a873b114458543278b160e7212ec04f21bd096e27b8f99095e0e4401341c98212010c09741698d523fa2027c04f069e17a48fb819502d22a140e4826f15161b641978e7b109221543e28e3b0fb21d6442c86250c5a18bc5388a0d019207d41d18253146e)))) (q (q (q (ReplayFast.packedGroup 6 0x10ae44888a9117210ac2a69251027e13dc716910a91f714ec92248b991f610ac46688b9002615942b48025004215842ac801b1dc21dfc36488d511a201ac3568e9f045e18d43308d84a4c318d419687589dc322a41bb8491222623ec21588d51162233436c88b923a63a7e264912f113123ee215854d115238b4885813f24a110ae0b7837306ea008400d83550e1a3b8429592611cfe061426484db015a3d8c72b91390f0a189433f80d90cf619dc1eb9201119a13ac21588fb1d3d49961aa816f1ed644e2930c3770922444c458835520be22e446684eb230220443fb844b015a415c31288f9a4c2395a215c8b911f6415c21583a111f1498e7b1926189b639fa92fc52d0d6a479a92ec62d0eb112e6225852f097212ec2a78f7d10ad496e04183dca4b319e433b8d248ea718b436f8752a4af065445442ad855a0bd292ac819104d493629d837300260094257924d1c91494e36c91e6923b244c356891c90fb067443e52518336221a927c6dd1cf1486609b9218a49b1b1c094510d827e442a881c0c5158d22260cd888890eb06540ce8874884f14e4886423788920f941d08f97046e109a46fc19511bd08de11c8237196136c62708db08fc3440c3f05125a24a31ea925c19d127149163838ee18a9a05bc770523f89ee48fa8d7c51f0a3213728b4c079020144965fa82091995211e2eb8846a213145488450e58a7639227fbc3130622187a7efc60922d13c5e7fb82030ac609b26d2c53d11e91d3e84f83a11fbd17664fe85d913f636944f5874f24923ae61998eab9dee27923a7cef70e0e38b40b78e6d067a0c4c82f89e9099e0bec05680c701721b7c2f089f10e9e444c4f74da59b4a0ca419689e9224627926d2c5d913ea38b44f48ef713ca20d4317886d0ff2066c4c38f5b015a031c4f88455085610a425b850909fe4022645c62d1b49238e22a862d1915176692289fb13ea27dc78b85d9130e39b487245d99e2e224c44a85d913e601d427b8e2902de363464f8eaa8bb3224c44a847f1d9e238c4f389f913fa182c29e8497235e27ac3bc91250d22176475c868d018e16142cf86cf0ac619828d7c6b50a5a224c44a847f1d9e279436c84eb065a46bc378811110923b4c71d89ed0eb23cfc7a786250dee27c40b7865e91c7238c3bc89eb05a248ca471c893112a238c2ecc47f0c1614f4291870308261a4434685870bb13c5e09f89871e2e4392922d24513f12b561998ad4a48b4914924ce2d13d1491e0c085251ca9491636e89f513fa27bc77b89e506662b544f880c71eb6417c4c3833d21c9490e43687f91f2d43c601590f0a48311ac62a501b8cba34da62ac32d2035188e759816f1b761c343118dcf18aa0c8291fc12509651e3635a86dd0f1948f674089eaa47704fc897523981a63bd291bc8e72039417624a905c85ef0bdc17f523587d2106a24fc535093d0a4634e8290a02b00bc80a449f89c6127a919c19b130d43960cd89eaa1070c4c8724add830e061426d8527206d268e23a8f9a822b045456e46f58a761c0484145b78b0619d430d437f8aee0ef4334837f0dea16da08cc4990af6040c08c85f3134548c627b8e48a17316641e0802f0af644640d085f1217148be29c8754a45b040c87b522b80823ed2914c73f23221882913c92d0d5e2502912c5630c410a8615086caa4430a8480e482f893200e4081869704f620ba904c58107021f963f281b2935348244d44755808e1d5282ac779063a415290dcf730a4e3d9290bcf2709b9322e64590aca15313ac228921721521fdc3fc881110da153c2808f3ea42f13ac36c850909fe21927ffc6ad0db23ffa7a7d09f0c6a20443fb8e3b1e9e4452906c53d0c2e3162904c7fd0fee3e5a747ce8f10ad480e0b78528a3ff0bc47a251fd86a2061a8f9c53b0a5134f609f8e291a7a3a728e9c32d15a908962f282248bb7176c1f74f858a7a185c7c250158aee40522cdc16f0e1a0d5417d41cb8b36173c11a81caa3971b643ac51c78db23f9a809c32d0c6a1b6480951c38b0618628dec35d01a61dc42918527088a13640c451af8db246ba8ddc7130a0946ce065824320e946be35a91aea35b06b40d582fe958f04fc0c048dd91ba141448a4ac1812a036255fcac1158e1adc55f4ac18d5e1ad45605197980203b45df40e99a0e342c3328d0881cb03a40728b9e98e3084463851178aa6445a8bccba501da2f5a6d9cdb3085e0fba89ac6d912f143be0bf9196a1d311ac2da8d1ca00b05b40c04fb1804e37cc8bc406d80da020c0ae8fb09eb704fc7904da58fee38ec42b84bb0ea534ee36c8e26993b1be47ad4c9182de0d446d24c8ba0e22042630c4eb0db216d471390050dd9316638383190e95315613082fe989f181c2b74c358676080a617c763049a1972616c2050c392fbe790835e96fb2df44b34beb97d64324874893097d743344e84bdd97de2f745f5827f04e231525f7cbef185a327413d8c8a985b09cc1408c9097df30b4617827518692fae5ee8c4f04f231625eec28304fa09dc69d47e197d62fbc10c820f17b9027e01d803718c100261418499033e15f41b79135036e027c8778008813f027c3f0811aa26b12643d690ef8f42046a0dac57f050600dc0da5033805e43bc03341cb839600140d1407389f237fc013807307b13fae1a290329ef30d2457a4f3b818e11e48924d3d81ea) (ReplayFast.packedGroup 6 0x216429d848f1f1e1d2c2fc88211dae0fbc81785290016003c03b81eb0b5a053c0be836c88471cac57086890b4e16948d742eb8ef24b9404c902506720c6c7c792e90226447c42c8cdd0a7617e4302836d212a316c7c0826d05d6007400780250e0e108c41083ef1d314ba63bc88e4a5cb1de4974809906724b946ee910925c54ba69728591059a070c01f8013034e0c6c3bc85f90202044c0ed867919ba4b3c2b792e7898a131c2d752e5a5ca0b3473852e58ef21d1c96f829923554b8e38382fca5bf4b340894b6f86ee2dba8faccd117f6083467c4ff199ea2fdc1068ccc86370c6c8fa4f2b9a023fc46444e8386ea0ddc21e842a91cb044c29d890286371a0c23f844701320ce410787790e8e1a944fa88e5130d02663bc809925c60c6c795874705363a0c96f52e381320ce43bc89030a763fa204cc31301314b861318deea5bf42448595083a106080a96ec43d1f6b373c32485e1087d239627689e913de2b2440a87f31e0627e204cc77906da3a0c30585f9186a024c04c80fd0902044c166853b11ca1cac00680971e823a6421149038626240a741c60d0ef2316429d811289c714cc271468d8d1a167c3484cdd8a761c0c35f874896df0dd496e842a96d3337468048e59e820074006853b1f964b3427a8fb490b306b4472885918b518f6324842b0c79208623c882096832dbc5a0820d16d10ce619c8e82a3e7123c8f94e838ef23a0a96dc99713b2063c53d52d9a5b2278a397c73f0e5e4b6a96ec479087d4b6e3518ed6a5b3063c4d052d781961ec296ac4f7259d4b4e23b8ec487ff11741bd83fea5a313ac2a752cf8a7639c491b90e4a59b14ec25a52cb97b2084462352c9a46e3922963c4350aa138366448cd90412300a638c5d10cea3832321c6430417082c10b8c7084172f7c1058be89e9700347a552c5807a04a2817cf4121ba40ba961c6510dca3e8a384c7090d321dc2960c16f05f537c62af8df0a0970bd482582faa57f1c1c577c53d15dd4af62758ee284cb099435152bb89f23bea92dc0c701f936e636c84eb23ce14046dc500986524022641c13f02c9190e6418cd304122ff20c6c643031a496c0cc818b1555496e32181970319135e26b84c724b54ae685e89daa56f080c2f081730a514ad60838317025d456e8ad8202a5670674494418d8c8624c40cd818d129d3d261aa8f48a563024c06c52af933211844cd52ad933626243188994a557290c533819b13254aa611a87928347023410481a2a54f152c2a4865ca54b14f420c479380561e4a951c53911e94a8629e84148aa310ac32d85510cad37ae2c682211bd54a7e11f80f6a53b3f2c096470b91ce08b236dc7090e16391436d529b8d5e423294cc1a903560942720c7090e16390436d4f6180163d8294bc15f01ed3d060068f40a52b3b844e85293831624ea948c18f13c14a3e90f86890b0e16147244f739ee60b52946c4d70edd4a2e511819513994a268dd89da9d3b3a740b25287996a08e467e495b8b1a256a942c19d12814a0e19492819dba3c8a067c351019d49fe16890dea4fb1cfc79b527b93d227f419a89c8a4f30c544f54c2f886a19fc61752778afe06da933c041064d462e2cc85b89f8b167c7e2511987824462368c2970da13f1624984910b063f12880c5d10cb51b4639f86d09d3313048c5420f9d3244045f4820f17e5440610c821119913a665fe8cd3041a33ea368c5890da12c5e2a985550cb12c56234846d162d035600d802101a9138e2718e9892df2c54232846112dd2c564b6846d1629431626b8767087910de2a484cb086e14a2709c4ef20011ef632c8e1f1c25068e2e78235218a1ef40d142ef85de4402700c6e31c0144f65248925924a26640ce891e9f8744f45fb4f4982de3f0a4e2c53109d627147a451db8d5a476a1f6c3c1070100de38683ec801300dc0044f1386aa3c4a88cc02f223104c629e8130a0e700ec839522d81e6499a904c47d22d120be2be882e95bb0d2456e50838ef2420a8f8c03b241136c62978db0870716041c14ded843a37b28eac27b245916de2e885b6a3431a648d04f098e1e3c223f3c7e70855400e04c90028bc302642f050f3a1e610aa7e7d0f323e1139e2738fce869f14448ea413182620d3a8aec34b22b945562269154a24f1b64893527589e63a1a8adc17322b53cbe2998f2e95d713945754da78a7a369a772c0851dc93c263718f08a39314ec8e4429f853e010c094438380760e0a939c671211242b2938c13f00ea23a27c1c70f1f0541ce2c09073036549be4a08199151149b6542899b033224f2935ca23131606644964caf84ee09ec65748a78a72229a635c54d0a52133c0c14c3798d630da4bdc44b12f549a60d5800d0042024c3d8407d89f201f40b2526781da2fe28fbcbe517fe08e45eb51bd996e34bc11c8c24a3270a0c69c50dfa32647dc86f519393a226140cd89daa2970cf4063905e993b0cb464e510b8caa46f243bc7010ee61db2282c04f0a0a21da479c3730d4a1abc356889d247e22f2215d10b0856441492b88f2a217452c2154ee1809e2faa215c42b11893a7e3568e84885722442158e811d3d0a8e72482a3095d3a7e7168e9f059a3fa274fce6d099238b419e8373004a23ec45c830f1d3e0c3c1b984b31c920a247524e9f9d3e0a742574e9f9c123a9245cc3730026009409491930965)) (q (ReplayFast.packedGroup 6 0x39c052496d92da11844b840a5877a0fd42bb80a492db25dc233896c8fa718648e192ea8e3f1f4c38f52fd876e121225ec0852056171c25e4f93886a3e4a97dc5e51e9937066e08a50a35302cc5225175a352358a852d1750c5a18bc5044b19a14a2c6422e8b1e8163013c52640af815e02c450452f993ba277c2da89d2a2eb2a4450a863114f12cb64ed8ee1150d2c9652686ad1d392b3629b8f4c95972b2c596917516492b2e97c8acd0bda2b2a8ccc5570ac6186a86ec12921ba466261ac3e9186a390297cc5ef0be62c8a92ecafd154d48de71690dea44b155c91249c789ee39c491b923093870ccc79149c19386271c2f989c0938717bc2f889c2a48709ec1554ee182ea3b82914ce6d20d213247838fcaa01736f4805513383ea41a482550498ef6412283fc635089e02cc8994feb9c5a0b521a2c3451fd6034c83f5223842e34ca8d9c6dd026e46ca751c6c31d4547560dc81eaa3670c9415551ad99e209dc64447e7863218346cf41198856031c5b787e6819f05bc0674039807204628c3c075244543be769811f1bfd0a1635691ec838f0a14787413b838e04ea79ac62d1e6904ee09d82aea1a30ca492e5053864639f2811d0d1065a3b72805c1fd05f53ffe3fc88569fb30f9c8e94db38a3a36ca1a7c525069d178e38885e29f9f154c8114ad981a62b621f6c57707d93c562728ffe8deb0dd437a45958e1a1652016c02d1e29099638782649e630a3c8c34e9d8226291a453c4f7114d18fe31f86390c8a10ac2b7475b8eb6414a04ec02b0139188e1a686229d1b3ac47464e6189ea3f3a282c7130a09386e2a490ee9b6714446d9434f8a3a0d3a150c591054134362c4922899e706ac8d947618fe61d82671c3851e6131ee1ae85408dd318d4921926080d31524374806891f7239c113407387d61ecc1c2847b023e01ca3c8c16f0e1a0d548d688fb0f212a961f28e60953f04fc7148e9c8deb15642b48fd8852f1dcc37a41b599e60a5c1498285052a343463d8ce31882475470d81b48db70dd41bb900a8a831b6c2a04a9995322a9454f504f885611e47414e6188923ce2453c123114d371e17a904f05f5366e3188dc6907319b479488390a12398200bc0171b35474e1a880d31cd210fa722ce591c89032e08f8123019512e631a84b923a5043e08f810e9f6717b47d951fd835206ac12746d788561b5a32fc53d0cbd26ce27c89b283831d7c0b7813f1c52327c0e08026a18f18348324a99865a2a627ecc63d06ee3f64215502f865a0ca44aa4e2580b613726d6c3651c4a4982567c32d205d2a96195832515492a661b08329159e2a620b5c0f71b5a01dc1e98f2702d5393629e8e4ca05f40bc1b250bb862a06e4863503581a62bea7f6c16f06a23fb26cac0d323f926be1968329135d104e18c9034872714f46ca839308252cbe35b8b2e9ec7185485d47ed874211243f64b479ec64bc43728b46a5d7162c1ed407f80fe07aa96bc35d221641d421592d6a2170d7488580d325d54bde39c8784a5eb1b9c1ad91d0a5db4bb472b51d18ede47443b852f390ba18043ed52f186aa3682943d28718354bbe7b192ed86aa4bae26d81868b2b0d540b782fe86ff16541bf52e986b6437a95fc55f257d391632a842b1c894b9604180faa5b714540c052bf8ac6196a41fc0c7107d14fe29f8f3ca57718c488a525b88c219c27d9c4610cdd03467d980d1004d49363b99262a4331b648684061817e01828fec13f23f947463808784a35f0d5482f50eb83d60a4c8754da981a636a2427c66f106e20e43fb8e2f109e10a2281c5430dba16d42298e7b0742212490c87f70a0545d62f889faa23f11e48ba4ad58dbe2b52830c1010d0a08b2720c5230a4a0be2216c42d14f533763bb9262946b19a467c43a39c820e8a0e0c1c1204d244e2898523082924464898911004d10b666e8a65085a0b4c523923b117510b621682d3148e067453e8a0b148e24e40ca89d91eb638840638a830f0619743178d36885b10b451a8e2d13b128d61698195148d10b650582d3148e28d42168a83117b388445dc19513b110b60ce86df064a22ec45e893908fe29fc275819513b205bc09f8e291eb6327c05680c714de498431a90a9202621ac52b85b10fe613e404183db07be0e241cf84cb004e10b43af83e31442444c90a8a809d9f11fc7674c4f8bf6313a826c319257d40be7128834a01711142154f8f88f64742762c47d1d89337666e8e2d25b53cd622a907099bb3fa44cb82cd19b939a626c818699df133c0c34cdd8336291a64cc31122992b0668d83c117811f9604192ba8e431be436f8139066a38cc434886b1c5e399438d900b0e4110de17382e5200614a202dc05b099614a421b8ac087071f941c14c5b88f2496a5c7c0c71eb52b661a8864915b12b86322880e90b3066c441480f818e11e4220880f1043149482646eb8a2a0bf22fcc6dd1fcd108e64c8cfe867330ac1408c86840f333c63f820719ed0c7634c86ea80db058c036409985a602620a7c28319dd02660a78099063a1834114414f8626053a18dcf35198d0bae026859920c1053e18d809906721de4972902505d6044c66e919b059a052442c8f411cd21b0c252924d029e1cac57084230d1204142d4817d87a607aa0a7c77925ca026481282eb06720c6c0898cdd233605245c78e69094a493436182cd1e82) (ReplayFast.packedGroup 6 0x2a5454184e905090c561498127137a0b0618789bf0527049c1608361135e25fc3bf831505264aca4bfc97f135f0b44160830103363bdc71689af250226324bfc9250583049c18a830f13d61dfc16082939cfa0a4c16c8e0c85830c3c4d68127061e1dfc1608a4d09d61b6437c8531060248dc77b8a2d14060ccc1b88aed12fe219276ec9d11dc22932756cc892446300a71bc9a10332250a588d181213e29b49048a60961b12048b4497f90d2111c2d88e2f25f61a42160c2c115120b040938a8b058225fc1878b2c872b0e545434ad18a2a3ab24bfc2c112af0c041878a49250638b451b42c192ae0c3c16089e1032a293a4abc12705822a5c1608a8f12ae48ec160830115261b644bf9023142525fe18782c1149d255e18782c126211d4e4ab80d312fd0b063a982c505812a8e71689de85830b0491b49bf824e29423a9c753137e2b445518a3895a30d84568932d161a28ec77089ce961b1be429883010dbe38dc84988691c5e4cac0ca90cd13aa1aa44e94ad195a214c45518a3b062a27a42f785eb033a28bc14a892e95471be45514ad18df22a8c0cd898c95470c0471b83291db926fe09389bf15212a6e0ce8942937f1d4c093831513fa17bc2988a95124617ac0ce8a6112860a544dec19b134126d63548990924706544f14863a1b627723a9c30f0ea6049c5288a4d1496218c7708aa290c713ac37c853106020c544f585ef1e9a216c4318ee117d638ec40c8f471eb220d441386251552497454d4753861e049c7ec89230ea628b2491c531151a2c444de86d909d61be49838e7d171e0a54191839d10c91d4e7ec81270a620c0452886f9062a27ac2f78f4d10b6218c71d88190ea620d47918323137e13ac2a7882708da39f44da8922937f26fc5868d9515a13f665168127149613b40a885310602294437c831513d617bc7a6885b10c638ec40c8753106a153c4138a4514064aac2238fd8836b066c4cd4127836a049c18a89f8a4f3066c4ce50c5988e345424c8d30937306b40d58594903706ac7ed881a936f0f9c86249b5936e119c22a89b51cea26e2939c4550c6249ca8c6d335231a10aa731c9850332249a311d291133d06d631181b5062a27d21f0c4f5010a3b942e383e123a92a7e23385b51fcd0a5614a8ed28c470c3c0da8a9f1dc2188a54fca9f036a066c7108315130d2a7e18781b524f105660ac8e630a9d071e27b8125038e2a7a4d6cd511261188e18a89c8824f049c54981b5824e4a240da928d1c424a620dac30f024e4a24942930b251a26b41028301119e188c5098355036a28f2985d2852512049c187928d24ca26b6027819b13594a169448127250a4a3294cc19513c14a360938a88a513049c88ec30f149d049e944911d024e0c3c1808355058628ec93281b514214a26093830f14994476093830f1eaf2934579ca87032a277a578caf108a22bca57cc46908c62be2093c2d1024d0e569448a48824f049c187830104ba0d541619265072a066c4c681b513110e56187926505860d541808a37036a283212ec30f21bd049e94c928d040a0c3c18088a9114a09744e883550c4628b49318785024e17942f98a4308fe23a47ab8100824f1b741aa88a5115213ac29890670d4a2c9488e88f91cfe23a431f84c9024e0e542595299a51a0c3c985528d861e2922862c645251a43143c3528fa15a115453a4fe3833227d2734c0c71cd220fa1a3c647068e4a643bb86471e220d1c7f185410a264a3a946c645251a03e28c6c65523194cd61ac85409b8337045254aed9e4a3c8c57653338bde17cc55b50e7a1ce09520dac325036945e6318850281cb03948bc4aa18aaa2a8285ac093047e42d28f4cdcf20bd178e961835325323e8c3708f630bc63d8c2b781bd23d14cc671082d49ddb1b74776532f8c5a2652996c32f0652273a995c5ed159948b619a90009d0f48b45db80f1173d1c7e37c86d90e3e3a1a994c0ef17ad4c9e19789caa64b284454a863514e94c8e8dd89c8a64311844b14bc982022faa5e3cbc7179138562e88e14a51f131c947498392ee260a98fc16f21bd0fb601783eca5d716a40d4865525d544f604190de96372c6c58e8b2308922c9a6adc54b05dd3546492913d131d2f266ad8bc90782354258ccedb0d46364a589cb1316312f9e5f38c0917424464603531d83c6040298cd31917e53ba62c18ee8a637175c0d587db0f0d4c6660d80e719ed4c4e2eb9312a62f44bc86f53158862400a989c707256d44f60cc913c9dd31f6c989485d9dd22172979c61325e54c1e98389689ba70e146e953139cb61da2983c19d14954ac61db848a9f1b013498348458a2621127b4c5131ed1384628a8f8c9aa7485c708496f88d625ba5e5c05925612f1e5e58d5307862f1a5e5c3bd077e2f2a988ca4f261f066c4cf530d8a721b32985c9310332263a97fc1a725fd4c2623785c8a42f153490b46e39e4e062231ec2bf0dc618f2055c9cb015e24aa053c0470835000e053800301554c1e0158066a31b0d648c653058332292220ec54908620bba0e5c41d03954c0e539845115090e661db8398841306ac6de40a9841202a2980c0a90f5642ba054c03301514bfe2c8863ca5d709242a851c393de112c4f84f77a112209a58ac6791eed25b64b6897b88c62c524bbc97b12ed029604480a4a0b719e482d4fbd87ea25c67de80aa814b))) (q (q (ReplayFast.packedGroup 6 0x2ca256ec66b19f1257e3569110803b00744a2cdbd1be6009c17c826b2015127e35b849e87a72b744a2833307a525664af895306622562569c2ad13bd2b16234909a953b2b14199833515392b165698ac495bb0cd41e94ab78a5e479a0acc53109da05624dac52d23cd25b62318ab692ab13b42798a86928f1abc77748b984e633c2442c5310bf1220629285150829219623089d490c710fc22083af1c3d201e03c80f7020211dc5ab4803867a01423e1c96d12751e9e506862f15091c6e2728e9e8d67103411646278fb63d7a00ec173003a2b72285c69f23350f4e4aa8337128d0cee937899e862326740cc893e855f1b6493a413982720cd47338e96855b13ac8004225807a43720c5c021002a003400e8f1682f31154236893680a301443e192931331059e4318a8480a3398c4ed401782260c44028816f067a005c29d87071f75005e02882d3059a0b1c00b8167133a2a1c4668311067a3ac40b781991cda41a482f836d127e326482580930ef606ec0c5416780a20b4c00b833d02920b1c1888167207e2a2c51b8999151213cc09b86af242a40047428849066618943e28a0d03ea0ab48b8416789d60c44028833d1d6205bc1698149059a0b1c00b903f02ce28f44c688a1147e1abc298915324ea1be4742844710961894717871b0bca199c0cc8a3920d2417c1b6892f0d16412c04981e50315059e028833d0622059c0fa8f871f620bd20b3c2c7059a05241698051002e044c824816706220cf4758816f091e39b4737906920be0db426484d92096024c45c9217037605e40c58fa709d640040cc83331255062e1e9906082f313ac54b8531242a214c71b881918b62c4453c416789d60cf40b783111342267c80083332266262200bc2d3059a059c386801682cf044c1888f490e1a3fb47d885390b3607ec19e8eb10a9a123c1668e7f1cde417c3208f59099213642b491831aa606ec116405185a642340b381130a761c1c82a880d05a60b341638311207e01445458a37150a2664279817906760da45068e5f1de620d20bcc9db02720cd4383853b02f221243e28e3b055620d412c8803141905e64cc8f031cf61a9452c84f51bdd0146089853b0e0e415440682d3059a0b1c188903f00a227740bc89d508c214bc7fd8fe70d4a4be472f84f506d237ba0bcc80d00a2278c089853b0e0e41544ee82c7139e13ac906904d06d21a947048fc91396212471d883480a3044c29d870720aa20341698149058e063c81f84eb1342266c4c6888511020cd409c87c30316264c230852f1ff6209c7f3900f153e219435986ab102216cc31686270a161e9c893880700a205e20c5c6a9209a26443528c6082cf0b4c0a482c70622059c846818b130a273c4ed89e113c613b490a86af0a621be48008e8510960c8c19986251c5e272c8b8871b03ea076c112418b847213ac0c7818a84732a2c51b8999151213cc916418b93422634916899e82cf0cfc7a6816713be059c4ed8149058e044c4e789dd13c21b74357853122a6389c7fd844708aa274c4ea89d709ea0ea4671416782ce2a1c1698fe482cf0c4419f870d05a6052416682c70226059c0fa8e091f0e0bd46e38def0d3e13d47cf86250caa26d451b8a85133229642818a7082cf1c3419f82d302920b1c18889b520d613cc09a8eb1146e283454488c50dba0cc490a88490f4e1f1415582af04b20bd417c81fb02ce05c40bc818b016a08e449d8a711a160f4c8dc49b5831e1f0c4cd898d133e1b7435785311ff6389c4da89929f770be47d8c2d3059a48a40894fa7a4de0db447481bb00ee418200bc023002d3d663868641229644827a6c31122e53d1e94d86229c130c440fa8fef05ea05c47044def9fea37bc7e54f179d623ec2772c45b1fcd3b3e09381b91f7d39ae23391e4956f11b455b4e4382be0402702c12725c137fe844866c9af71e0c6bd4dd982de04fc7148c9f0102461a4d4c45b21351fb64d490770fd901ce23d8539070a01cc20a4db3824e45aa03ac13f00ea13dc71490ef1dc9366609f83490856020c7148fa7230d354623693209617115c5854061804e37fc0304349818e491a1a1c6651a41005e1a48f110eee40dc3b68645002e44ac1a14c999d6205bc0a28f2715bb07ec82543438b2a32647a4417d891e4a8a011c34920ea3de438690f31e221ddc81c8343206e2b7481d8fe90dc202e484b8fcb0046457c8d0817c9a1b03141a8825499173c5c8254c3583720a925e5c127233d09861a6826096371454735456d86aa2c6a130c16f024e15b475982611fad2c6e47c91e90b352c4e2268c8a95db191c975485d8ee6217254dc3eb186901ce1bb8072807309ec01c49bf824e38124d7cb13163525be070896e92ff03846a84961824e34324abc5171b651aee09386ba8ff708fc5e547118ff64b5237ac1271b3115b60938e4289a3049c6ec42a5824e0a92190c12706410e562b686f48383049c0e043938aa60e4a039c8a700e50bde38882f680b7134402d43458dea3b3a18bc7111f75049e18b8126862b13842768996861f116c4b042c188f245ea14ac4670bf1071e36e8a9e824f049c54482d1038e049c98741c7a23a049e09381c71516071c1878395038e255a149c47f1c210a16324834484bb06544e441c785a209740938293062a0b0454d88d311aa0c0414a8e7d1c5a071c5308323147e) (ReplayFast.packedGroup 6 0x287200dcdef1399004e21585490026006c012880d118a0b1c4498891135221cc0cc888709ee4432012c0250026006c29d924511210096466804f10e60644454401b81aa014c035802500362332029c0b300d60dd4215837700a60ee408c88cd23762242059c06b06ea10ac1bb8053077204640708025119a23dc28288d680d7156406a80b300d6159430c80251192234445885ed0f0a054a059c013016610aa0a9c8cd0ac215642e488ad1afd035643988c5033a0094454406b804a231400984270f55009646288d1058e233427580170aca156445080250c4222c403588c9104e20543f99215059a2272035c531119a13ac00b825d0856207c22384790a9e21cc409819902a623cc4434025802610ac1b983770aca156429c863680431ffc8ed4013822622a4009889912522314215837507720e5443a40138922044c46280130e36035443e801b90f62dba009c0d50e3601ac462842b002646ec46c819d10f2031c5b7401381aa231438d84eb121e10ac1bb85691d06413c4d184470a9e204471d86c90026006c356924a8037231448784eb1d06111c2a788150fe63b8c00d8db11b7623b200dcdbb11d5004e462849100260094010801b122224746d889008d930cb4792456981aa10ac3228113092235e4312871b118a243c2b485590d920dcc4c388d51aee27141968ae481ab231438d84eb00d6035431286db116223247bb8fb28db7035431288c50e3613ac0358491122e24244138461102e20f4338859d0b6223fc883888881ab231438d849102261b6c06a887b10fb067443f487b8856004c01280210036031c02788e081ab1b6c741811309221e142ac806b0aca186438d85690d9210ac2b080d5018e11dc2e488dd009e373435688da81ab124408988c5121e1c6c3c2855900d6159430c85690d92492c11786db01aa13ac74184470a9e204471d86ad1b0621ec4828c9d25e2242a43dc5ed033a21ea38dc22f00d62314248811308560dcc2b28559121a246448384e10e3618643c289151dfa209c2f68811102e35d471d883d06f632747d988fd1236189423b92f112b11c6e462887d08562dbc06388de80d72334215892908e23a0c312837501f2124400980250042006c468806b0e362352487c4910a5a14c448749299252261e2488013004a008400d88d1119a1ab40354929822612443c285690ab21b2469c481f802e10ac1bb837525ba207a248c4911122224e462910524ad18761968f3e8923261c4d4801704ba0ddc2b284910ab20c4c88987071252187444949a9a29610aa4c3c8c5085622a40ce819b10e62e3c44347e18fc23402494c0170aca00841ca8203067a4b0244ac3f914c91eae92888a88b2f13a42cb40a98f5602a2449c87311924694458481f802e09740098559041e37a432147e19d7a300a31bcf53082a11c430d45d9a1220972107c20f045308a412e433198ee321c13d8c2a845708ac3f0825c865f1b5c07b42cf8d5e207a164c33d191509761648987059e27ac87682cf13d609744948e2d13d20c9475542cf859e2724924832f13fa24a416789c91d720972197c929059e2724164825d06462bd44fd89f5058e27a416689e7004627dc4fc8e3722ad0b3e85882c984ba0b3c19789eb20a60b2493d432f859e27f412e8329065e27a471689c8859f224c4e482cf21f227aa167c8931392097416389e9059e0cc44f242cf93f20b1c4f486dd0e1a17644fd8f11059e27dc4f386af13ea14c48f78ffb153e11544f789ed0c6e27c2449d05304b9176612e83230bb239f44e445d993ea09741918af51ff109764fa89f90bb2261c169825c8bb3097416389e90dba13ac44989f7031e272471b85d91ef227ec166915313cd176644989f71c6e24a44fe8e630bb1224e4fc825d13ea0b1c4f48929013227ec275889313fa3c9443587f3242a2252449c25d0eee224c4fa82c713d21b74494809913f6225413786af22a633744db833f216635b470486cc912b052412e489393de09744fa82c713d213ac494809913f63e044f689a9102a1fcc90a814884bb27d44fc89eb1126387c44989fb04ba3fe44e48e3706aa27dc3b98d0e912727ac44989fd26463884919489393d624a444a8893033606544c389c9247637644f28e5f13e538de494845508c2119c4f889ef1cea27b212ec9eb033627ac12e89fd130e065471089c884bb09744f54e1f9cce24a212ec25d1c3e39bc71b8e629cdf1d442ec89289ccf176412e4e638a62458a6bccd790efd397e1968f149c6f13ac4fc492992523f8c4c389f503262724959923c9c3f1b644fc4e0993e2224c22b8451238624a44dd89ec936f11c44db42bb8a76473215bc2bb056e0bd20fec1ab03f9371e6e382fa9bdf065450c4dc785624b8a6a9d1311a6d34be0408bea8ccf0d0c68e8d270cce34a21a1c3430cd619a469743438686347a685c52f24a5338e5018a51066e2742666c18500a132661068c3909323332630c2191a651ade35686b7144d2cbe04985e10bbe14a2569c21119b1251e184894692f739c4964496f93c2273456989e28f8714e491846d781921b5a059c477221d02be4b787c2815702ac05780b313ad1fbe29d87ee92b3035436d43d387a625621b8c6d909d63f9c280837092df25ec4b74b1d89e640024b7c96f163a117c5914b29866641fa572c3f322212b8e5718ae5165e)) (q (ReplayFast.packedGroup 6 0x23f610291aa91ef081481848f5840a373a479c205203d23c6813825c91df08146ee45df840a177a157c2af04b9180e301825c8c03180412e48ed840a362a110c22104b906ee0dd825c838708140e143198632097210fc21f04b9087610e825c8437086c12e41f983f209720fbc1f704b906e60dc825c8bfb17f412e460f8c1e097230fc2050c3d1886102862084070814101422d845a0972113c22704b9185630a825c8c27184c12e41bd837a0972304c60904b9088e111825c8c37081430d4321840a0c820fac1f504b907ee0fd825c91d72bbc12e46178c2e0972474c2d302cd2386823926c86b30d6478548df865241b246ec5291bc60fba46dc8db14963a044ee48db91b62a4471089dc91b71d4485f48d98dbe49845c78a7291af401401348d5833a2a12151c2a312f5234e5cf820d175920964128c3e86eb40841ba8c3e904b431410c8fc286eb32647e141cb904a072a164c0171dee38b40b782c8842f085c1ba47ef8bba08e209ac81f059e0b3409a401380261fba0fec01303f923460098944803b004c00e40cd80260332313c0130c4d01860098060919b004c6ec481b8026206a1a3c013068d178e00985e29193004c58c48c580263ba245ac01326352176009885c8413004c10448b18026485a371c0130dc522b60098ea29153004c63d439380260e4a065c0130195070600981c09143004c7b1416b802605aa44fc01325e5034600980d0913b004c627472f80261cba067c013019d0e8e00983a28a83004c2a0489b802649c244cc0131c01225e0098fde9127004c79d489180263b5a14bc013052d22360098f888d8b004c3624889802634f2443c0131e4d21fe0098cf2806f004c01b487d80263a323adc0130eb5096e009825a90f7004c90948798026459243ac0131cb5051e009814690e7004c7ae485980264272411c0131be51f6e00988e88f63004c3d846db80263f1a311c0131f7115be0098eda89e7004c3ed4341802636f219bc0131b7d0abe0098d928473004c2b740278026009a09ac13510b22a2415382d31332288c11c8b1d13b60ccc77b8a0c826b0b4c4cc8a2310b22a2400b825d0d5e0abc1848a37109638bc38e91f90bca2a1423f813513b638441a041358d5e13cc00b825d06120abc4258e2f23f22a1471184fd1092044c58e86d9026a0cdc506901914e23a447758a58859f188c40f82cd067a004c00b825d10b20b1c16781191cd223a44398a771cda3bdc82f81130992284c05685390722208c19990a90db6297a439c859002e097416982c7128e4252167c6d9147a0b3c50b438f802611fc29c848f071d188e31182d310e30b34701462390b20b4c00b825d128e188a167c6f9059d216654b8a8b05a626840c782cd00260b1c29884eb0232278c51f8a2b242a0cf48a5885311d229e440c8b10903f29b45358a67002e097436c86f902920b3e18482ce901b2a8c51d45358a6a257a3ffc36705fd1eae6938cf904322fea19cc33918f11e4e00b8b6904b91c7e094812d008a439238dc7390f011b6e26c84c91de1176611685d88c6f0c241818a4e873b0e7457f8b0908a62c3a306c925135907c60468e0b03e115ae71e8ffd12cd15a63c28da08acb049c571456196e62dec5aa45598a5223d42a586568967304c606849917b5124629c9041096905ee82f8c6b02f63642201d07505ae3c3a1cac403002e09741ca831305a627021cac313072a12440a8829f002e0974201836720ea15845654491822612442018017024e0e54738825d259a12cc2ac8acb099239b42b0c18f26664a422acd2cd096613dc4e045058a0a335c18d8499187114161088fc289230e5400b901f24420b4c01f840304ba0c4c4e0836b189a055c5e0433f8026046419f91910c4d10ae89d8d09196e2eec693823101da109e1e0879288073fdc1b58d3287734b2c61d43959fee0dde00b825d06d63ab210bc2171a6209e46754375980209e45f84373802e383412e417782ee0dcc1ba844f08ae2c8a1bac98302ef05dc1ba845508b225d21bac17712e611b458f4373964e25dc2318b20863744ec5f6423784222fe20d4c60d04b9046608c81a9114906b629884eb0e3d06a611b889b118206ac0d688cf063606a4469431b860a14c48a38e2d113e38c435788ca846f08dc0cd88c0846f0c6c11b88c1035606b444188cb111a06744388c5b116a26e446986d902de48ec73e92e3112e0c8c1808dac846f226c460823706e60c140d581ad118e225c0ca888d0b2a234c5678e2d113d0dce4608859032a48ec4464237846e233a18dc195118108de8a38237035606b446388d302de1c1c97182ff06020d341a8889f159e225a11bc1ab035a06a62ca9146833332bc61b41538356069c201902504b9046608c836b02320c4c44d801704ba15ac0d581a70352156c0d681530332449418d8237055209e43658cb8846f06ac0d381a9035a449418d82a918d906661b3811882a70b1c478856b0ab61b2c47786af1a710466758801704ba06ac0d383691e5503fe826825c81ab1b7c59440b38aa6422a035c19b1315014e00981ab1fb5009600982d31136288c4ff8a271432065427589cd027e38a48c38a210a5a00942a788110fee38ec0808053144a316c240847f143e286c11b8a1c80a728645138195139a48647108a2a804b111c07f80c7143e11442258a1b0d52) (ReplayFast.packedGroup 6 0x111c0118afd15962ae40628acb088e44f40804023829a111c22680c901f6077c0114541829a111c09381190c2e1ce444f856508c2119c22680c91b86294a0a6c7570ea605343248541088e231c236846722f6005c499885b1293249c12b893090b736a449a47818f0211b42348ab28f03252423389508eaf1d4c00b814d088e299c52483e704ae474c4ed4753829a19242238753150a11948bd893a8ea70534324854108c2231a0a6c541029a0e742b286250bca0c0400b875314ce2a2c5248a8914e22b3437c8257089e216c4ed893b1c76031451c87568ea7005c3a9844b1486006c5358a6d035a29a23a9ca6308c61d4c12b89371dee275a3a9c017148915960d488c6873b0e74226c46108aa298a1ceca67089a29c20a6c5410c1e231c00b8447029a093407e8351073905362a085d10c1e08bc10f90e7029a2b2c2e8860f0cae005c1ce894f0c2e183c3c0801b024e3eac72787530aca34e23a9c46d08aa1d4c4be81ad13010e764a78257115211b422a894c829b183c10f85410ba2439c00b8447018a05341ce45418c8e1f4c2a0494f929e2c2422c8966929f11b422a896491532a6422c894e8fa7005c97b45418c8e19542e884470a8218543e989af010a05da2a0c6470caa17440938119002e13cc4548541049a2ad4867839d134e2aa45558a850326289c76289689557111c5558a9908b203f44a74aab888e11b422a896501f6020c5b54aa995562aa422a8aac934f005c32a8647024e0464454839d0a8209342238257155e269c54c8459129e2ae604280fa934f111c2368455129a03ec041819b134d2abe2238a851576115c0cd895125ca266a1cec39d04ae2abc5428ab308a22aea557caaf1532114c5584aaf88ce11545574ab5888e185c07e81768fa7185430987d3135d2a6655c82571611253e4a7825712cd0bae2b980f3078619ac1754a2584ae2a62058c257016126ae5468ee111b526964d28257144e17c451249a593562ad40cd89a4956b2b0c2f88ab4945308c485c4a27a1b62a12512d211160926ae55385f1155926964d285f11355273666d827919bd262e340871a909f0ae412942cf823e009a12bc195219242f4543402384a60b6412b401b824e288c4c581270602006c4e6816f15ea2c4400b833d1d020614514926b015a031c2988a1f059e008c47c8a250c4a17bc22a884e859f006c4e68b11024e3a04935816f067a061406289ff018e287c7168a1713162bd45158ad5059e289a00dc12702ea006c0938aee962b256420d4b119316049c50c47ed87ca3cbc2f287ec9317262c0938a2693172c440938b1514561b64180819d125a262c51290231dee27fa4c5cb110336049c4c5813f033a24b458a8a2b0db20c0462d8a1f1b2248ec1918dad13fd2c565888127161d2c460ca89cc961f0d5473e806a95eb049c1898a18939b049c4e64aef85a6380a572c5732315038e61080e317f1245e48b859a95c70bdc4d64a3986522b8a50ec58d1439218e72a8994859305bc1a89050813729f404d8ef70592197441fc8c7214a34da2aec2cd0385026e77b8a7d08e6031c1f3883f1e86218c71a809b1472136496d42c98aba0dac1668369034e1f6c83a800d05912b8e7598a3695972b2c538845314b12b2e233845514a918b6545862d14e12a8e66b8d310422300254dccc719d608445f84a918a0a4312439c8870301157653e878282db15741f48872813705b404d4a7d88fe4c724dec9bd151529ce0cd8990947f1dc433b83a28a6b2934527853514a128f63bf87e09477153482e8a39834e009c0238414944315dc1e082ea941f3134678827b1a7123a646c89d491c3275453388d9832a290a1c7c53908f20f9c905838e91ab0c0418189c0918f0a8c0898a9105462a1400b88c7144a23544ee854d1d022a344a38a8f067a05bc383831323e60bec47085e091ab0a8c0ba88e8918f0b34151ca4b150a0a8c0cd82d113350a8e542819b13362a140ca89dd1c5a2354542819513ba2a345128a91127a231c51c923b141e236443587f315d6233453e4205840a0a8a2b6c2050ad928761028df49437081491242bb840a2cba12ec2bb04b91c2e385825c8027004c12e41fd83fa09724bdc20512f527f67db825c91a3234412e401d803a09724fdcdb304b927e6767825c8d671acc12e418b8316097200bc01704b927de61a825c84c3081413049f5979609721f0c3e104b927ce10291168bc7178c12e48c9919209724f8c205262527be1028a9a93db08148cc44bd840a12f24f5c2051edd271e10289c68e23081438849e9840a2c524f3d1d504b91f9e3f3825c93cb431c12e49c9a176097247dc8fb04b907060e0825c9143228412e44138826097244fc89f04b927161028e3e9383418c12e49bf840a3ed24dbc205210526b610292b6817702ec12e49a9840a4b3a4d1c20522b5261e1028e4a9307081493e47bd8f7a09724bbd06504b9225e44b825c908f08144234975840a48822dbc2050b6d25ce10289be92c308144b0495f840a385a4acc2051ce125167c2825c9253483412e491d98b2097248dcc9104b924661028f12922f08148a6475b8eb6097248ad17104b9178610285e092233efc12e490f840a3db2486c2052039242e1028f36863f0c7c12e486790ce0972484c2051dcd241e8e2825c920b46dc12e4901a36a097247fc20522fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac63e9818d0442006c00b83d502f106360c682b1002e48da158c2cb031b005c97b818d02c2057c0ad8023043e08840938119002e0ac439f86d10b120a441ab84330a9a16540b78e7d04960b740f586cd0b46469c6cc84a900b637e2219c18d02be0ac400b83d597d6040439f81270092463a1abc0f71e422faa158c18d02be008c1108017063204a415882d705c20b8c285919b1cfa3d7c8c18df106ae0e0e1238bc886af231c2a490a517310ac611081f08497016456f41298036049c0948b8283e3006c0d1cc891a7209e4678414d829a07c413c8cdb180a2f0c0d18cbc83e3337c6098cc503462f520a6cd4904f23612094cb6304f22e6a065c45d15fd02a634c9040809310341f8821f044232246018cd91a3602a40d940238092008c0af803d024e005c0948105262d008e0658023002e053430785e30e3607c2124cb6507062e4a011c0cb004601240a686030c2a185c3078221024e046400b91d703d609242d4824b1142124c0c6816102b61e140c38aed0aa2152421984dd0d3e1a643a9418d824e005c16a40cb829a183c30b80170c2a180c02492f70562008c10f83d501960d5c16b81e104a1032e09381190d9a3eb423e81e104a609440c680cb17d50636093818d05a90d5e0a6860f0c2a180c011801725ee0ac41ea821f024e0d5c16a81e1069609421abc01b0442005c0a6860f25ee185430182b10806008c1ea835688072e145b2827917390f562cf93090cad0d5e00b81e10036053430792f70c2e008c20687c3043e094491d82dd05b62fac12380b1157e2e6a158c127023200da011c14d0c06185430b860f0046005c0938119056213cc89c42b18e363492024c14d002e183c97b8048848f103c4164049829a180c30a86170c1e088400b8247081e101c15883570092157c24986a105c2156215ac24d258d01260a68247081e103409386170c2a005c110821f0c1e180c15883571bb6101c08c88a105ae16a42cf8653049e01241ea82b5225d0f56093840304d90126093804904da0b5417082e302163a641ea4049896a0ad402483d509ae475a1eac16501ea2faa024c12702320f540b184f9009212246ce86d687ab13ec1ea91d686af103c20681270232006c0bc86cb0abe1a6436684af099213dc16a918d039e195c15f8473031b0d5c0c642b1829a091c203840f081a185430b860f043e0884093801b002e0ac40bc8b590da21b2c34d8529024e1b343d984af1b2e13dc16a81cf0aca475c128817f09ad0ac60a68247080e103c10f8127002e110424986a105620b5c12882d503be045c6fe4441829a087c093811911420b5c0e98250848f053430a861700460884093801b194e319414182771afa376c6a1414d829a091c33c867700463492123c247029a1104117801705ae24540ef854717910ac615982b104a11d5e8d68c4c8dcf025456b4247829a1b9c12386850d0607c611781f08dcf110400b8d2f0dcd159642782548a8f1a1434181f1843e08846968c89180633645e081f10059135e07a818c848f135c00b8441048e110400b8bc889af008c110801b18fe339c13b8c448547225c38786a2848f057c86f414d848e0c642a384410046088400d8127002e463c0a690df02be2f22123c441002e2fac00b824706321594220821f25ee049c2c18119006e049c0f0825101620c8c4b789da848f159418c854708820884093801b002e1b9c3c2918f0eae05e40b0815f22c207ac49087eb01ee135c23b80ad048e1dbc15180b113b627644f188e30c911d5e09381190036463c0bc815f0246047c1978bea8dcf110431ec01721bd159618c821f0c7a3f04126905b01ea159232ac6e7057d18f618c90a30b12151c22080170c7a1d4c32a8483090e049c16a808701ed1d4e11080170e36006c0bc8beb252e437a31ec21f03330d2c8c441798332324c0bc8d4a8ad746c4245456584a2256c85145478632454417182d70882087c00b85470566093c12885d11d52195c0648bea8a8f0c648c18441024e005c6c4826d0216437c74d87eb17d5150691d84439dee18320a6c14d194a323413d8c30829b05346a0827718c5110677a80c5002e48ec3064193849618f20bcc28318ad053613c828318a1008e2a0817914ce11040bc819304ae008c0a68447002e183c542846b08b2110c45485471561110e81a8a70888305e4011893a82f3064c0ce8541004624d4220802302f2008c307893c88830534223856501a6110441084428acb15040c98257004605342b287810a8e25b44a545658a82064c12b80230c1e06744a545418326095c011814d088e15042b284630ad6368c493456b8aca112c2318023126d1596011893b0a82064c12b8465089e2a145388ed113b51506011830f0a82117c52c4541804624ec187c46308b624ca0c9c023002e064c2a08b7d08c60c3a2a0c193002e05340118a49002e1504231844b12ca3b445f54193802e053401185410c1e2c144b18af908ae2c0c7688193154d15062b285410ad515962b2896708ca2a122b2c46308c225a22a0c5410aca151c6a88b068acb253c58589688a832a145828547129d008e00b80231492095c011814d043e34344ed4023829a005c2a0856500460a8a2b2c21f029a005c68684470aca112c8bd8649948a095c4eb45658c1e005c474444d89e63e8a151c2a306a615a2011c017029a) (ReplayFast.packedGroup 6 0xfc006812712b202bc6d281290d12480406b8ac717d5035e006800b01ae03641268f04825300fc75780f7015a04a4463809b0162278c4ec89db13a6238c2968d3b157904a6710872316ad02be1f78129034a04040578d24834b122c21880f682531a444ab868882071cd41698320814f1cfc0818129014d040e08181298e7e049c986896082071cfc190836b024e1cfc04e832112ea00fc15089ed1436481434d85911bb61b4400681030ffe271416c81e50d1e091466641038642049c12384c312f6044a04ec975007e0034005812712b214542928527013a1cfc17282a10d32286c4f684151ce61a1433c847f08e20c84093895906ce076c163811304a2081406c84c901ca061c1e98d0e814f049c4e386cc813b0274169809d12ea145429280a705c20b940ed82c703ca0d9c4ba803f024e25644798029153644ec09482110206332a094c42b19a5040e1088cb107f2257415489b0813b4c7c0b7809d12ea145401f81270b22271c36686cf0e6a1a640f282cb0d221a24094847901ee2d5c89b824d020504a60b78bea813b25d428a8525014e049c2c881a7072a05bc04e89c720de1b3439a82cb17d60e540b782db0c4e040e68780b113c64cb44e8407da08601f204ec9750a2a14940538395024e0b5415381e503b605bc17088f305ca26941dc8ceb034a040c4ba803f024e25640148bbb1a2a32dc693804d039a15dc1e0809c8153167c3f7402992ea00fc5cf88f317b200a4006812712b22fdc1b78bfd0af604a42b186930d3a2fc40d2810303ca076c5fd8be5015201342cc822f04062fa42e681ef0f1504a61508735180502a614d81e312b22e7c85c8bf680db10bc2ed405f91ea03f2024c023024e04640968f411ec20b7c08484a911f6009a011c0490352017c011812720f5008e05480490c1217f40d481270232005c094877f002e01b402f8023044206cc0e582cb024e36242af80d102be056c0ec805906ad072e1c1801a836718f400b8127015238b473e82d4825313cc094417989ee48c44268e508253477c1d1408d9a6a335c11a8cb880db017c16b8049024e0464046889700be005c13482d500921a0400b802300be01b40938119011a225c687826905c23c145128ce281530b5c02f408d8b7e0122036c0490d0219d430485fd024e04640bc405f811a01240d48221002e32243bf805f04420124036808d16ba2d6c09481270232005c72c88970152075416a40a982b605842d6405f84420124036808d191219dc09486090352008c09380170152017a094c129011a08846408049011a08843408c8882f313cc3c3414d82960d3415f41298252023402481a90442005c15c8c88825316c40368221024e005c068c2d502be07aa046c22101a216c40bc81eb00da06cc0ad808d029a012401181270232005c1658129001601640eb88971cb22fbc3d88bea825306cc165806d02c2056c046814d009206a401182210036005c0e5877f080604a456f41cb9c422faa0d9c14d0092049c08c801705aa0af40ea82a282f3077c0a680d10af2087c00d8179039609e466b8c011a6a06cc65c41cb8af232cc6768bf1198e06ce0e587a9215d05e60a680490442006c33b81a2811b01240d48127002e02340bc86850cee1dfc6dd819fa41e0b520bcc14d2286006a046c06d0442006c10f814d006603840688579215e1ebc3ce80490146023400b81a9139a24040af90df0b2a1dfa0a6c04902f219dc0d98127015201b430481a90046005c02fd0410efe1c242a581270d9a12947d586d1029a1aec0ec815b00bd05e6093804900da183c6db80d10af2067c0d4821f02f21ea48208693076a336468d8d370b9e0dbc7ea43b5824e01240d4860f1b6e1b3424b8679066247c468d43319a360ef469242b98cee36ec3bf41b3824e0124036822101a216c40f5815f035218247d2801705aa087c1984179836642bc5fb40d181a207840bc40a9835202a2158c4a50d99053608c82b91f4a28fa068c049043e034422381790cea1a040a680490352049c8d086d1002e01b43048023043e3e9436684a9094a0ac416a8331a1be05bc1a682fe8563056c9078beb0a9a3c840b78e24829b006c0f4814c82f3034403680490c1e087c00d8ce917f6334413c8d2b1b6e344c2c083f52601034606880490d061a0469240d1809217948a28d1c80f72b54522406d80da05e436880490352049c00b8fab20821b3434c8f0f0a9a049c71682d5027e13dc7cc816509ba04fc08c8f211d3601ec06883b480db05e436880490352008c1108127002e0ac43418fab20821b34198869921be13dc5f5847900da0b2c7cc904481d7039c5cf40e381d6038a220d32918410ac600b82b121bd0cc600d854b0efe2d62158c017241e2faa0c6c6750d0223120bcc0490c1217f40d4821f0442049c08c801702f213cc2ca870d21be2fac739920e82f3006c3bf8178829f0cc40a78c3d04f2312a0a7c277029d01261588049031a087c110801b002e165438d87568563005c97b82b08867432c6c342b180920634110801b05620e0a1eac12705ae41d4716826c85633c1c17082d70305012600b90df002e34bc1588048870732248c98c4c809306340b284f909ee1f4c00d801717d60404058804913b627544e989d905c745b44ef42b1824e005c26784d5028604f415882e104da0c6417183832305)) (q (ReplayFast.packedGroup 6 0x7ac2d8871d10c21fcc3778311150d096e14e9191057a096c1bb801684b719d414e82d5039e1e148c882bd0d9a12a47d582b102323d8419090fb1c3a07d448a82db033223ec32b84390b2221642a4825a8ceb0a74366811f053a1b34091923b02be046419782d317d5197e16c82df05ca2b8a329c9c10c2e3da2321c005206516062bf85811add18260d381ab045517f68e085288397072c67b421f843e2fe21b0c19d06c10dde0148376814324c40508a428bbf302c2f98be6840306ac100844c8b9f13cc3b4436192820d844a145cd8db226d2159c2b312d516b615989528ae70acc4a145658f72202c3da87dd078240542f88ae48a3f0f04414882b0fba1e5c80a80a11f19143e2bb85750ae635ca265cb3f16da084c5ad436186c2183416884cb00490ace49d82b30626005c00d8941128e24fa159c93112760acc0cd891e85670acc49d8127060224c41898e81058e2504493892f0df238cc4348e2f1c72489c49f42b39276006c1598941099706b449f42b3927606544938e2d12760654493813f225e24bc19486df0e0e24ec0ca892702de0c043a8892b159e0d9446387d10fae38ec40c875924c2189449b865f126a165c4d989328253006c290851f0a3a124c24a84cb099a133c28784c1169217340948b4b05be0b5c13682b316ce2d145148b3c8abb1254247855d024e173c0238959025e3dfc28e850f004610641e784cf098205942ae85cf024e25642d6455d8aba123c2498c748abb173c02385930aba123c7bf85df12b20b442b245df8b9e123c7bf851f11d6173c2478f7f0a3a143c4fe85cf008e164c2ae878516fd16b624785ad1efd176e59f8b6d04322dda2e9c683211d173e0f184c1099607941ee45cd96762d3413d8b428b732d9c59f820d16d916b600b85648b2b147428784148acb148428f851d099e143c30690df08fa38a40c080bf14750e562478113072a06fc242d23705a90e5689f82d106ff010c8a0437394ce028449d436d866a2632112c21f0cd233f41098c84843f33dc1098c7e80ff005c112861f043e286c2eb86210b1a162c03f87770cee1a142c4858306d6108c639814904de0db417982e90c820b4c2d1436d86da09fc13c8ce086db31dc13a8c9b192e32545f0803507ea207c1bf407f843e0db4112801705b20b942eb86210b06163430f81ab06e649a40c284d7138a23d411f80d31dee1a3c03f848486e7087c1b68225002e175c310801b0b120b4c86c929b1a710db610f85d7002e0894310858d16d10cfe16990d8844b087c19f839506da0b3400b821f0bae0cfc616908f11ee0e5400b90f50e4e1cdc2c585890bae0da41698113091e4b344d682250c82256c94f805086db423c3c9433f843e175c19f8313001a18142ae87790f25087e2b2821f01321de41b982d310060db2187c30f14a611a449a421f86e60aa400b8a1b06e616342ae8559043e0a6c36545598b1a15740078287058e09b210fc21f0ab115762ae801686e7005c093836706e623fc2ca807d02260b1c00787550ac6174c28a826d05fd0dce1b583728b473d1c84686af1511165615c8127002e37ac2c6895925be18822b2c017072a187c15487e10b1a1cdc398855d0ab30aa43aa81128aa34cbc4d0454797ba380a29ac36b0551035e06b80508a2741d406687b082f7178493485df02f5142e37d84b489f717842178b1489af364493488868917178417744418bae1634310442f938a0034806442b9a02318460144038d0617621f6c02514310e2e012838b14310f4e2258ef887170b4c1639094847b024c4e242218e9208843a3406ba0062b5c1154025a516288c035816f1c5a285c1e98a2b06521b7c1c59103171e3d6c64f89ff143e02b431a926110da1efc11d823d03da0714040802487a72c3c51143b98dbe43421dac4e10a5a42b493988130b6236bc8f14393906e21043fb8819257613fc73b438b925a06745114383870a393c6d3838b0d7e0fa411c436f94b229ec6e28a8882db15540b643578e0e371a055c0e101550d2e0758ce286830a9c54e433f936e005a195c02f14410c5e22986d285fb27bc00b40118aae004217cc2d3009d00ee01d91fa815306ac05442db8c86089a15ec98300450ae64af802285534094111426986963ac41a082f9062e09a411c42a38c262322150d0a5118d099e38088ac802300441c9426394ca29bc52b91eb1f1508863818890843f144c3754215a352280a0f7c26304ce0b520ebc20f11fa40920eac2391d76009a0e6c05500a500860108f2481d703ac9938a1481d70cac19689e281c7038c5db80eb1749072e0e58d1e81c7038c22041cb842a31fa0d9c5351d39069630b8416814f208c17e402980fa00a4190409d83421ee440587b70f2e16640268577078244642dc91a500cd00a639a80a71a66029c39a8029042233640d28127013a076c0f2872d0e6a1d044ac8b811a5a346c65d8b7f0a5242e411785e0834b25d401f8735178104a65988b330a51040e3ee83ec80fb029c1b5807d0e82240a057cdb925b101f616388ef11e60274093811306ce0dac0f2807d014e25d401f800d12b216447d29191067e0bfc10180af048a1a241ca83f1082e05f456d809b01af04d484640af81ee333203ec2d303ca040c053809d12ea00fc093895911e61a9489f81171f220c8439687410e2214a4837807d0e22) (ReplayFast.packedGroup 6 0xfbc0638bee833f006c5518a9b04f60c420c9c12700b61cec394854d005e3bdc32f820b1c5a1cd408c8e7d0fb61d547f4410393b2095c74e40bba05602ea04ec04f13a500be02d836b035e0dac0c9805b024e018439c895902062fec5fb8be903c6076c5cf8be5005e166404e856505d608cc11a8231046e2f5c5ff8c2f17e9040e03087350e720dac02d819f024e08440d0895913d615c40c98aa319a20c6c00d81e303b62eb465880ed020506861b581af00b5067e0cf81a1035f064c10541a1824e2564966819312b20844282893901da078c5d6419f8036067c6008bd905ae09ec5f8419385b2067a032c1af00b6019416f820a80cb1ce439a82170035016e39c87350036019402d82df042d016e02d873905b5019602d873905b60dac02d873900c232a45f18b5f16c21ca439d873500360b7c32f82d9032608bc0cf80e11dee437c0a8815f17524a7c637804d00ca06820cfcbeb1cfa18320c9c193033e351c13b8c68833f0a0c13c8c52832732b4619827b191d02ee05889d280b70dac39c8bfd00b60b2c91b405b86d61cd439c81270176016c07081e31a62046400d8193033e0b6416f82bd0222010c3ed90df0e220d1a0cfc12712b2143c00d913b02062eea0c9c1db0e7232da081c3c105723e3435a81030f29016e1b58beb0e6a1cec39c836b03261ca409389eb0aae154c021816f0a9a046407c860d228238b44438ac71c4248ec0b0805b21fd064e00d860d1cfa0b5c15e40f99e821c447a540bb8e7201846934099813204d205bc4f507060e142de8fae806f1b7407c8773257213ac0ca89dd016e274c2338e79153e212442a84fd09fe14bc29687f70fb227544ec84f70176272c58089d707423a440cf813306f2363401b90e481770c9495d836513ae0c0c05d40b781f21dcc95c819513ba13ac36e826f0e1a046404184f9016e272c19281e113b214ec4dd81930872275429788271ff617e440986a50b621f3c872874d1df60de42f283d313ad07860ca86dd0d6a3fec35489d4816f223c44586dd045e3b0c4eb8455016e497c4ec40b788aa13e427580e10dba09bc08c89bb13aa14bc4138ffb07ca17e440888130d4a1aac2d987f70f9e43941bc83d307fa19942f3842508521e7c1d28089016d03e607c82f913c103e636e826f02320c1435791bb03c227744ed915309d614c495e90671096214c6d78819049e274c22d845113aa275c1c780f91176131426c849f02223632127c119049e27544dd88bb1066126a127c08309d646041f991d913ae22ec7808e6083c3198c3c2419f8b6a13bc1c3414d8f0638840a6832305ee064e3c2873b09ee018418082571356277c4ed84eb0326274c62e89d5104e3b7c40e4193860239ac3ea8364829b0c8c00d8301029a064c12b89df13b6276427586b5059647b44e74193949a4a540a6ce210f05048e09182ce823f15ec1fc85f71062000a030c11f0d02018208fc36b25ee018603081e506ed01861b58061023e0acc3c1411f80c20dac5f5811f0d0e0184710857303d23a1a08fc35900c3067c1b58127029a1e0c03082d503c2047a0adc35b07d9047e97483d480c30dac0a6878325ee079414a80610b92167c2d085bb23a101861b5814d0f0a0d3416581e102b6057c39d84d10b62047c17b8111024e0464030824e823f04443c18257135638840c940619c5244a408f80608327064c4ed89cf13be393c21c89d50a5e17e21a6c4d103ca0d320a6c4d103ca0dac14a8681029a1dcc19085bf0952089a0a6c687033e0dac14a877f0e76053486f81e509a21a1c721834d829e006a17bc0b113a105362a681270232483c16a81e10b7e08e40b7834d029a133417b419f89a207941b58295024e04642b18e5913161dfc3c187290d0e1a8c44c819f0b5916ee16c82da833f049c0cf45ad824e0b5416d82d91cfa2faa268c1e506d6134439a83210f0a1dfc011867b0e120b6411345859c8a080228fc4f30ee105160a2813f253912a60fe82df1cb110e643289da86b30dac3064065a1e21eda015c02b00c90a5614a82cb052a155c2e181e106d61e0c1ac87bb07ab437c1ea83ed829619521bbc2df05b50d6697a90de852b161c2c281270b620dac16a85c30b8a1e0c3c2873b24620d643c183770a5a26ac71081c704ae273c4e9829513bd071e5168a4d038e29021bbce2116590d6653d88bd1d390d1e0e78bea867718dc1f64311a59630e217fd16f1b9a231a15ecd31188e09ec67542b98782166428f85ba85672fac0b78e21024e3dca14ec667118d099e88c8cba83ab025c6e54037806e0a7415c81d5025a0b2c15941f7848609148e841d5806e1ccc398829d0232152c024848f0d86129435f82670e160b540ad811f041e07e40fb84f303a90ae6398804911e6176201bc29d00920ae415e870102321d2c2c48036857b23cc39e85d885731c041ac82b38522219a158c0f717d50a16543825b833a24fa127c01b145a2934524878d1d39073e05881938036276c4ec89df0f1a273a024c049063223cc39a873f1d5a0c6203ec0f701ca0acc12b85ac80930a7415881190d9a12a433a825b00fa0b540e78f41064243ec01181f5122a23ec024824f028e24140c9407d853a19d412d801700fa1b341a3836b23221a9475685e50b120ae483d8fa507e2035c1b3830120d23bd40b78285018a0cec96282ff0ff6))) (q (q (ReplayFast.packedGroup 6 0x1b609382d90092005c03686cd1f56037418e80f901a207a417282df021e123c24b81fb0436008c08c802f1bee048c73e807d200e2e545a8824907f22e4a07cc12705b2012400b806d1f5603740fa81fb05ca04640ef81d900160164371807c81a3049c0248017043603440f5815d01ad0376024801700da049c01782d91ebe468426d86cd09ee123c0fa821b0462035e0938049002e01b416c86cd09ee36446c68bea80a300cc219404981ae01244b9805081af01b4024c113005e2e04028807f0a72123c06b836705ce0fc417285d7005e379c4d68313009248c472484c709921dac0f840d786ce0144173807f05ca00bc169811301f21dac06e807f07e2130c2a68e530e7e035a06ec5d706ce01fc29c918501ba123c1f882e51bce0c4c25784c903e3060c06b40f98a72123c26384d31bce12ba06ec127023200bc313405180a200a406e405180a203760178eac80a30b7c017801b141e01b400b81e503c60b6407c82d300a2037447a80f681bb0c4c017801b0d12168c17f406d85ce00bc0f8821b00da095c6f584ad064101b60f8821b05ce0b9416f812702320c8406e88fd11fe10bc8478743001a00fc1ca81e504ee045c7c88ec10a5210dc3978e9500da26fa13bc1270909058622190de81bb07c410d8321005e0b9c3a2853b024e0b6408c8257022227ac021812d0596135c0b080dc84af0b7c127c02f141e006a11bc02f180508d65218a4d07923a7206ec02f064203741a342338bba189a0f8c2df005e07c2118c54b024e0b54017815f01a2498c12582b0842f04cc46f42118abe155c2b788ea841724ec23b8a58840b33dc51a8cfc839f156c2b386190c11071e2638f9c82e316240b3c5d70c35051652481c7149504d63b98746825f181c1d14099813200bc0a281e30bb103a68de9287043247da057c6bf0d8608e204cc02f028a176404c836902e200bc0a28609002e044c16682c712b2135c73680430992142c4bd88ef1d49026600b82cd12b2044c01782c703b607940a482d3039e0da40b8814500a2423407080f7020223d409786a5121a23bc7528e41083608142638f9f015e1de423c809921b22d5c184822f0bbe357c5e68d55084e330a057c44702e2005c47a908d06d205140b3856b01d204d496c90d70c5e02ba09ac341146d04be00b82cd12b2044c0a482d3005e04bc09a853b259a1c1c4874135a11a014400b85a321b23fcc09a41cf86d2051400b802f02260b4c166814909ea25ec4d48ea51e6204bc0288f810ef50726247853b091506be10c8b9e82e300bc0a2820e8133005c3bc80990be60cfa0a6cadd19ed051608981cf00fe14e41698017005e082c2eb81af028a186c485921f0846132473685a310e1051600b802f035e43d403f814d04160bf42eb81cf0a72123c16981530bca1dd430887270e6227c48f988c705da41e40b8908d03920b3402880170e3e4b1426384c909be128c08080f7253e1a8c7268447015a23d415f823925ce16c481f86f31092214441e866d0c5a4b641b88f35028a275a0d7c07f029a00bc10582fd039e123c1698017035e37b488980508417073c03f8017005e0aa42c682cd11fe48bc39891910c350786667820d17f1073e169802f02a601fc1f8814d0eee1de434281e1039e035a0f0c07f0a720fc417e84150722035c19e84d6839f0cf417a41c9854a151a04cc777013106be0a6807f005e0bf40d78ded0e62072420682cd11fa4b7a0e4c07f25420b344ac41af8d0a040401f82cd11fd064e14681c8829b05341438017029a01fc0c988ff034348bc089419391e61a7414787311eea2564248414d805e05342ec817b8e620a2c83d414d829a01fc0898539091e064c00b802f02f614d40d082f1081243d47a241a185e214e424784b51c92042414484c3258a0144179819f848e04020bdc07f0a72005c15482f1067a06140c1817b10fe13241c88e48832700bc15482f3005e053403f8193002e43d42658de70f86044a0c9c2f10a69053601785d8828b063c1b6412f802e00bc3ba8777067e168c6b28166805f0dac017412980be1a2a07cd0751d020a7a065cf8310f502ee01f88fe805f02ec01790de817700bc0938fea80f700dc5168a0300f6294201bc19b137a26244ca8ad5131900be05d802f01961dfc165803717d5032e017813f1cfe1dfa05dc0bb1c423b7205dc77f005f00bc18c40b181622faa032c4ed09d62672030c4610195016e2648144806f006c12b89cf006e277a017c06500b61ce439d873500c200bc28e848f024e2d6c4ac841b06fe078c0948561112a2dca017c36b01f2437c0a680610e6a1cec394873906d600bc07c805b017604bc0c981110e220b2c0e74193a1be057c07b81eb253e42dc32f414d8e6a1ca439c836b00b603e405d812f05be006c0a780f906d6437c39c802f024e2564040873b0e6a1ca41b5805b01f202ec09792cd029a064c4ed82e501ee045c7c880ad11ea0aec0648f9f086e19244f1920111c6231a0c9c02f06d602c20a6c9d904ae291a097c1270416437c4ac8711025e2a44081412f824e010c95a91e1025d02ee07c802f00b60dac00d812705b2082c86f89590e220204058814d13b204044ed847f01760b8c47040f9805e016c1b587390e521cec39a8127023215340b78ef71c5a14a432f820b03260b5c1aa809b033e010c47680f9110e) (ReplayFast.packedGroup 6 0x85c3a881ec8393005c5458a49146e0ca436c853f13b6151c11781c90fa238ec8e592610c4a1e9c4078a708393005c5248a8b0652074410b8365121207b453881c9240d07b60638f21099213640f68c5b118d07b62d880e10b6a296410591be8393005c09b8a4906520d941838a890a8e08bc0b781d10a9a1b642a2863524c221ac4368e650f7e20f446f825909460e540f681c90bc208ec53d80ad091a3c8440284cf074210848898a5914ce3e048a78a848a8f005c2a08a0c896f005c3c183511a1d085e00b86d914921bcc42487c51c76154451b83291e46472c54484b7042e1e9a25bc01714921b6437988491c76154451b83292396189477b880f0a8e28320e8ca870db2230425b895509ca13bc4cc8a7b14b2226c09f807513760d241918a8514ce07445384217818a0b241a88259042e061a2a8c0171492448c7598a0d018e151e8098a708a7f005c77044919a0e2ecc1e08d0282e31244127825700461cc40b844918536124227dc01717d512464798959092214fc29c897b138e13ec2648017262d14fe47989590922243401f83f10d9a14f427d822f0a7e07940ed82679a362f041338d2c8a7f23cc4ac84910d9a14f427d85910e62106c36780170d3a1e0c1a983c889230ecc107873113da12447aa4233a5e20d54119823687f3005c52642cd802e292a03fd0df002f01fc00b409987f2086417b4017802e02641274211841a335203fc2cd00fd05de24381768037006c10842058036081229ac01b178d053600d814c81d3006c074442b803610aa0e7c01b039d143e00d85b88a17006c8fa450580361822265c01b0995089600d822489fb006c2fe44df8036194a269c01b1681100e00d840284d3006c134406b803601aa0ebc01b03ad029e00d80a68443006c11044d18036243a262c01b0f8d0dd600d8374896b006c7f844ad803645d20e5c01b039512a600d88248947006c828449f803623c2164c01b0591121600d89168887006c51e443780362512219c01b120d10c600d89108673006c19c41538036054a12ec01b04b9109e00d870a86af006c1ab42b780360ada009c01b0025108e00d8eb68813006c468401d80360072116c01b04590ff600d86b28317006c0c543f380362c6a1f7c01b26310fb600d8b6c87ab006c76c43c9803639021d9c01b0fc108a600d8228872b006c971438f8036268a1c3c01b0f790e0e00d8f4886ff006c884429780360a5a111c01b04450dde00d887c86e3006c48c436d80362caa1b5c01b1b3d04c600d813086d3006c451436780362bda1acc01b1d610d3e00d8878869b006c1a74347803647221a0c01b22b90cfe00d90f4867b006c639433780363dc2190c01b0c810c7600d83368637006c604431980362e32189c01b17150c4600d8cc08613006c3a443018036353a17fc01b17110bf600d8c0685f7006c6a642f98036356217bc01b19e90bd600d8cbe85db006c5c342eb80361d32173c01b0e8d0b9600d874a85c7006c6ab42e1803633f216fc01b179d0b7600d8d6085b3006c59a42d780362cda169c01b05f50b3e00d8bc4858f006c67c42c5803633fa15fc01b19690af600d8cf68577006c5d042b980362eaa159c01b17e50ac600d8bb08553006c664429f8036306a14ac01b1ab90a3600d8d628517006c5e841498036359a089c01b1a0101fe089801b002e0a2c00d8149002e256403f88fd11fe124429c84b5114e1c3c798838b20f20a3404c8d00851b005c18490d88293006c00b8959051a23f408992cd0d7e1cc4680855902920a3e45c8c4c851b026447241af835e2eea0bbc17705050a2e04c842a8507347c00d8cf704322fe213dc01b0bb509e600d87aa84ef15440cd862c840f006c103425f87ce1fa212bc01b055101761d984dd00ba16ba127c01b16d109264438e7e846f006c2cd423189e6395a09ac01b026908ae168860c844f02643be420f8036083a10fc01b0b523e4c115421b85a224920f8c1e30045077e1db87c88347076c01141a1803633ea0cfc1950336236c4cd412780021e543cc800281f3006c2b640d7858a0092068c23d01f902c600d821e805f31fc1388ce6805302643c240238bb2006e0588e2d0052005c09380d105aa02c40b780f9220602c4014801b02de0c6401180f9024e046401788cd1cfa2e3c7ad86cd05ae0b7406b862505421a240f281a281af02c42a680f9005e006c5bf81a31a6e026c29f40d18052005c0588127266102c601483190052005c7ab801b0162274459680f901a200bc4f081ad13c638744e786dd22fa454a058c029002e02c2036cf9700933df42cb402980da00a409388fd01ad00a60368049033e0b84014832101f203440178b7f1702040407b8f3308621b9a0cfc049064201b439f824e80fb221c790402981ae03e40248321024e00bc38380d100da2dfc5c0802911fa093c170819e809301b4024802f1c1a01f401481a081f3035c0ef81f100fa01b401480f90343068403f41f183be005c07c41df81a200bc11b80ed178103e6017857324c6252206ed2ef04be4bc206bc049005e383406b40d183c6012406880d78046089a068c1e3009200bc706407d824e23fc036c049005e34cc5698c028093012418c81270092005c03e806d1fd501f603680490c7901b616582d90092005c0fa82df043600bc00d80dd00da317c06b813f0695)) (q (ReplayFast.packedGroup 6 0xc40e4840b080a14a409d842a86931d941d1413b802e1c3409d41c984560722153c01117d50726011819f839225620a2c33f0046132c6f3413b8e0e1dfa099c48f0aba1e8a08ac23b033e027206bc017131e0a9c30688150fe63c0c35280d70022051438381c5084608ec62d807a81af005c4c786dd09d620543f986f31e0615d44088e3b0f8a04dc1db80d7059207142a38333106a04ec89387590c6a0e9a06bc017131e1b7427588150fe61bcc2d88f030d4a1e9440987cf026e183406b82cd15c2120409981350daa128c74e85e50476139c1e940d7802e263c36e84eb102a1fcc37985b11e06204c306808501ae128c1a484c91df5035e00b860d0e021a946d787cf131e13ac22a83931d3a04541fc8a190932035c95580f9063d035e06b83d287f302146d7849d06f2410c73f43938a7613d472782eb21ca08ec2f28506868f005c4524179868e05e21a6c01724fd0b2600b8a50850b020c04e425b87b6027210bc0170f0a0ecc2158ded049d035e2f285f113e901d6043809c80cb019453a83f9150e06740ca819b127e277c5c7899c80cb0fe410b806480e711443a74065859201944ef841f00e64c92032c9df00ca01d41a68a8c80eb035c2098a8705920fe4508825b08fa29a425c80751529096e14283f881af104c543841f05920fe4508834d151a035c54a84b914d211f412d434d8726104a06bc0170592198c3c280b7968e08da032ca8713be107c1648065151a115403980170cba35ea03ac35502de1c0422a854d083e0fe41f8834d23e629fc85688110fee415c0568f5b24f101964ef806500e72a1c06b83f880cb0fe44ef8413150e0b245088a95097229a4039806524c21b7c4064073919614c42968a93016e29fa032c86f103238ec1fc8a870592284454a84b914d2019422b893f24f22a1c1fc88cb00e604fc53f84e100e9019646590ad0a9e29fc039806488272a1c16483f914220274008845109d22a541968413222a142427f8b9088271fdc3fc881110da427c28090aa85ab005c16a4393802e2934543848104b50dc61f383679f360272164c0170592293209cc25902710cde1818024859307145794297895a1a1429a41d1886a061a0cfc37b1d3904ce3b987011d16046414b4011813a00440998355033e0b240e887730f220d9c43b84850826189432286a514e229ec8ee8a6683a30d5473e80110266067c7168a37013a2a1436e8e7b10a220f442487c50b6a0e0c12c816f0e1a26648d98a0d221611640e88e468593067c19b8a88833f067c00883371c424c3a0cfd24d043e38841aa80110266027477b905f24c6031c0cf819b13122654030c5b50726366a008c017066e26e41b88931096e493400b8a4d1c42263c04e82cd0b6a133431282c9018e0044759823b145a01843c4850390a220f433842c9802e02742668625059a2934710898f0946140c16444cd802e0b345268e21131e05bc38692f525da116451680c70a8e45e4251437186aa39f41b844a3802e29121b8c3710927005c4c74371802e4c1219bc21f002e1c4c9328713066e0d541ac926311f21f6c33f86770a82040219bc017046e1e1497780c7168d0ca61b891ae859338b4516421f82de0d547828364835b083c12b858d0c3105d67e0821e82672a1c06bc19b1c422672008c01706aa05bc3868da507ce46bc2668495092647440668623086a004204ec09d1266128c0ce8a58813b297400b809d0946296406b813314c1035e2518a59033a24cc52c819502ea274c06b88ab119a3d6c5c78a57015a238c52a417594e6296206bca5b14b2065452c89d301ae04ce0cd8e211321035e52c80d7033a24ca06bca5914ba035c0d68b8f14e5035e52c8a5d09d629540d6817501ae298436c8a5f066e294c25c9181140a204489182c90f8a44bc517825902660ca415543378e0e108c35283371c5a28ba19bc6d914b213ac77188491c7607149308a04835b005c77089d281af29644e98a7314b2388419b8a2f14c206b406b43379c42298452c88ab0e260ca478a8361119a295a03ac8110ab22a3454387fd1196066c0ca899d13be3b4c1a4807502220b4453a8a7f1fa2460429686a50d6e29a424e8a9306f20cda2acca871196209c534819b032a26744ef89bb06924a3c53f42958d021a0c14a4557857a0ac41df82f68aa30f0418d4547802e280a2a2c0170f0a044a2a0c03f004512de00b8a4e8947005c520445986ba3dac3b84421802e1c3438383f78efe093a1f0c017148a11645254161802e05821cac01712fd09ce6a2827318cd0a3e1478112852b0be414583bf05290d9600b860c8457008c115820e8677005c10c81130d0e09e401184811bae0bdc19d815314ce0d9452983c105624aac0ca888913a90d9600b8a430677008c1f883f701323a4c141423b802e290a115c10103ce04a210bc195150d082e00b833a83db097c6f08afa83a32b2c9818a5a8393005c11541c5802e15020e0c1c9038a3bdc0e041c9802e29241968a39018a28320e2c0170ea207b43c184b70f4e406a0e0c01703a21d4436c8a4903da29c4506926110d61fcc37886a51cca38b451b832d042e16c446081c90416009411d8a7b1e2a2a240e080ff1332299c77686e9038a296404289e68477005c5068a4913f20f8453386e914b1082e36c86f10d4a40044bc8a8914f614ec3f341ed83a2) (ReplayFast.packedGroup 6 0x298c47180f914d90ed60da85f1076a282c8aa8a6e876b06d48568817107a453c07c82a0862b14ec29e852b0a220c542a788130f9e066c1d189970be20ffc200809d07ca218a1a2c07f215a205c41e88130f9e14f42958195084217c41ff84010ce602741f285b10fca275a103c53b0a7a081c39b80231efe12a2103c24f1efe12ca030c0611511072e2a18fff097d018625b819b032a06744cf89e1004a018453581cb142638845c78a97097229da0e5c4b7032a27840cd923b133d018625b819513c2066c4cf923b096e06544f0819b133e06740128061171e29da030c1cb14262a3c103809d00c20192103c1cb151e115425b8a13033a00940ca89e10336267c46780831da626ec23e8111076a2a020e5c4b7033a00940ca89e10336267c467889314ee121423f8a7d068a10c40e58451013a020c168841e8397081c06881ca890b12dc0ca89e1119e066c4cf819d004a224c53b8a6b090a004454b84b92476284a242c4b70336267c0ce8ed50049107e10581c68427084c63e4409849e110421543ed8606071a1eec0e109f50d6627c809c86770d64204419f833e2f4a195cf9100fd09561a98254863306d402784388627444c27d42ff80be244a17ec4eb09ca29ea03dc07b07450bb61e0850a85af34441e08d1c858f089c08942b981da00920e4c3dd0139071e15c81c703420ac416b82ed013a072421582c724020cec343855105f90bb615c810105721204163c1b5038e0684011820f01ee23d40f282c685b3107c4ea42d7838e068410782b905ae072424083cd036a0b1c47a80f685af071c0118dd70f4614e402f8959057205c4753807f0553004404d41c7838e095c0e482a916f20aa404e82d7057d0aa60e381c90572095c2c6847d13d20edc16b80e105620b6415442e181f20a9a16cc1db04ad0b5e0e381e504ad071e15c85d70656071c16b848501f6162c423823d018230b40b3870707da0b640f5803112b10b660a98de703d6011c41142d7838e0cac15c8153022612f4207840d08fa05c404e82e10b1a37b439382d905ae27c412382f10b0a0a9a16bc31905fe0f0416b42d985b20bb41e0831285c30ae40e384bd0656151420782e0897b0ae40e381130656187c847873705c30c3c94f81ea838f0cac15c81c709161204170809d049e375c14a448b81f623d434741c786560ae4342848501f6017c42381c688f7160c341847d18590cae07b82b9020208f42c188f504021a0c15381128143067405042e1881a1a0c34282e0862311ec04e42e188f612b404e42df8e020baa163c2df05c10afe1588311058d08d60e48685004608d415cc0250562099607682b2846b198c070847f0902375c04e82b905620b1c19582f68393040424541c781f608d42c586770bae188439881c71bae07aa0e3c0fb046a175c0a981c7039208e413284bc85530b1c15f82a905c24aa4159448b81e600921c7c48b071d140601185890435139e446802489c31a1411340f781ee0392266d29f047e03960728024899304fc211449d941a272c0ca854686230f0417b42f580220a9a171c731005103ce15e80f305610a5e15e82c7077a0bda14ac295052d0b7e33282c685bb0b7c17183c105b90ae615c82f507820c42242c3db0a6a027222cc4810139115e0278292884738d446b4413809e01921d4c4a308aa0d7a1b0c27f24ed0c3e12b833f099627c210fc1b905a9086e011919504ad05e61d4809c8263017c3074025843e104c49d8361082624ec0ca8927124a087c2098179004a04c415381b51286019436c893b09d61c1c716923b125e24ac8178acf1fba23544379255126905e616881788263104c10d813082f32494209413188262494209893b026206540e289268263087c2098065004a24ac211893712861b64383893b032a249c0b78131136624d404e830f1d6a2adc49c86a50a7605e2211c21f0826250c36c893b09d61c1c25c9261126a21ac3b08422843f087c27d4367888e11741b3444d85a20e2a221c01106aa06d422688c1088511360da844d036a0d1c221444d833638844418443961a1f6a166c53f00c906d61668a85088627744638e210369110e0ca8a8481cf300c92c80e7185108d634588f5041d005e00b82348367005c0d9407b802e01ea210c01711c1107e00b88d883ef005c0fb40a1802e0282209c0171261085600b821483df005c0f7440b802e15a21a5c01706950fe600b8dc087ef005c59243a7802e47421d1c01725550e4e00b90c2809f005c0274031802e00c21b4c0171b690d7e00b8a488693005c51642a7802e1e0a149c01713a1082600b835e833f35a41df8d6a831b0da46be413b8a723754091405f802e04ec0c6860b07ee256402f816f0699063600b813b00be149c708802308f625642c9804707361bd43bf842a828b005c3bf413b82a604ec31c85fb00be3e3c1498017054d04ee09d86070b26008a09dc05f028a0ecc02f813b028b149c28d85210a2a26b4323844c8277083c12b818d0cee2564206805f0a2a0a640f181db050e0a6c72c889d25ce072472887a280bf005c09d860b00be0514104870d0efd0516210814480bf04ec02f819f0413005c4ac81330062379a0cfc14500bf093c00b813b0c16162c20681a7033e017c31d85bf10ea0824221405f802e069c1a4805f088507269738e068277005c01189590266)))) (q (q (q (ReplayFast.packedGroup 6 0x132c383860b01a205bc1a88ad909f900460088685049d004601c830f0022034c243923901a1025e340824e8063025c01182570bae00c404d8c2d0b0600e40c9830e8137025c011809b01a7101c26580110625026e0088e870049025e04b809b0062004401c870102e20bac2ff84fb034e163427983288137026c018908f09a6143c01c858d185a378c0b780d1802213ea04dc09b012f025c01882a6813700e4107809b01261c1c17588f3006200440bb813501a60cac0fb409b8022039204bc3b3006200e404b908f0251025e018803902e2039a018c09b007209ec011820f01a2178438382eb0b2204d40068097038600c42944135804600e4107870705d60044101856306ca1c4463a40d1813600e406881298e0e0b92068c09b038e06bc068805f009e37947e6809d078209e2068c03901360dac04d802300220d940e380390a0a0d3c388829b00ca00440128039066e0dac03e82c91d3a0d7c35285cc81370044012809b049e1a04342825701c6211c0f5409b8c0a182c0e38011004a00e40d381e501360e2c4ac830301a2111c34289e910ba0ecc573842f108e1c1c1178267061201941af82c90d4a342a068c9590105026e0f2860b0022026c34280831efe1c441b2409b834e00e4068889103ca00c401c809b03a61c1c87540e78e0e0c22068c55f0d820882041c3db013a020c06882d7176d03461de83c31769020e1ed8083013902ee17b821317ed020e68e8bb9077e344a021c1af038d0046008820f04f600e4021854d0e0e0bac0418171017605bc29485e120064b4c0b040bb8022020c02182f50855020e38380430a9a0044107827b010600e41158a7d08f2400c901404380fe0b44040838b00ca0fb422b40118106010c00880bb08fa11cc154807f010203dc5ab80d08177004402180830b1a00e405d84810aba30b484787050baa134c294816f100e01fc068c2d111fd02ee0088043010602746eb80d10176026c342908f00fe02040e384b511a60f0407340d1810616340a9854d01361a14616908f09061754063816a813700e45bf89f107650046021808302a600e408080fd01a200fc042808109a60ecc287807f0e4e031c05c87db002205fc04d88dc81cf16348478c2d1542142a021cef7010602ec0218129076601fc398871100fe0b440eb895906ea040a021c4c1099e125403f808102a60594021832e817700e426184d50a3200c405d84d101cd04a6041858d00721c1c0f180f711ea080412184cd0202054c09481bf0086079409a9315211e47fc342828f071504d604181530e0e04a4023822f07e2182c1538266825323fc702832e810700e4265833f0046095c4f881c5049e095c01184cb00720cfc4f8807f01063b54160860b0d0a027421091490161020e12b802300fe132c19f803913e206d40948083049e019415392c30269020e12b80230bae020c23d8193899a07aa09ac023013a473c2da833c825306d408080b122f6020c5654115881a0c9a073c16500fd02661d382a680fb08ec231835e809f04d417b40398a7a00e404c807d01ce14441078447025203f402781b480fb026429d853d00fa3dfc01c81e7022a02740e38135077e06ba09acbf70432345208ac07d01ce14ec29e8f7f0072144481581b500ca0e7472a831881cf14ec29e807d0072111c01280e703ce3a1a073c025014202742238f7f06ca021c1ed40998a7a01f401c873701320094050809d004a111c1d9908f01ce171c34740e7876623d407340a188d2117c533409980fa1cdc29d853d1efe00e428a85110132078c04e858d0766423c22380fb091623d411e88b50b7e447c062824304d245240cf8a6713aa29b419a8af0813314f403e87370766423c29d8f7f205501f60118737049d013e1ce88f5018e0d9c2104039822a008c29d853d0072045402785150e2610ac0c987330a82028407a8f7f034e04d404c842114ca01f4563907d095104d67bf81350341064e01c811508561ccc29d853d1efe1c4c0e38219026b34c409a819319d609d414c838a826b08646988d15188e0a04417838b050e33aa050c02501420dca08ac737026a04540f1824e826b1cdc29d853d1efe093a08ac737049e1cdc027853d1a3604542e983b2822b00e439b804f0a7a0ecc5e08d2d211e0f0404e84810571013e14187371a4900e601c81350a7614f40118f7f17ee04540da8283009e14ac0e08e9d04760d7c10390ad013a204c23b87cf1d92128a0e0c5f10475045629d8039026a0a0c240804f0a7a045209ac0390a7614f439b8c0f0766093c2e98f7f211e30446068481013a0f040f18ba28073300c027836502a214ec29e873700463dfc3998c0100ca2ff40118bf700720e2c35a8e9c809f14ec29e804f0566300c18187370e660e2c0118bfd06ca30047bf815117ee00e6143829917e200e45ec404f862a054c0278773026a1cf4215404f8a5614ec18a806505fa07042a788110fee2fe4032804f0a7614f4295848108f202741a283b5040e2a0c1318a6f0c6a3bdc50543b594da298c36c8f4f1dee281a103cf2d1b6204443528206868b27644ea8dab13ad070618a80650382013c4ed41358ee604d4607867910b9070603286630382110c5454315862a0b846014315862a104c4ed4315836a14ec18a834511750c560da853b0a7a145418a8ac7220602b406383b514ca) (ReplayFast.packedGroup 6 0x414057810783c23d42082c267010e040c1cd83130a7a41bc765865a820707941e940db83ea08a2055c26703e20094043c3d3053a03fc352810503a60cdc0da80650b6a1bbc0828337054e021c1c1811901fe02ac0088591020a074c0f184470d4a0cd419b8107054e050407b813d015a214c40c88490fee0e4c06d853d0e4a07540dd826701be383c27b81af08360f8c0818f39215a29c20a0c53d04ce3e4427981df246904f60fc84f303ed041e0da80650b6a13bc29e82670dde212442887f70fe20f7c1d083c506f2106c1f183571e7104160f18267015614f4082841b07d20f9c28b83031f52036c07f8591072a041c188835902d6057c1538699028203dc0fb80d8820f04141ca82670a7a106c1f383e301fe1a94223806509de090c14380f7015a0b2c81f86f110921fdc79c8a71033a128a082c011037603fc2c88267020a04f411584a1002206ec0f18267020d04f60bb81fd020f0e5404dcf9902ca04f404d4105880a036c07f85910a7a12ac0ef8df7062205dc0e08105020e05f43ae82a6835f0d6427b822a82fb40a414c416d86be3a742e682c882d705ac0d781c8812b099c07382a705cd021e14e8087012a0d641ca81d2812b099c04a8022821704640858147214d025604380ff0a7a099c04a841b03c2374204ac0db01fe164404383110d3a14f408c840507d20fac11c816b054e374404a88e7095e051c14840db8a7a099c28e81330835021e04382f10157099c10740878e0e099c14c816d080a0f5c0be91f3010e0cdc107854b0a9a0b5c17480ab01b60d2c5a943d781fe163c7e9432185d20c820b6c16d01fe099c1eb8dd100450f5e29e8267002212bc21381091bbe0a420b6c0ff0d3a111c29e81190982130c14e872507ae1b3c27b83d9021a3a640b68da507c608e41ed8395066d0f6e03286a5036a0a9c2da86ef10921fdc1ef92c307b50f7e53889950336128a1edc1b50742109495686310a8e066c50643d981fe1a741eb86cf09ee019414e86a5088e429c1ca8337036a0a9c2da8dbb0dde189428143d781fe16441e9c26700450f461658394879f0f9c7658615082a010411543cd855201821b5c5110a460baa0a0c14106d50f2e16689da8627099c18943c7873e072210ec58d02ce0872184c40d073106c618481b0876f0c1c1af43b5804a021403b8398875b06fc0da43ab9d0e00921d3c32f03690e6e333868b036904c6188868b0262096a17fc84505fe183a1cbc221006202720e8c14b06b6074490d438fa39601921a7c3e7069d0e3619a84e701a10e2619f825a870b0cfc0da43758172108a1b9c58f04550dae0b884dc86cf0d64142816486cb02040b24357815a03da1a8c17303c212ba136c69f04d90d3e0bc843e81c3038497e434581c24ac2121c0e104850406070848681b3038406c40db81c2036a012c101004903f607e802483a7074c01241c38386009203cc07900490cfe22c8024810b02140124285850a009219bc47f00490cd62398024865f11e401240f581ea009203bc077004903260648024818b0314012406f80de009205fc0bf0049030606080248187030c01240c7818e009205cc0b9004902f605e8024865700442044231835608c2194c54b071d00be01782bc842f004410b42a380220a8a193c52f07a50c660d584d682db159c0b6431591a6071a009c01100250c4e0088976861f110410e40dd9c3a037200dc0110035059e0088166861315e42c043038022137a0d2c01103490bf600887e685eb004443342e580222872170c011093d0b7e008843685af00444f242c184ce4a9215cc011130d0abe00882ae856f004430d420b8022082a07fc01101fd0aa6008891a853b0044494429984ce1312147c0110c3d0a1e008843284bb004412e4281802227ca13ac0110b6d09a6008860084cf004430b41a9802206a2131c0110c25090e1db8488845b0edc1cb422b876e0e6a04ec3df013908861eb809c84330f6404e4213871a0272103c46f0139080623a809c83ff0f3404e41fd879e02720f0c3850139075e1c4809c83a711f404e41c388ee027203cc079013907061e3809c837f171c04e4085810a02720d7c5c1013905fe1e8809c82ef0f2c04e417389ea02720b8c3ad013905ae1d5809c82bf046411c414d88921fb209ac307038d04a63318028822f0a9c69b40818102009207dc0ad25d9039e008853d0c2e0b7a072c0110ade039200cc0471efe164c84281e50032375c27a8133034e00c4008821f1e12039c15b83570a3605cc41181472345039e0d38011043a07f40fd81f5123a0eac7038f67028e19fc9538efe81cb0abc17540e3829a0682069c0e301a303ec01240918d160a7200cc031008e04cc7bf8dd70b26421400c80911cba3c0404dc20f00a603da048c5e90d7e069c00886010e560abc36d83ab022e39747808f9101ee009c0ed80911e7a16ba04ac54b0dca137200ccf7f1b6e011c2c990851bae004404a870705d60c2430081a9072640b400c82a6812b3dfc0238593210a36dc0d380310246004407b80930122025410781a90e0e0c24043c39323e500c6018809b010e375a04dc0310082026c0438f1c813700c404d926702be12c2018c03103c6026e008822c806348ac0428364802300c40f8803103c6004201cc1e10579004600880d105c2093a008c01104ae00e418781ff067e)) (q (ReplayFast.packedGroup 6 0xa0c0d0817f01a623d4183814082cf06d400880610b0609d40b3837104ae079c0e3813500b208445ff418d8022018415e8d21060e01620bbc0b1043a00e20a3c14701fa0c4c0bb81170c1e07d4014825701960074440824d12260b4a0bbc15f00ca0c4c030817702fb02040b04177826a040a0b5c08100fd057e0628ef482b70d641428218829f0204012414783d200920a0c35f08ce0dc41d441338b06025c0b3825682330794011411781ca105a08ac01d05b5042e1988d2c820310ac172824e817702c405d83bd0679037e1d880c3087d032e6a9868f0369017604280d080b7162c2c3839a80b3151c31884a28017002c072400f9402273c19289ca8017003c04c805904020b8c04c817703fa002c02c820101be084c065800f038204c424785490232144c02e84a700b60da426e40df881a4584065800b013207f40bb805d99060e52007c00b07ba103402e9161022a026402c81fd0a92002c0e08177003a037406f800f09b9037e5a780ed1671003e007839505a20b2c1c5826d0ead017604c8213091e01641008549081a162c00581ff03fa05dc00e825702a62b9c10d9315086a1c1c8f9801303d6208c2d5805c80b302640fe800b01be1034080868503fe007457382570126036402c81ea81bf07d40a040dd827e0e52065c3dd001501ae1a3819d1181014e2668256801702640fe801d038607fc0f581d3001636dc19f806b01ee016412b8053027642d2035c58f001a01ac12b802301ee14042668241216a175c17190b70e561cf4118816f05422e5c294400b813207f400e81ff03d60cfc0e180cb0586037415280df001627ec12b80f71f82133417982e9210e041e150811681bf007406580dd054a02640fe81ff05a207ac07b805904ae07bc02940dd819602640fe81ff003a07ac02280dd00b2095c01180530242045206ec09903fa03da065c09903fa00740ff81eb067e070c0e9838b04ae008c07b9003099a162c85b90b500b2086c716870702de07648f9855f202e0c840a74099803a0ff404c814100ca04cc085801d020e002c02084030326032c197802301ee07ac2c5868501be03741168e2d207e051c0a4c07b07460d7c5388a0d0dd22a2a0a3c13f09ee0d92065c01d0282041c04c84030082064c08580e10a920f7401180f7072a07ac2c5913f027e08b471684f70495026600e80990196008a04cc01d07fa007401190d30a9201040a0810b003a162c116821b01ee123c383853b262a10d420e91ff0a52026436387310eae0e2a04cc53b07e6394426380988283007412b413b86320ba4787413185a20e5200fc01f001a0054098839482670034083413189920f72093c18f0525042e02281078196039600e80228197162c18440af8a8e18bc164409b8126015406c408790460c7200ec087037200740a085930136376c0a281db05aa056c03f409b805205140d380cb05a9021e0f181b9003a0e54043814100c20e2c012840d03a60cdc19a820f036a044c18281f506be128c2a385310c620d5c0394087837200741ca814100c20e2c023859306f20e641da8447067e070c0da8113060a124c1af823b094613b484c85ed21fa0c9a00ec01d088e051c0dc814100c20e2c1bc80650d5e021c0da802901360524182835f09d6426440988151b5e3e5424d81e11d39026e04381b90282042c366408783720504030838b00ca1abc0a3801d081a164c02381af066e0c4411581e3013612ac8cb401d828e06e40a0838b0b26011c0d78133034e041c072801d0456049c29c8ea1027601c40f28691028a152c0af80d30dc2383a00ec1b9028201841c580650d5e041c00e81bf005234e200ec1b900ea051c0728087020e0e2c2c98047035e05040d3809d02e202bc3488131028a1d8c165801c81cb041c0a383f103720e2c0a0860f01ca049e0da806100ca00a435781491afa0c14233835e81cb01840a8807500ca00a435780e517aa049c6094107837205043668147020e183c085c4ab028e07840da81b9071605040328f311f5600a46e985b504e6044a083c1b9028238643668f31028e078c2c98047035e3e640d38e11020e042a0afc08708320fa40af41478372164c023839900ea0504030838b035e051c09f816503b607946db80650d5e05ac1828e7f1cfa0d7c1648323055905ae2a282350291051e0dc8593008e0e6403a814100c20e2c1ee806502060c142a2833f0049050600d8018827b08040da410f802a0dd2085c10f004d041e107809301a504160da80291aa5040e29f829281ff0b3c1e082fa81df162c15b40e7a0062b5c10740e598262f540778d7c812b06f4011408780363eac01181e5010e06d41c5801b012a0182057c061036a025603280290d5e06346c0866b1b05021e2af85530036046434685bf073618fc0a2401b803602542df8087034a099c160836b003602547e784a107220fac28b851d0abe14f4143811900460e6c97f85a50b4e22c426e810b028e08241e4409581fe021c1338119012a069416083e9015e0dcc0238022812b006c0df801b05ae006c1338087012a0e6c29e82871f42198204ac0870a7a099c083906e8037025400d8267010e040c1cd85a7036a019405590e90a7a3f3c0f08351094a088200dc267010e040c1cd83130232041429e801b01ce2c5c0724105810e06d403280ab020643a429e82670232) (ReplayFast.packedGroup 6 0x2de33180b6817b198c3d340bb8cc63e4a05ac663255d02ce3319150815f198c8c740ab8cc6423a054c6630481026e331865c812f1dcc0da40958d0e06d203bc685036901ce33f81b480df19f40da406b8cf606d202dc6770369010e32281b48053198c1534015802a00a430a80948053016c0148545005201ac020839507ba010c00a800b0c1e2b441078265158e026c158402980d601041ca83dd00b601840218015001600a4188860f15a2008c1078f05158e06e404983230716015c18280651c260b22014c061088e06d4168838b00ca00a418292630d5e01ca035c041072a0f74035805b00c2111c238806f114e0b442a2838b00ca00a418286af046605b2037c04300b601041ee839500d601bc1038471036a3d6c21a8061088e144c0668323072a0f743af88f9071601dc0ce8305141a2a2c5678a3680ef0d7c05782c9069214c4274901080e70d7c0578db9059101be1e8804080bb0e5471083dc80b7005400dc26713ea006a02bce7f235e015c06c404f8d5e019200ac0150087010400fc1c507b9005600f805b009e017400a8043008206d400880610bde03b45fe404f80ba0054188805f0086013c21583c10d0e09e202ec0150082087411e868515cd016e00a820f081a0c5425a82170d060bb41884015803e00fc0d38014803f004412b80230996103c2eb832909c2093a00ac21708e2005402083dd0a9a007c21583b3081e101c1778318803f0044342820f028a026c8d74015892a010400a802704f6143c11e801e802b148400a805510e60f72020c04100b60044055826700160b7c14d802280b7016c0a9806f00820cdc02e86510c9a01cc014821701ee0ad430a80da80bb01bc02d8041066e0172029c05303d501ce040807725ae01fa037c041066e0b1c02d806100820cdc113833500de34dc08080db0bca2724030838b060a05840e2835f05920b2c14985310e420d22037c1b507f20c14226827680b7010419b833500b6197415082271a6d016e02083370a8a025c0208335066e018412b81ab0a96016c039830700461c340fd806f01ee07ac0ba88f9216901be020806f00ee208c0138495048d01ce02081d3066a0cdc0da806109460d7c2a380590a6201cc05680b5235e0a4a04bc06100b6010419b81b5066a074c2238065005216d404b828d037214fc1c58305016e0a4a034c4ad0ec601a2053cd1b17820f04696406981fe0c0202dc0b300820cdc0e980610152167c02d80230b06420202dc0b300c202a4312805b0b62010419b81b5066a074c22381b90716029c10785e50cda210440c909b06be29c418283a100d23ca2053c0b300c202a40f380a7048a03da059c05b063e02aa054c0a700b6036c38985b100820cdc0da833503a6111c2f280a909c2044c05d838b060a02cc1af40bb80b6272405340b3a1360fe46ff40a9814e016c2f140a78b62010419b81b5066a074c22381190bca099c05980610ce620dc42087f71c76206484d835f141a29c490e8c9d062e276c07d8a8a80b716c40208337036a0cd40e9844700b6025e00880610bde19cc41b88410fee206484d8a0d14e20edc1d08631084a01a627f883880b716c40208335066e074c223805b03ce071c00881b500c217bc1db81352136205c41e866d0c4a0fe402ec3530815016e0998022808301a4020809700ba051c15380a700b6030a053c09700820a9c034815300ba051c080865d1be24a9c08b801d03da10ec45084111c2a31c405e81eb0b4a0f3c03f8163091e057426e40698082025c02e8147082e029c3018069054e02a432e865904be031c1a5807f0102067a054c09700820a9c034814701760d2c68740698152105c05386150b2a010404b805d028e0a9c05e820900fe01a4061c0cb107e3c6c1d7908080d3050c32e83871c2a31c4034816303d502f604b8041028e02ec32e8387018e097a05dc09700820a9c0a3883f018e2bea054c0a7012e010402e82a70216079c01240a7882e010404b805d01de0a9c1d9409780ba037c02f80970106078c05d409781be017c20b81471f9a025c1d981e7022901060a9804105fe037c02f84170c0e17ec05e812f0cee147a020c0a902a6029c07e80250172010412440a79226054c20b80a704ae175c02e80ef0c2a13cc05e81070ed502f61aa80a8814f06d420b80a900ba051c10e80fd018e029c17280c2814f02f401480a681df175c10e82b901de02ea08ac23d01a1037e30781168153053c03f40a7822e1854301815300ba051c12b801d1226173c085859f0152079c0dd88a107ce037c053838c821700740854107817a00a2061c18d08ce114c53840a784d6029a05ec01104ce045a02ec0c30e1a030c02e8117017a183c30a860304ce054c01485ce818702f41b8805d022e183c0a38106817b017408b860f0c2a054c0a38115069e0f9c0bc80c3018e02f403f8359050a056c04e801d04ae075c208859f1f8a31c46ad833a822b01740a380a9010a096c00e90d504ad02ce2cf9100815302cc95f859f0152440408a841682cf031c0a0c2cd052501760a0805f082e051c02e83b31f9a02141c4405d847a01720a0c01100c2051c0da814102ce05fc1028371060e01645ff8d29041a089410e8cd482ff051c0a081670502440417285d1069e095c05e820282cf083c1cd88f500b905060da801100c217bc0b38417041e))) (q (q (ReplayFast.packedGroup 6 0x12402183ad00ea0272024c05700360d640a74039802a015c01c8a7102f2008400d80371a4a05141ca8359075a0e5a01cc01500d2015c01b8a8b065a299c01c801a804300540348057006e2a2c1968a670036111c010813d14e200e631a907f09760122010c065002a006c070806900ae00dc545832d09de008453d848f00723c9430e80610dee14ec0c889db072a04fc73e8e1b1e4100e600a844700d2015c01b8a8b065a299c434886b0f9e38bc3f980390016010c27b8fc90d4a439491f80611c560e2a010c01b004201ac1ca4021802a015c01b8a8b14ce01a4196802100c200441bd8533088e230c45f861d071e142437f86fd0c6601bc2718d3f100217d43fa406f8022002c35886b50f1e1f3418682f680d7015c01b8a8b10d61fcc89a844c80d3016c02b8a0c80b7007c00d4039803600446508060806f00dc01c802480af067400d4043872a006a01cc01b11f2010c07c83550e1a062c02b403780360f7400d816f01ba0d740c1402587ba006e012816b0035009600d803724c623e402d81f08037006c1c28024803700e400d804100d601bc03482f9012a0092037c06b0b6200e400d804100d2006c1b180371a06346c3b1808080d700e401b801b00d60d8c04b849100de346a04bc01b008201a2035c01b008201ac256828d051602641e18d2480d7006c020811500d2042c0d140698132009201cc01b008200dc1bc803900d6025c034810b05ba06842e5811f06360f0415d409780d60de401c803700361244053806f812e1d8c0308305071623e41a6406b806e16c40358bc1077e3494037808181020192035c03700d601942d88081802a14fc6dd88f9139e27544ed86dd0a5e3b9201cc01b06c6044c2ab8095057d00de01b8039079501de03b807e8073005401b8a67151600e4056801b018e03145388a0d07ca0cb431a838f10da1fe42148aa5088e02140124039806e2a2c01b80811dea283400a801b14ce019436c80b10dd200e453840b1870a03f2040c03707950126747838e806f005401b8421002a00dc1d18f5b002a00dc0248a6314da22bc00d80ad016202e406280bf140e0cb431a838f10da21bc3fc8819074604fc040812306ce114478c4081802a45dc84f80808163005401b82d88093005401b8039018e108201cc3a701f900de01b8039074e01240b580d0809300dc00d8923003600dc01c80c901d60e9c03f849d00ee165c4088e3b071e189440a87f300ca006c27586d90d9201840619167073500e601b8039003606544eb403782be38b400a80390092031c53c801b14120cb405c80e7146602c41c28025050a00da058c6df116622dc2a6852f08b613a42cb9009201e398c40988150a121bdc37e816f00c21f3c3f991f3002229bc032837b1d9a17d41fd4049802a00e407e83a7070a29e47598a331e421b7c09f81488073006c01c819b00fe071401f4039807202b40248081870a01de142802480e7153c031c4eb00c900e604080f68037006c1c580b100c6009407e807100c20d7c1a480650dba040c8a980c7007101c60f180cc80c700541af801b071602c41a4823b070a165c40a87f300ca01c495e401b802a08ec031835f019e006c1d3838500ee01cc2518049004602b407b81dd01d205f42a3401b802a0d7c11d802501fa006c01c845b018e036a031c1b904de036407e816700c5036e142807e80c709bc03180d904ae005425180fd015a009411d835f00920a1403c807f02760732024c0491549036600a823b019a018429b80230bca111c1d3838500ee128c1af83e509d22b2440888130fee1f3c5528401064e0df48718c8880c7005411d80cd00c2008c05883490222036c22383a7070a01dc251835f01b213a45648e9d102204943fb8493154a04dc05680f700c6056206dc0cd0046179412b802501fa00f40e6811d0212048424980db018e049c1af40db83ea024c860831907060c8c0d940cf802a0cac1d940b19c5a0502038c6a50d5e1ad40308e9d0a7603b201cc01500710106008813500c100fe4c484b9134100e611d844b0945006e00a8011007202c41878282802b00fc00d801501bd006e00d8129002a349460180f10081017e3b18144807f00fc00a80db00be03cc12d8075029900fe06d805f01e6005401f820b052d00fe07180db00be03cc00a804100e2020c14b83b7060e11a4562834707ba00fc1ca8811027e1d7c71d80cf0a8e09841a489c3059208dc1aa881a80e3036c00a805f008203cc0418071072900fe01f80b081c7006c03040db81e6006c00a804100c2036c071839b0506083c183846b11ea0d3c08340db8036018400a8041028e11ac0ae80db04ae23d41a7815b07dd0576020846b003601840798015040a0dc40adc307020d054e69c81130e2e34ca079c041072a07a400d80610b62005402082d105960e2c03286af0dde214c40c8153075a2b141af830501e5054e032801b00c216c407f830506920d7c442804108da0d7a0a7c1971331006e008801a829b0e5402040df81be06d2082c6630209051e33181768287198c1a241338cc60a82097c6630a010466331821a822f198c0d64115846a06d2085c2950369017e02f81b4820f198c1f041018cc6085a07fc6630a8903ee331817481df198c0e740ed85fa06d206dc66305c903660a681b4819b0b840da40cb8cc60a3a061c1a90369) (ReplayFast.packedGroup 6 0x8c001801f002a01841e880650716000c02b801f06921b748a9835e802b0b0c00a8064804702cc0658061001203bc01180270002045c12b85550ba2076c0dd808d0a8e094c12880c1018a0a4c1a08353010e0d2409c82c8804f002401c8d808047002469580cb00c2000412b81b907160c14162401586921b74054835e8013002414d811c801301841c58009060a03fa004c0af00c200a403e80391a65000e00f80288003032c05380230b62000463f800b18fa000c5d383c1038603dc0f5805301f642d40188c848007032c00080a7004631fc0058c7d0aee00140658bdf001631f401a80f5182e0224051879b0fbe01e4142838100fe125c6448e350256009c6158499190d00060018001173e0214002c04300c90006065800300462fe40058bf7014e0f0401681c30f5e40cc3cb804d009600045f28bd702a208fc07d90b517fe23e4716807b01e5000e06580a70bae008c2d880330012000c15e8083176e01542c5802d000a01c43d687af0e261f2c3cb8067002a0c34022805c8007032c02a85b10196029c2bc8009001600bc01985e500460014047808b2142011c3d687af16ea2dc45da88430f3a1e5c0158067000613c40aa80430776055c7978ac1004e01a468c86bd0d721c5438c86950a19011e04480050b62032c05385790012002c01790a10f5a1ebc3e588430f3a000c02383c100860dec5608027177e09fc35c830b0d2e0d8c5d782e91765011e06580a7038640cc5d281eb099a025c85a8bbd006323e4092402f85620afc17b864300a100260538009004e044c05380cb0012047438980270bae00c4011805f0112011c05e80a704fa09c401780631842311401e81cc80c703d4614402f805e03d460c8109182900be01781091889017e06580558af20142004c5790196002404480508013008c004829f01ea0af2004c0230196175c0188047006615e40048c2704fe0d8487087a90f5a001c3e087cb06160d8c60e82e921ee3062004c033019606ac07a80931a4609fc1b090e10f52001400387c10011009e398811c801301540048c45007a009c08490f719cd011e68880f5183d008e03180990046032c2eb80a7008e00c417b8d1b1a2e2fdc63e8579006601a40db87ad0f960c34185871306c6017c681406985ee09fc1388d1902f63392023c4470755008e011809900d2039468a4023813201a422380ed1a2a23d40118bfd0b26011c06980f1002a021204cc069088e026404d80ed11ea30940528bfc813715dc1de80ab013201a45fe40998196029c2bb83bd01562f7c159809b01321c4c3988c0104fe02f601d87ad0f960c32055c0f107ea00d44b8409b9806322401980f11f79026606580a7077a00e46018c8907ea41ca018c0310b1601c202ec05d04fa09fc62687311895017664487310671007e0ce801b00ae019402e8a8b003a1b641ee8395027e007c50680bd01c20364196886d06b2026c83f883d0b6229c4055804900ea05e403085e502ca072404c82e6820b09644fb838a802f041400b405980b2005a00ac0150731049e00a8143002d04960998016824300541cb4019802a0062018c0150061047e00a8a30823b005c00a812e80f7005403d4119802e005408c4117802a045c00b4115802a1082085c017002a0e72080c101002d03fe07f801681f703ec00b4107802e005421c4103a49e005a077c017002a03ba07cc3b9002d03ce316801681970054065801681db0d0c00b40b7816e005a05ec0bd002d03ae589801681d3467400b40e7802a22ba05dc0bb002d038e2ce801681c3486400b40dfa4b6005a06ec835002d02d605a801681b71e2400b40d9a482005a06acc55002d03464138016819f00541b640cd9c4e005a064c5eb002d02ce00b8015016502be00b8015015d030e7f0801681733b1c00b40b1a236005a055cf1f002d02a67fd8016814f005c00a80aa814339dc00b409b9d7e005a04cc0151b6d025e0548016812b026c00b40918c56005a040c629002d01f62f6801680e300546fd801680df00544c9406b88ba005a034c66b002d018e334801680b7118400b405788ca005a024c66f002d010e2da80168083119c00b40398252005a01bc631002d00a600a823a804b19c400b401d8052005a00dc01514cd005e00a8037003a0b2411d801b002e128c01c834901aa151c16681c50525008637c83cc802f006c1ca80150082008409e801d04760d7c2cb88150fe6204c6d788111c7613a401b82c9004a151c03280390692270c03080110016010c00b844c808713dc57490e4804b36540124041802a007403e801a8043005401b801d059208ec00d805b0a8e008425182150c6a41c4408835f00c64602010c015003a0d7c01084e9047614bc02d8547008600dc16480650db2010403080c305960d24199900f0c4a45640484041802a0b241af823b0b2e204471d854713860b2c1a44021802a007411d835f00b6151c01b82c902f2010456488111c76008401c806113860d22020c01d00c60d7a01cc3d10035008600a804306b2007411d835f0a5e00dc164839700ca16c48e3401d80360e5400a801b007202840108037003a34940a281e50199007600a801b0072028401082bd05a20e2c00e830500e2018200ec015003600e4050802100820af40418305003a03340304039802a008402b8a67003600e42278a7102f2)) (q (ReplayFast.packedGroup 6 0x12c00983a50b6206e404281eb1e1a2ef48198c84800f00440008101002a28dc0328009001a005c00386a5118622fc0078c451882002c10f82d50ec60d749668c43185609bc6248a0d14f615f401d8091010205a2003c00302021a9451b800f00ca04440ab80190f8a212406d8085000e2edc24c800b17690066001810102221a9403286dd026e0aac9218104802f000400b82a914190056008807f0006007c00a81d10009005600180010e023d94312800f12aa0194538801300860004001810106b601944aa800f0e023d943128a71002616c40428eb30706062c05f875a8027009441b883b0fee1fcc42f8028801f111c002810a8013000470e8009001a44b4062835d0dca47f4015400980021c04007832300121db405b92ef086a0012007c0111a1e0d5403f400d802201fa001c011001a004c01f8015133226540018989004600cc166898500ca4b448d7800f102100560008011059a0aa44c2401380ca00444cc8039102e20f440a87f309d20b344c280431d9a263400989a12436189401a40138002004401982cd130a00c4154898880230b3402689db002200e427488150fe601940218012802301344ed8107001a0d641428101001a00fc4eb802300ca4b4440888170fee20f400889e30032272c01b8025005e16c41cf801480330004080870703ea006c1a982f50446043400c80c103760dda00cc001003200b431281e5078e00ba008c10100464b444088e3b008203a402489cb015a00444e7404d801a04fc790912f1c42031c00ec125012a007469b403f83860012016c10103ea0952007c7f7015a00b2004c00f0011000e004803f0005012e0e58002800f001c1b7404981f20022023c9bd0011010600484b9000500e62cb8002806b037c0014033816a000a018c0d5001100be7bd8002805b030c001402990ae000a013c37b0005008e29780028043065c004401f8336002200bc32500110016004801f01fa0b340638077000a000c2d8806509de01fc4ed8597102a1fcc009cecd0596273a002c00300d6001468e401183ea0662006c01f00130504001835f001a0024164835b2436052c0c380270c4a02b482c84a3087600a2006c001000600841af805b0a5e0d24008806509d61b7496888150fe6004c00686a50dda03342d88016801b000c009834906be0034032805b0a5e4b4440a87f300120b2438082eb0a76008c74e401380060d241af814100ca016c29780d725a1003603280030bca00341af805b0a5e050400482c925a2205c41e801306ba0164024401380060d7c02d852f25a2003425188110fee0d1c00482c904d2098c279870102821dc43b586250e6e415c0568cef019d0036001835f00b614bc016862500ca4b4440b883d001a1794024400d80060d24032835f09d6001c030805b0a5e4b4440a87f315d2004c006814107aa0612015cdc909b61b840c482af06fd004e001835f00b614bc03292d1102a1fcc40887c500120b2400380610e020d2436e802d0c9e192c006834706461d9c3b180131d3a2bac1c586c507e60b9c01582a31d12124a009c25d002500b60018021001a11140a0852506be016c297834900ca001c968806101ae00ae5638140801b00841af8141001a00a60638625086a0e5401483590006016c2978065000e4b440308817024220f42d880248053000c29780a1102e20f40718064801b0504063802106be0d240068127087a000c2978065000e1b740648061019a1794352836a801b050401080c706be0d240008011072a003400b402182820d24010817900060d7c29780a1102a1fcc08180648043000c013839f06be016c251802107ca2022013c00306be016c29787f7102201ca010c00309460e7c26c835f00b600241648347030e06041ae851500b2215c03687f702e2204421190ad01a23a7427691290925006e38681f506a60b4a00bc35900ea0052006c00300b614bc03285b10bf10026004800d24760502006c00d092500260a0800306be016c2978547001221bc40c8072802b027400581c8801b00340a8807e801b000c1af805b09da2b244088e3b0012151c010923901d6128a004c0dd1c5a0d22001c02900060454073800d00de04fc0048017017e005427b812306c9005608a8017018e042c006806f002a047c00d842d215a20543f9806500472bac2264017822a00347ad806e802b38b408a400d8336006a004c00d027e043a003c7130003000400480610072054a000c0010196005403080650d5e06e41c54001800e00040118016800f00ac06580150046009c01680610012019435786ad071600bc0d887ad0f4200c414480390196319c04f811b000e438460840318046018400a802700ca1abc00480cb005e06c43d487c10d4e00ac01680391a8a3044028800703e500be0138023007232aa016c57f0afa328a015c061000614dc00f80270bca0d7c058802700460054030806500721ab41468d710fc632aa013c0010046005403080650d5a010c00b8061007203fc64487e31a35005e31280cb0016005a000c023002a018400482570232162c027838b005a009c0008d1d006200ac017403180d600be042825a804f007c013402d80c202cc00a802304ae04642b8804f071604c402780cb00022fec6948c810176438c611402b8082006a013c3f7247e0e5200ac0150047160c0f28118802b) (ReplayFast.packedGroup 3 0x18021000600440008005001e007c03f8065008e0aa45068031007e0072002c0030042000c00f8003002a019451b81370dba003400b80051b1e21243e282ab04b20e0a002c101002a28dc004800d002e230400780070026002c02280051a0a4b5c5388763141a00dc69040138002000c0038015146e01944aa800d002e1a9436e800f0e02006453d801306aa340a00cc0010a76392417581730bca010c05c4013800600444aa8015146e019400688c1001e123424b8027025a40f401f8a710026283406292d7007a03da009c00302021b7409b822f006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28429 : (runProg 6 (evenMask 217) (s28429,get4 s28429 0) p28429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h70 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R (R (R Z6980 u24 24) u70 70) u88 88),Z1967,Z1967⟩,Z2769⟩,⟨⟨(R u84 Z184 84),(R (R Z4049 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1326,(R (R Z5181 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2094,(R (R Z7429 u24 24) u88 88),Z2094,Z2094⟩,Z2877⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4620,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1519,Z5757,Z1519,Z1519⟩,⟨(R u45 Z2300 45),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z772 u80 80),Z4888,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z7848 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,(R (R Z5121 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2003,(R (R Z7112 u24 24) u88 88),Z2003,Z2003⟩,Z2785⟩,⟨⟨Z263,(R (R Z4144 u14 14) u78 78),Z263,Z263⟩,⟨Z1351,Z5239,Z1351,Z1351⟩,⟨Z2195,(R Z7467 u64 64),Z2195,Z2195⟩,(R u113 Z2937 113)⟩,⟨⟨Z495,Z4734,Z495,Z495⟩,⟨(R Z1571 u78 78),Z5819,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2324 109),(R (R Z7675 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4920 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6722 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2603 113),Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,(R (R Z5148 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2046,(R (R Z7230 u24 24) u88 88),Z2046,Z2046⟩,Z2819⟩,⟨⟨Z332,(R (R (R Z4170 u14 14) u78 78) u112 112),Z332,Z332⟩,⟨(R u92 Z1440 92),Z5301,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2226 107),Z7534,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2979⟩,⟨⟨(R u107 Z547 107),(R (R Z4766 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1604,(R (R (R Z6056 u24 24) u70 70) u88 88),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3203⟩,⟨⟨Z926,Z5032,Z926,Z926⟩,⟨Z1853,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1853,Z1853⟩,(R u84 Z2664 84),Z3553⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨(R u93 Z1281 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2063,(R Z7277 u64 64),Z2063,Z2063⟩,Z2839⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨(R u93 Z1498 93),Z5625,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2243 43),(R (R Z7634 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u92 Z607 92),Z4859,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1625,Z6336,Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z7788,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3244⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R Z5071 u14 14) u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1889,(R Z6937 u70 70),Z1889,Z1889⟩,(R u113 Z2726 113),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z5108 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1975,(R Z7004 u70 70),Z1975,Z1975⟩,Z2773⟩,⟨⟨(R u1 Z195 1),Z4116,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1336 92),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2100 u112 112),(R (R (R Z7433 u24 24) u64 64) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u65 Z440 65),Z4644,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1537,(R Z5769 u112 112),Z1537,Z1537⟩,⟨(R u45 Z2309 45),(R (R Z7663 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z776,(R (R Z4907 u14 14) u78 78),Z776,Z776⟩,⟨Z1770,Z6576,Z1770,Z1770⟩,(R u113 Z2553 113),Z3323⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5125 u14 14) u78 78),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2020,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2020,Z2020⟩,Z2791⟩,⟨⟨(R Z272 u14 14),(R (R Z4152 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,Z5270,Z1371,Z1371⟩,⟨Z2200,Z7479,Z2200,Z2200⟩,Z2949⟩,⟨⟨(R Z506 u78 78),(R (R Z4753 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1579,(R (R Z5854 u112 112) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2328 109),(R (R Z7679 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3188⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4932 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z6789,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113),Z3488⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3858,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1192,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1192,Z1192⟩,⟨Z2050,(R (R Z7235 u24 24) u88 88),Z2050,Z2050⟩,Z2823⟩,⟨⟨Z336,(R (R Z4176 u14 14) u78 78),Z336,Z336⟩,⟨(R u92 Z1445 92),(R Z5440 u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2230 107),(R (R Z7569 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z556 107),Z4775,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z6074 u70 70),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7731 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3207⟩,⟨⟨Z954,(R (R Z5058 u14 14) u78 78),Z954,Z954⟩,⟨Z1869,Z6850,Z1869,Z1869⟩,(R Z2675 u124 124),Z3578⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3882,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1293 93),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z7288,Z2067,Z2067⟩,Z2846⟩,⟨⟨(R u16 Z358 16),Z4423,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1503 93),Z5663,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2247 43),(R (R Z7638 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u45 Z633 45),Z4864,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u92 Z1658 92),(R (R Z6404 u24 24) u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2518 113),(R Z7802 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3258⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z5090 u14 14) u78 78),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u109 Z1924 109),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2742,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1105,Z1105⟩,⟨Z1986,(R (R Z7030 u64 64) u70 70),Z1986,Z1986⟩,Z2777⟩,⟨⟨(R u65 Z231 65),(R (R Z4124 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1343,(R (R Z5189 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨Z459,Z4690,Z459,Z459⟩,⟨(R u93 Z1547 93),Z5785,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2315 109),(R (R Z7667 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R Z4912 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1775,(R Z6628 u64 64),Z1775,Z1775⟩,(R u113 Z2557 113),Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1159,(R (R Z5130 u14 14) u78 78),Z1159,Z1159⟩,⟨Z2026,Z7196,Z2026,Z2026⟩,Z2797⟩,⟨⟨Z309,(R (R Z4160 u14 14) u78 78),Z309,Z309⟩,⟨(R u92 Z1387 92),(R Z5280 u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,(R (R Z7489 u24 24) u88 88),Z2204,Z2204⟩,Z2960⟩,⟨⟨(R Z511 u78 78),(R (R Z4758 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1589,(R Z5954 u70 70),Z1589,Z1589⟩,⟨(R u45 Z2332 45),(R (R Z7683 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3195⟩,⟨⟨(R Z905 u20 20),Z4994,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u107 Z1828 107),(R (R Z6820 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2628,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R (R Z5156 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2054,Z7242,Z2054,Z2054⟩,Z2831⟩,⟨⟨Z344,(R (R Z4184 u14 14) u78 78),Z344,Z344⟩,⟨(R u92 (R u84 Z1453 84) 92),(R Z5548 u124 124),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u107 Z2235 107),(R (R Z7573 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2997⟩,⟨⟨Z565,Z4780,Z565,Z565⟩,⟨(R u93 Z1612 93),(R (R Z6100 u64 64) u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2505 49),Z7776,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩,⟨⟨(R u84 Z968 84),(R (R Z5063 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1879,(R Z6855 u64 64),Z1879,Z1879⟩,(R u113 Z2708 113),Z3614⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z3978 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1312,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2078,(R (R Z7411 u24 24) u88 88),Z2078,Z2078⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u16 Z368 16),Z4506,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1509 93),Z5672,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2251 43),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4872,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6465 u24 24) u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R Z7826 u64 64),Z2522,Z2522⟩,Z3263⟩,⟨⟨(R Z1063 u29 29),(R (R Z5095 u14 14) u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1943,(R (R (R Z6971 u24 24) u70 70) u88 88),Z1943,Z1943⟩,Z2750,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,(R (R Z5117 u14 14) u78 78),Z1115,Z1115⟩,⟨(R Z1993 u70 70),(R (R Z7107 u24 24) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2781⟩,⟨⟨(R u65 Z239 65),(R (R Z4136 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1347 92),Z5223,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2175,Z7457,Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z483,(R Z4724 u124 124),Z483,Z483⟩,⟨(R u93 Z1554 93),(R Z5797 u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2320 109),(R (R Z7671 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3177⟩,⟨⟨(R u16 Z795 16),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1780,(R Z6708 u64 64),Z1780,Z1780⟩,(R u49 Z2579 49),Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z5134 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2038,(R (R Z7215 u24 24) u88 88),Z2038,Z2038⟩,Z2815⟩,⟨⟨Z328,(R (R Z4164 u14 14) u78 78),Z328,Z328⟩,⟨(R u92 Z1391 92),(R Z5293 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2213 43),(R (R Z7510 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2970⟩,⟨⟨(R u43 Z531 43),(R (R Z4762 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1599 93),(R Z6026 u64 64),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3199⟩,⟨⟨(R u84 Z920 84),Z5014,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1838,(R (R Z6824 u24 24) u88 88),Z1838,Z1838⟩,(R Z2651 u20 20),Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2059,Z7263,Z2059,Z2059⟩,Z2835⟩,⟨⟨Z349,Z4224,Z349,Z349⟩,⟨(R u93 Z1494 93),Z5594,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2239 107),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z589 u28 28),Z4825,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1616,(R Z6232 u64 64),Z1616,Z1616⟩,⟨(R u113 Z2509 113),(R Z7781 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z988,(R (R Z5067 u14 14) u78 78),Z988,Z988⟩,⟨Z1885,(R (R (R Z6905 u24 24) u70 70) u88 88),Z1885,Z1885⟩,(R u113 Z2718 113),Z3619⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,⟨Z1316,(R (R Z5177 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2085,(R (R Z7425 u24 24) u88 88),Z2085,Z2085⟩,Z2869⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4592,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u93 Z1515 93),Z5753,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2277 107),(R (R Z7655 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z750,(R Z4884 u112 112),Z750,Z750⟩,⟨Z1731,(R (R Z6480 u24 24) u88 88),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7839 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3305⟩,⟨⟨Z1072,(R (R (R Z5099 u14 14) u78 78) u124 124),Z1072,Z1072⟩,⟨Z1962,(R (R (R Z6976 u24 24) u70 70) u88 88),Z1962,Z1962⟩,Z2762,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,(R (R Z5105 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1969,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z1969,Z1969⟩,Z2770⟩,⟨⟨Z185,(R (R Z4050 u14 14) u78 78),Z185,Z185⟩,⟨Z1327,(R (R Z5182 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2096 u112 112),(R (R Z7430 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2878⟩,⟨⟨(R u1 Z414 1),Z4624,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1530,Z5761,Z1530,Z1530⟩,⟨(R u45 Z2306 45),(R (R Z7660 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z773 u80 80),(R Z4894 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R Z6530 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z7851 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (R Z5122 u14 14) u78 78) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2015,(R (R Z7113 u24 24) u88 88),Z2015,Z2015⟩,Z2786⟩,⟨⟨(R Z268 u14 14),(R (R Z4149 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1353,Z5248,Z1353,Z1353⟩,⟨Z2196,Z7469,Z2196,Z2196⟩,Z2942⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨Z1572,(R Z5828 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R (R Z7676 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4927,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),(R (R Z6730 u64 64) u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2604 113),Z3418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1188,(R (R Z5149 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2047,(R (R Z7231 u24 24) u88 88),Z2047,Z2047⟩,Z2820⟩,⟨⟨Z333,(R (R (R Z4171 u14 14) u78 78) u112 112),Z333,Z333⟩,⟨(R u92 (R u84 Z1441 84) 92),(R Z5303 u112 112),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u107 Z2227 107),Z7535,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2989⟩,⟨⟨(R u107 Z548 107),(R (R Z4767 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1605,(R Z6058 u70 70),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7722 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3204⟩,⟨⟨Z934,Z5034,Z934,Z934⟩,⟨Z1856,(R Z6838 u64 64),Z1856,Z1856⟩,(R u84 Z2667 84),Z3560⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u93 Z1286 93),(R (R Z5165 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2064,Z7281,Z2064,Z2064⟩,Z2840⟩,⟨⟨Z354,Z4248,Z354,Z354⟩,⟨(R u93 Z1499 93),(R Z5638 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2244 43),(R (R Z7635 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u92 Z611 92),Z4860,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u16 Z1628 16),(R Z6346 u64 64),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2515 113),(R Z7790 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3246⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (R Z5072 u14 14) u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1890,(R Z6942 u70 70),Z1890,Z1890⟩,Z2731,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z5109 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1980,(R Z7005 u70 70),Z1980,Z1980⟩,Z2774⟩,⟨⟨(R u1 Z199 1),(R (R Z4121 u14 14) u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u92 Z1337 92),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2101 u112 112),Z7435,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1540 u14 14) u29 29),Z5770,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u45 Z2311 45),(R (R Z7664 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z782 16),(R (R Z4908 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1771,Z6582,Z1771,Z1771⟩,(R u113 Z2554 113),Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1146 u70 70),(R (R Z5126 u14 14) u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2021,(R (R Z7190 u24 24) u88 88),Z2021,Z2021⟩,Z2794⟩,⟨⟨(R Z273 u14 14),(R (R Z4154 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1383 u28 28),(R Z5272 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,(R Z7482 u64 64),Z2201,Z2201⟩,Z2950⟩,⟨⟨(R Z507 u78 78),(R (R Z4754 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1580,(R Z5855 u112 112),Z1580,Z1580⟩,⟨Z2329,(R (R Z7680 u24 24) u88 88),Z2329,Z2329⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4933,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z6797,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2616 113),Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R Z5153 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2051,(R (R Z7236 u24 24) u88 88),Z2051,Z2051⟩,Z2827⟩,⟨⟨Z340,(R (R (R Z4178 u14 14) u78 78) u124 124),Z340,Z340⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z5483 u112 112),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u107 Z2232 107),(R (R Z7570 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z557 107),Z4776,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1609 93),(R Z6082 u70 70),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7732 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3208⟩,⟨⟨(R Z959 u20 20),(R (R Z5059 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1874,Z6851,Z1874,Z1874⟩,(R u49 Z2682 49),Z3602⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3883,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1299 93),(R (R Z5170 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R Z7292 u64 64),Z2068,Z2068⟩,Z2852⟩,⟨⟨Z360,Z4480,Z360,Z360⟩,⟨(R u93 Z1504 93),Z5666,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2248 43),(R (R Z7639 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 Z657 109),Z4867,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1664 92),(R (R Z6452 u24 24) u88 88),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2519 113),(R Z7807 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3260⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5092 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1925 109),(R Z6962 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2746,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,(R (R Z5113 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1990,(R (R Z7036 u64 64) u70 70),Z1990,Z1990⟩,Z2778⟩,⟨⟨(R u65 Z232 65),(R (R Z4130 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1344 92),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2893⟩,⟨⟨Z474,Z4692,Z474,Z474⟩,⟨(R u93 Z1549 93),Z5789,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2316 109),(R (R Z7668 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨(R u16 Z786 16),(R (R Z4913 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1776,(R Z6652 u64 64),Z1776,Z1776⟩,(R u113 Z2558 113),Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,(R (R Z5131 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2028,Z7198,Z2028,Z2028⟩,Z2805⟩,⟨⟨Z310,(R (R Z4161 u14 14) u78 78),Z310,Z310⟩,⟨(R u92 Z1388 92),Z5281,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,(R (R Z7501 u24 24) u88 88),Z2205,Z2205⟩,Z2961⟩,⟨⟨Z512,(R (R Z4759 u14 14) u78 78),Z512,Z512⟩,⟨Z1590,(R Z5956 u70 70),Z1590,Z1590⟩,⟨(R u45 Z2334 45),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3196⟩,⟨⟨(R Z906 u20 20),Z5001,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1830 107),(R (R Z6821 u24 24) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2633,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R (R Z5157 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2055,Z7244,Z2055,Z2055⟩,Z2832⟩,⟨⟨Z346,(R (R Z4186 u14 14) u78 78),Z346,Z346⟩,⟨(R u92 (R u84 Z1456 84) 92),(R Z5580 u112 112),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u107 Z2236 107),(R (R Z7574 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u16 Z566 16),Z4783,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1613 93),Z6140,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2506 113),Z7777,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z969 84),(R (R Z5064 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1880,(R Z6862 u64 64),Z1880,Z1880⟩,(R u113 Z2712 113),Z3615⟩⟩,⟨⟨⟨Z176,(R (R Z3980 u14 14) u78 78),Z176,Z176⟩,⟨Z1313,(R (R Z5174 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2079,Z7414,Z2079,Z2079⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u16 Z371 16),(R Z4572 u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1510 93),Z5680,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2252 43),(R (R Z7652 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4876,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6466 u24 24) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z7828,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3292⟩,⟨⟨Z1065,(R (R Z5096 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1955,(R (R (R Z6973 u24 24) u70 70) u88 88),Z1955,Z1955⟩,Z2754,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1126,(R (R Z5118 u14 14) u78 78),Z1126,Z1126⟩,⟨(R Z1994 u70 70),(R (R Z7109 u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2782⟩,⟨⟨(R Z244 u70 70),(R (R Z4138 u14 14) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u92 Z1348 92),Z5225,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2176,Z7458,Z2176,Z2176⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z484 u14 14),(R Z4728 u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1558,Z5798,Z1558,Z1558⟩,⟨(R u109 Z2321 109),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R Z4917 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1781,(R Z6710 u64 64),Z1781,Z1781⟩,(R u49 Z2588 49),Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z5135 u14 14) u78 78) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2041,Z7223,Z2041,Z2041⟩,Z2816⟩,⟨⟨Z329,(R (R Z4166 u14 14) u78 78),Z329,Z329⟩,⟨(R u92 Z1393 92),Z5294,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2222 43),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2971⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1600 93),(R Z6034 u70 70),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2361 109),Z7703,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3200⟩,⟨⟨(R u84 Z921 84),(R Z5016 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1847,(R (R Z6825 u24 24) u88 88),Z1847,Z1847⟩,(R Z2652 u20 20),Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1257,(R (R Z5161 u14 14) u78 78),Z1257,Z1257⟩,⟨Z2060,(R Z7264 u64 64),Z2060,Z2060⟩,Z2836⟩,⟨⟨Z350,Z4232,Z350,Z350⟩,⟨(R u93 Z1495 93),Z5597,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2240 107),(R Z7587 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u92 Z594 92),Z4826,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1617,(R (R Z6302 u24 24) u88 88),Z1617,Z1617⟩,⟨(R u113 Z2510 113),Z7782,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3237⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1886,(R (R Z6916 u64 64) u70 70),Z1886,Z1886⟩,(R u113 Z2719 113),Z3620⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4036,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1317,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2087,(R (R Z7426 u24 24) u88 88),Z2087,Z2087⟩,Z2871⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4596,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u93 Z1516 93),Z5754,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7656 u24 24) u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R u45 Z3113 45)⟩,⟨⟨Z761,Z4885,Z761,Z761⟩,⟨Z1742,(R (R Z6486 u24 24) u88 88),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z7841 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1964,(R (R (R Z6977 u24 24) u70 70) u88 88),Z1964,Z1964⟩,Z2763,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R Z5106 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1970,(R (R Z6991 u64 64) u70 70),Z1970,Z1970⟩,Z2771⟩,⟨⟨(R u84 Z186 84),(R (R Z4051 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 Z1334 92),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2097 u112 112),(R (R Z7431 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2880⟩,⟨⟨(R u65 Z434 65),Z4636,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1532,(R Z5763 u112 112),Z1532,Z1532⟩,⟨(R u45 Z2307 45),(R (R Z7661 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z774 u80 80),(R (R Z4904 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1768,(R Z6532 u64 64),Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R Z7852 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2017,(R (R Z7114 u24 24) u88 88),Z2017,Z2017⟩,Z2787⟩,⟨⟨(R Z269 u14 14),(R (R Z4150 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1358,Z5257,Z1358,Z1358⟩,⟨Z2197,Z7477,Z2197,Z2197⟩,Z2946⟩,⟨⟨Z501,(R Z4746 u112 112),Z501,Z501⟩,⟨Z1577,(R Z5830 u112 112),Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3185⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4929,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),(R (R Z6736 u24 24) u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2612 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R (R Z5150 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2048,(R (R Z7232 u24 24) u88 88),Z2048,Z2048⟩,Z2821⟩,⟨⟨Z334,(R (R (R Z4172 u14 14) u78 78) u112 112),Z334,Z334⟩,⟨(R u92 Z1442 92),(R Z5306 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2228 107),(R Z7566 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2990⟩,⟨⟨(R u107 Z551 107),Z4770,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1606,(R Z6070 u70 70),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7726 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3205⟩,⟨⟨Z936,(R Z5042 u112 112),Z936,Z936⟩,⟨Z1858,Z6848,Z1858,Z1858⟩,(R u84 Z2670 84),Z3572⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1287 93),(R (R Z5166 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2065,(R Z7282 u64 64),Z2065,Z2065⟩,Z2841⟩,⟨⟨(R u16 Z355 16),Z4318,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1500 93),(R (R Z5644 u112 112) u124 124),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u43 Z2245 43),(R (R Z7636 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z613 u80 80),Z4861,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z6348 u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),Z7792,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3252⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R Z5088 u14 14) u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u45 Z1892 45),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2734,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1103,Z1103⟩,⟨Z1981,(R (R Z7021 u64 64) u70 70),Z1981,Z1981⟩,Z2775⟩,⟨⟨(R u1 Z200 1),(R (R Z4122 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R (R Z5187 u14 14) u78 78) u124 124),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7438,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u65 Z449 65),(R Z4684 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1544 u14 14) u29 29),(R Z5771 u124 124),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u45 Z2312 45),(R (R Z7665 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z783 16),(R (R Z4909 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1772,Z6584,Z1772,Z1772⟩,(R u113 Z2555 113),Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5128 u14 14) u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2022,Z7191,Z2022,Z2022⟩,Z2795⟩,⟨⟨Z300,(R (R Z4156 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1384 u28 28),Z5273,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2202,Z7484,Z2202,Z2202⟩,Z2958⟩,⟨⟨(R Z508 u78 78),(R (R Z4755 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1581,(R Z5864 u112 112),Z1581,Z1581⟩,⟨(R u45 Z2330 45),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3191⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z6806 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113),Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1194,Z1194⟩,⟨Z2052,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2052,Z2052⟩,Z2828⟩,⟨⟨Z341,(R (R (R Z4180 u14 14) u78 78) u124 124),Z341,Z341⟩,⟨(R u92 (R u84 Z1450 84) 92),(R Z5499 u112 112),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u107 Z2233 107),(R (R Z7571 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z558 107),Z4777,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1610 93),(R Z6094 u70 70),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7769,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3209⟩,⟨⟨(R Z960 u20 20),(R (R Z5060 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1875,Z6852,Z1875,Z1875⟩,(R u49 Z2688 49),Z3604⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,⟨Z1304,(R (R Z5171 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2069,(R (R Z7399 u24 24) u88 88),Z2069,Z2069⟩,(R Z2861 u64 64)⟩,⟨⟨(R u16 Z364 16),Z4492,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1506 93),(R Z5669 u124 124),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2249 43),(R (R Z7640 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z6458 u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2520 113),(R Z7817 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3261⟩,⟨⟨Z1042,(R (R Z5093 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R Z6964 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,(R (R Z5114 u14 14) u78 78),Z1113,Z1113⟩,⟨(R Z1991 u70 70),(R (R Z7041 u24 24) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2779⟩,⟨⟨(R u65 Z233 65),(R (R Z4132 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1345 92),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7454,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z475,(R Z4712 u124 124),Z475,Z475⟩,⟨(R u93 Z1550 93),(R Z5791 u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2317 109),(R (R Z7669 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3165⟩,⟨⟨(R u16 Z787 16),(R (R Z4914 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1777,(R Z6700 u64 64),Z1777,Z1777⟩,(R u49 Z2576 49),Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R (R Z5132 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2032,Z7200,Z2032,Z2032⟩,Z2807⟩,⟨⟨Z320,(R (R Z4162 u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1389 92),(R Z5287 u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2206,(R (R Z7503 u24 24) u88 88),Z2206,Z2206⟩,Z2962⟩,⟨⟨(R u43 Z519 43),(R (R Z4760 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1591,Z5994,Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R (R Z7685 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3197⟩,⟨⟨(R Z907 u20 20),Z5012,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1833,(R (R Z6822 u24 24) u88 88),Z1833,Z1833⟩,Z2645,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2057,Z7246,Z2057,Z2057⟩,Z2833⟩,⟨⟨Z347,(R (R Z4188 u14 14) u78 78),Z347,Z347⟩,⟨(R (R u92 Z1462 92) u124 124),Z5588,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2237 107),(R (R Z7575 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2999⟩,⟨⟨(R u16 Z570 16),Z4814,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1614 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2507 113),Z7778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z971 84),(R (R Z5065 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1881,(R Z6883 u64 64),Z1881,Z1881⟩,(R u113 Z2713 113),Z3616⟩⟩,⟨⟨⟨Z178,Z3984,Z178,Z178⟩,⟨Z1314,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1314,Z1314⟩,⟨Z2081,Z7419,Z2081,Z2081⟩,Z2867⟩,⟨⟨Z386,Z4574,Z386,Z386⟩,⟨(R u93 Z1513 93),Z5697,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2270 107),(R (R Z7653 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z724,(R Z4878 u112 112),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6467 u24 24) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7829 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3294⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R (R (R Z6974 u24 24) u70 70) u88 88),Z1956,Z1956⟩,Z2756,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z5119 u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1995 u70 70),(R (R Z7110 u24 24) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2783⟩,⟨⟨Z251,(R (R Z4140 u14 14) u78 78),Z251,Z251⟩,⟨(R u92 Z1349 92),(R Z5230 u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2177,Z7459,Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨Z488,Z4732,Z488,Z488⟩,⟨Z1560,(R Z5807 u112 112),Z1560,Z1560⟩,⟨(R u109 Z2322 109),(R (R Z7673 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1782,(R Z6712 u64 64),Z1782,Z1782⟩,(R u49 Z2591 49),Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),(R (R Z5136 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2043,(R (R Z7227 u24 24) u88 88),Z2043,Z2043⟩,Z2817⟩,⟨⟨Z330,(R (R Z4168 u14 14) u78 78),Z330,Z330⟩,⟨(R u92 Z1395 92),(R Z5295 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2224 43),(R Z7521 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2972⟩,⟨⟨(R u107 Z542 107),(R (R Z4764 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1601 93),(R Z6046 u70 70),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2363 109),(R Z7704 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3201⟩,⟨⟨(R u84 Z922 84),Z5017,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1849,(R (R Z6826 u24 24) u88 88),Z1849,Z1849⟩,Z2660,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1258,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1258,Z1258⟩,⟨Z2061,Z7269,Z2061,Z2061⟩,Z2837⟩,⟨⟨Z351,Z4240,Z351,Z351⟩,⟨(R u93 Z1496 93),Z5608,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2241 107),Z7601,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u92 Z599 92),Z4830,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1618,(R (R Z6304 u24 24) u88 88),Z1618,Z1618⟩,⟨(R u113 Z2511 113),(R Z7786 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3238⟩,⟨⟨(R u84 Z1018 84),(R (R Z5069 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1887,(R Z6933 u70 70),Z1887,Z1887⟩,(R u113 Z2720 113),Z3633⟩⟩,⟨⟨⟨Z182,(R Z4040 u124 124),Z182,Z182⟩,⟨Z1324,(R (R Z5179 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2088,(R (R Z7427 u24 24) u88 88),Z2088,Z2088⟩,Z2872⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4612 u124 124),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1517 93),Z5755,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2298 45),(R (R Z7657 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z762,(R Z4886 u124 124),Z762,Z762⟩,⟨Z1743,(R (R Z6488 u24 24) u88 88),Z1743,Z1743⟩,⟨(R u49 Z2530 49),(R Z7842 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1965,(R (R (R Z6978 u24 24) u70 70) u88 88),Z1965,Z1965⟩,Z2764,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,(R (R Z5107 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1972,(R Z7002 u70 70),Z1972,Z1972⟩,Z2772⟩,⟨⟨(R u84 Z187 84),(R (R Z4052 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 Z1335 92),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2099 u112 112),(R (R Z7432 u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2883⟩,⟨⟨(R u65 Z437 65),(R Z4640 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1534,Z5764,Z1534,Z1534⟩,⟨(R u45 Z2308 45),(R (R Z7662 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z775 u80 80),(R (R Z4906 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1769,Z6574,Z1769,Z1769⟩,(R u113 Z2551 113),Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z5124 u14 14) u78 78) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2018,(R (R Z7116 u24 24) u88 88),Z2018,Z2018⟩,Z2789⟩,⟨⟨(R Z271 u14 14),(R (R Z4151 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1360,Z5269,Z1360,Z1360⟩,⟨Z2199,(R Z7478 u64 64),Z2199,Z2199⟩,Z2947⟩,⟨⟨Z505,(R (R Z4751 u14 14) u78 78),Z505,Z505⟩,⟨Z1578,(R Z5843 u112 112),Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R Z7678 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3186⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4930,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,(R (R Z6781 u24 24) u88 88),Z1807,Z1807⟩,(R u113 Z2613 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R (R Z5151 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2049,(R (R Z7234 u24 24) u88 88),Z2049,Z2049⟩,Z2822⟩,⟨⟨Z335,(R (R Z4174 u14 14) u78 78),Z335,Z335⟩,⟨(R u92 (R u84 Z1444 84) 92),(R Z5310 u124 124),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u107 Z2229 107),(R (R Z7567 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2991⟩,⟨⟨(R u107 Z554 107),Z4772,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1607,(R Z6072 u70 70),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7728,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3206⟩,⟨⟨Z953,Z5052,Z953,Z953⟩,⟨Z1864,Z6849,Z1864,Z1864⟩,(R u84 Z2673 84),Z3575⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2066,(R Z7286 u64 64),Z2066,Z2066⟩,Z2843⟩,⟨⟨Z357,Z4421,Z357,Z357⟩,⟨(R u93 Z1501 93),(R Z5645 u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2246 43),(R (R Z7637 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z618,(R Z4863 u112 112),Z618,Z618⟩,⟨(R u92 Z1652 92),(R (R Z6402 u24 24) u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2517 113),(R Z7796 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3255⟩,⟨⟨(R u84 Z1031 84),(R (R Z5089 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1918 109),(R Z6950 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2737,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R (R Z5111 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1983,(R (R Z7026 u64 64) u70 70),Z1983,Z1983⟩,Z2776⟩,⟨⟨(R u1 Z201 1),(R (R Z4123 u14 14) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1342,(R (R Z5188 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7440,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨(R u93 Z1546 93),(R Z5779 u112 112),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z784 16),(R (R Z4911 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1774,(R Z6600 u64 64),Z1774,Z1774⟩,(R u113 Z2556 113),Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z5129 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2025,Z7193,Z2025,Z2025⟩,Z2796⟩,⟨⟨Z308,(R (R Z4158 u14 14) u78 78),Z308,Z308⟩,⟨(R Z1385 u28 28),Z5278,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,(R Z7488 u64 64),Z2203,Z2203⟩,Z2959⟩,⟨⟨(R Z510 u78 78),(R (R Z4756 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,(R (R Z5866 u112 112) u124 124),Z1582,Z1582⟩,⟨(R u45 Z2331 45),(R (R Z7682 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3193⟩,⟨⟨Z883,Z4967,Z883,Z883⟩,⟨(R u107 Z1827 107),(R (R Z6818 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2626,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R (R Z5155 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2053,Z7239,Z2053,Z2053⟩,Z2830⟩,⟨⟨Z343,(R (R Z4182 u14 14) u78 78),Z343,Z343⟩,⟨(R u92 Z1451 92),Z5522,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2234 107),(R (R Z7572 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z559,(R Z4779 u112 112),Z559,Z559⟩,⟨(R u93 Z1611 93),(R (R Z6098 u64 64) u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2456 u64 64),Z7771,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3210⟩,⟨⟨(R u84 Z967 84),(R (R Z5061 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1876,Z6853,Z1876,Z1876⟩,(R u49 Z2694 49),Z3613⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3885,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1307,(R (R Z5172 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2076,Z7407,Z2076,Z2076⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z366,(R Z4502 u124 124),Z366,Z366⟩,⟨(R u93 Z1507 93),Z5671,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2250 43),(R (R Z7641 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4871 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6460 u24 24) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z7825,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3262⟩,⟨⟨Z1045,(R (R Z5094 u14 14) u78 78),Z1045,Z1045⟩,⟨Z1939,(R Z6967 u70 70),Z1939,Z1939⟩,Z2749,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z5115 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1992 u70 70),(R (R Z7070 u24 24) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2780⟩,⟨⟨(R u65 Z237 65),(R (R Z4134 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1346 92),(R (R Z5192 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2155,Z7455,Z2155,Z2155⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z480 u14 14),Z4716,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1552 93),Z5792,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2319 109),(R (R Z7670 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3176⟩,⟨⟨(R u16 Z794 16),(R (R Z4915 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1778,(R Z6706 u64 64),Z1778,Z1778⟩,(R u49 Z2578 49),Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1164,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1164,Z1164⟩,⟨Z2035,(R Z7201 u64 64),Z2035,Z2035⟩,Z2810⟩,⟨⟨Z321,(R (R Z4163 u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1390 92),Z5288,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2212 43),(R (R Z7508 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2965⟩,⟨⟨(R u43 Z522 43),(R (R Z4761 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1592,Z5996,Z1592,Z1592⟩,⟨(R u45 Z2337 45),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3198⟩,⟨⟨Z908,Z5013,Z908,Z908⟩,⟨Z1837,(R (R Z6823 u24 24) u88 88),Z1837,Z1837⟩,Z2649,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R (R Z5159 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2058,(R Z7247 u64 64),Z2058,Z2058⟩,Z2834⟩,⟨⟨Z348,Z4216,Z348,Z348⟩,⟨(R u93 Z1493 93),Z5590,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2238 107),(R (R Z7576 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u16 Z576 16),Z4824,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1615,(R (R Z6188 u24 24) u88 88),Z1615,Z1615⟩,⟨(R u113 Z2508 113),Z7779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z972 84),(R (R Z5066 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1884,(R (R (R Z6889 u24 24) u70 70) u88 88),Z1884,Z1884⟩,(R u113 Z2714 113),Z3618⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4012,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1315,(R (R Z5176 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2082,(R (R Z7423 u24 24) u88 88),Z2082,Z2082⟩,Z2868⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4584,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1514 93),(R Z5701 u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2272 107),(R (R Z7654 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨(R u16 Z729 16),Z4879,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6478 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7832 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3299⟩,⟨⟨Z1071,(R (R Z5098 u14 14) u78 78),Z1071,Z1071⟩,⟨Z1959,(R (R (R Z6975 u24 24) u70 70) u88 88),Z1959,Z1959⟩,Z2757,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,(R (R Z5120 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1996,(R (R Z7111 u24 24) u88 88),Z1996,Z1996⟩,Z2784⟩,⟨⟨Z257,(R (R Z4142 u14 14) u78 78),Z257,Z257⟩,⟨Z1350,Z5234,Z1350,Z1350⟩,⟨Z2178,(R Z7460 u64 64),Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨Z489,(R (R Z4733 u14 14) u78 78),Z489,Z489⟩,⟨Z1563,(R Z5818 u112 112),Z1563,Z1563⟩,⟨(R u109 Z2323 109),(R (R Z7674 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4919 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R (R (R Z6719 u24 24) u70 70) u88 88),Z1784,Z1784⟩,(R u113 Z2602 113),Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1186,(R (R Z5137 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2044,(R (R Z7229 u24 24) u88 88),Z2044,Z2044⟩,Z2818⟩,⟨⟨Z331,(R (R (R Z4169 u14 14) u78 78) u112 112),Z331,Z331⟩,⟨Z1412,(R Z5300 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z7532,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2978⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1602 93),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7711 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3202⟩,⟨⟨(R u84 Z923 84),(R Z5018 u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1850,(R (R Z6827 u24 24) u88 88),Z1850,Z1850⟩,(R u84 Z2661 84),Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u29 29),(R (R Z5163 u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2062,(R Z7271 u64 64),Z2062,Z2062⟩,Z2838⟩,⟨⟨Z352,(R Z4244 u124 124),Z352,Z352⟩,⟨(R u93 Z1497 93),Z5617,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,(R Z7632 u64 64),Z2242,Z2242⟩,(R u43 Z3018 43)⟩,⟨⟨(R u92 Z605 92),Z4848,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1623,Z6334,Z1623,Z1623⟩,⟨(R u113 Z2512 113),Z7787,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3242⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1888,(R (R (R Z6934 u24 24) u70 70) u88 88),Z1888,Z1888⟩,(R u113 Z2725 113),Z3635⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4044,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1325,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2091,(R (R Z7428 u24 24) u88 88),Z2091,Z2091⟩,Z2874⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4616,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1518 93),(R Z5756 u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2299 45),(R (R Z7658 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z764,Z4887,Z764,Z764⟩,⟨Z1754,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z7845 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R (R (R Z6979 u24 24) u70 70) u88 88),Z1966,Z1966⟩,Z2768,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28429 ok28429)
